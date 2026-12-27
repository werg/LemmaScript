import { test } from "node:test";
import assert from "node:assert/strict";
import { Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract";
import { resolveModule } from "../src/resolve";
import { narrowModule } from "../src/narrow";
import { assertNoLiveAliasMutations } from "../src/alias-check-pass";
import { transformModule, transformModuleDafny } from "../src/transform";
import { emitDafnyFile } from "../src/dafny-emit";
import { emitLeanFile } from "../src/lean-emit";

// What verifies is in examples/bytes.ts and examples/bigEndian.ts; here is what must not get that far.
function compile(code: string, backend: "dafny" | "lean" = "dafny"): string {
  const project = new Project({
    compilerOptions: { strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true },
  });
  const file = project.createSourceFile("bytes_test.ts", code);
  assert.deepEqual(project.getPreEmitDiagnostics().map(d => d.getMessageText()), [], "test input must be valid TypeScript");
  const typed = assertNoLiveAliasMutations(narrowModule(resolveModule(extractModule(file, { backend }))));
  if (backend === "dafny") {
    const { typesFile, defFile } = transformModuleDafny(typed);
    return emitDafnyFile({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, "bytes_test.ts");
  }
  return emitLeanFile(transformModule(typed).defFile, "bytes_test.ts");
}
const body = (code: string, params = "a: Uint8Array", result = "Uint8Array") =>
  `export function f(${params}): ${result} {\n  //@ verify\n  ${code}\n}\n`;

test("every write to a Uint8Array is one that has to be proved in range", () => {
  const dfy = compile(body("const c = new Uint8Array(a); c[0] = 300; c.set(a, 1); c.fill(7); return c;"));
  assert.match(dfy, /c := BytesWith\(c, 0, 300\)/);
  assert.match(dfy, /c := BytesSet\(c, BytesOf\(a\), 1\)/);
  assert.match(dfy, /c := BytesFill\(c, 7, 0, \|c\|\)/);
  assert.match(dfy, /var c: seq<Byte> := a;/);
});

test("a byte that was read is an ordinary integer", () => {
  assert.match(compile(body("return a[0]! + a[1]!;", undefined, "number")), /\(a\[0\] as int\) \+ \(a\[1\] as int\)/);
});

test("subarray shares memory, slice and new Uint8Array do not", () => {
  const over = (view: string) => body(`const c = new Uint8Array(a); const v = ${view}; v[0] = 1; return c;`);
  assert.throws(() => compile(over("c.subarray(0, 2)")), /Live-alias mutation/);
  assert.throws(() => compile(over("c")), /Live-alias mutation/);
  compile(over("c.slice(0, 2)"));
  compile(over("new Uint8Array(c)"));
});

test("fill as a value is taken only where nobody else holds the array", () => {
  compile(body("return new Uint8Array(4).fill(1);"));
  assert.throws(() => compile(body("const c = new Uint8Array(a); const d = c.fill(1); return d;")), /only supported as a statement/);
});

test("views on a buffer, fractions and unmodeled methods are refused", () => {
  assert.throws(() => compile(body("return new Uint8Array(a);", "a: ArrayBuffer")), /only a length, an array or another Uint8Array/);
  assert.throws(() => compile(body("return new Uint8Array([a / 2]);", "a: number")), /whole numbers/);
  assert.throws(() => compile(body("const c = new Uint8Array(a); return c.sort();")), /not supported/);
});

test("the Lean backend refuses Uint8Array", () => {
  assert.throws(() => compile(body("return a;"), "lean"), /not supported by the Lean backend/);
});

test("a type of the same name that somebody declared is left alone", () => {
  assert.doesNotMatch(compile("interface Bytes { readonly n: number }\nexport function f(a: Bytes): number {\n  //@ verify\n  return a.n;\n}\n"), /Byte\b/);
});

test("typeof of a value whose type is known is a constant", () => {
  assert.match(compile(body("if (typeof a !== 'bigint') return 1; return 2;", "a: bigint", "number")), /if false/);
  assert.match(compile(body("if (typeof a === 'number') return 1; return 2;", "a: number", "number")), /if true/);
});

test("a for loop may update several variables", () => {
  const dfy = compile(body("let s = 0; for (let i = 0, j = 9; i < j; i++, j--) { if (i === 3) continue; s += i; } return s;", "n: number", "number"));
  assert.equal(dfy.match(/j := \(j - 1\)/g)?.length, dfy.match(/i := \(i \+ 1\)/g)?.length);
});
