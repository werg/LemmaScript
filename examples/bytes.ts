//@ backend dafny
// `Uint8Array` is a sequence of bytes. A write has to be proved to lie in
// 0..255 (JavaScript would store it modulo 256) and inside the array
// (JavaScript would drop it).

export function xorInto(a: Uint8Array, b: Uint8Array): Uint8Array {
  //@ verify
  //@ requires a.length === b.length
  //@ ensures \result.length === a.length
  const out = new Uint8Array(a.length)
  for (let i = 0; i < a.length; i++) {
    //@ invariant 0 <= i && i <= a.length
    //@ invariant out.length === a.length
    //@ decreases a.length - i
    out[i] = (a[i]! + b[i]!) % 256
  }
  return out
}

export function sum(bytes: Uint8Array): number {
  //@ verify
  //@ ensures \result >= 0
  //@ ensures \result <= 255 * bytes.length
  let total = 0
  for (const b of bytes) {
    //@ invariant total >= 0
    //@ invariant total <= 255 * _b_idx
    total += b
  }
  return total
}

// A length in front of what follows, as in most binary formats.
export function framed(body: Uint8Array): Uint8Array {
  //@ verify
  //@ requires body.length < 65536
  //@ ensures \result.length === body.length + 2
  //@ ensures \result[0] * 256 + \result[1] === body.length
  //@ ensures \result.slice(2) === body
  const out = new Uint8Array(body.length + 2)
  out[0] = Math.floor(body.length / 256)
  out[1] = body.length % 256
  out.set(body, 2)
  return out
}

export function head(bytes: Uint8Array, n: number): Uint8Array {
  //@ verify
  //@ requires 0 <= n && n <= bytes.length
  //@ ensures \result.length === n
  return bytes.subarray(0, n)
}

export function padded(n: number): Uint8Array {
  //@ verify
  //@ requires n >= 4
  //@ ensures \result.length === n
  //@ ensures \result[0] === 255 && \result[3] === 0
  const out = new Uint8Array(n).fill(255)
  out.fill(0, 3)
  return out
}

// Bytes read as one big-endian number, and written back.
export function toBytes(n: bigint): Uint8Array {
  //@ verify
  //@ requires n >= 0n && n < 4294967296n
  //@ ensures \result.length === 4
  const bytes = new Uint8Array(4)
  for (let i = 3; i >= 0; i--, n >>= 8n) {
    //@ invariant -1 <= i && i <= 3
    //@ invariant n >= 0n
    //@ invariant bytes.length === 4
    //@ decreases i + 1
    bytes[i] = Number(n & 255n)
  }
  return bytes
}

export function flipped(bytes: Uint8Array): Uint8Array {
  //@ verify
  //@ ensures \result.length === bytes.length
  return bytes.map(b => 255 - b)
}

export function isZero(bytes: Uint8Array): boolean {
  //@ verify
  //@ ensures \result === forall(i: nat, i < bytes.length ==> bytes[i] === 0)
  return bytes.every(b => b === 0)
}
