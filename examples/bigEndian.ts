//@ backend dafny
// A 256-bit number as 32 bytes, the first one weighing most, and back: what is
// written says the number (`said`), and reading gives what the bytes say.
export type U256 = bigint
//@ verify
export const U256_MAX = (1n << 256n) - 1n

/** What the first k bytes say, the first one weighing most. */
//@ verify
//@ requires 0 <= k && k <= bytes.length
//@ decreases k
//@ ensures \result >= 0n
function said(bytes: Uint8Array, k: number): bigint {
  return k === 0 ? 0n : said(bytes, k - 1) * 256n + BigInt(bytes[k - 1]!)
}

export function checkedUint(n: bigint, max: bigint): bigint {
  //@ verify
  //@ requires 0n <= n && n <= max
  //@ ensures \result === n
  if (typeof n !== 'bigint' || n < 0n || n > max) throw new RangeError('unsigned integer out of range')
  return n
}

export function bytesToU256(bytes: Uint8Array): U256 {
  //@ verify
  //@ requires bytes.length === 32
  //@ ensures \result === said(bytes, 32)
  if (!(bytes instanceof Uint8Array) || bytes.length !== 32) throw new RangeError('U256 requires 32 bytes')
  let n = 0n
  for (const b of bytes) {
    //@ invariant n === said(bytes, _b_idx)
    n = (n << 8n) | BigInt(b)
  }
  return n
}

export function u256ToBytes(n: U256): Uint8Array {
  //@ verify
  //@ requires 0n <= n && n <= U256_MAX
  //@ ensures \result.length === 32
  //@ ensures said(\result, 32) === n
  const bytes = new Uint8Array(32)
  for (let i = 31; i >= 0; i--, n >>= 8n) {
    //@ invariant -1 <= i && i <= 31
    //@ invariant n >= 0n
    //@ invariant bytes.length === 32
    //@ decreases i + 1
    bytes[i] = Number(n & 255n)
  }
  return bytes
}
