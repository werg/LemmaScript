//@ backend dafny
// What of a total nobody can have yet, where it is released evenly between two times
// and not before a third. The proof file shows that it only shrinks, and that the
// same sum worked out in two parts, to have room for any total, is the same number.
export function unvested(total: bigint, startMs: bigint, cliffMs: bigint, endMs: bigint, nowMs: bigint): bigint {
  //@ verify
  //@ requires total >= 0n && startMs <= cliffMs && cliffMs <= endMs
  //@ ensures 0n <= \result && \result <= total
  //@ ensures nowMs >= endMs ==> \result === 0n
  //@ ensures nowMs < cliffMs ==> \result === total
  return nowMs >= endMs ? 0n : nowMs < cliffMs || nowMs <= startMs ? total : total - total * (nowMs - startMs) / (endMs - startMs)
}
