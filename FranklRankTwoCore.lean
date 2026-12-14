import FranklRankThreeCore

namespace FranklRankTwoCore
open FranklRankThreeCore

variable {V : Type}

theorem count_zero (xs : List V) : count xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [count] using ih

/-- Final arithmetic step after the finite geometric witnesses have been
    partitioned. The list of lines and the hypotheses are supplied by the
    separate geometry adapter; this theorem does not assert that adapter. -/
theorem no_rankTwo_balance
    (lines : List V) (spare usable excess hard : V → Nat)
    (hLocal : ∀ a ∈ lines, spare a + excess a ≤ hard a)
    (hUse : ∀ a ∈ lines, usable a ≤ spare a)
    (hTickets : count lines hard ≤ count lines usable)
    (hStrict : (∃ a ∈ lines, 0 < excess a) ∨
      (∃ a ∈ lines, usable a < spare a)) :
    False := by
  have hLocalSum := count_le lines (fun a => spare a + excess a) hard hLocal
  rw [count_add] at hLocalSum
  have hUseSum := count_le lines usable spare hUse
  rcases hStrict with hExcess | hReserve
  · have hPos := count_lt lines (fun _ => 0) excess (fun a _ => Nat.zero_le (excess a)) hExcess
    rw [count_zero] at hPos
    omega
  · have hGap := count_lt lines usable spare hUse hReserve
    omega

end FranklRankTwoCore
#print axioms FranklRankTwoCore.no_rankTwo_balance
