import AcceptanceProfiles
import AcceptancePairBalance

namespace FranklProfileBalance
open FranklProfile FranklAcceptancePair

theorem freq_countP {V : Type} (A : List V) (p : V → Bool) :
    freq A p = A.countP p := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    rw [freq_cons, List.countP_cons, ih, Nat.add_comm]

noncomputable section
open Classical

/-- Counts both-absence and both-presence directly in the profile rows.  In
    the omission family with ground T.flatten these are, respectively, the
    closed supersets of the pair and the closed sets avoiding both points,
    as long as both points are in the ground. -/
theorem pair_balance_rows (T : List (List Word)) (p q : Word)
    (hp : 2 * occ readWord T p ≤ T.length)
    (hq : 2 * occ readWord T q ≤ T.length) :
    T.countP (fun r => decide (readWord p r) && decide (readWord q r)) ≤
    T.countP (fun r => !decide (readWord p r) && !decide (readWord q r)) := by
  have hp' : 2 * freq T (fun r => decide (readWord p r)) ≤ T.length := by
    rw [freq_countP]
    exact hp
  have hq' : 2 * freq T (fun r => decide (readWord q r)) ≤ T.length := by
    rw [freq_countP]
    exact hq
  have h := pair_balance T (fun r => decide (readWord p r))
    (fun r => decide (readWord q r)) hp' hq'
  rw [freq_countP, freq_countP] at h
  exact h

end
end FranklProfileBalance
#print axioms FranklProfileBalance.pair_balance_rows
