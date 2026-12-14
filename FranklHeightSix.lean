import AcceptanceUniformGateway
import AcceptanceActualTickets
import AcceptanceEnumeratedStrict

/-!
# Strict Frankl majority through six nonempty levels
Finite families are represented by nodup lists of predicates on the
ambient type. The ambient type and the predicates need not be finite.
The development uses a verified finite incidence-profile reduction.
-/

namespace FranklHeightSix
open FranklGenerators FranklProfile
universe u

/-- A nonempty finite union-closed family of nonempty sets with no
    seven-member strict inclusion chain has a strict-majority point.
    The height convention counts members, without adjoining the empty set. -/
theorem strict_majority
    {α : Type u} (G : List (α → Prop))
    (hne : G ≠ []) (hd : G.Nodup)
    (hmember : ∀ A ∈ G, ∃ x, A x)
    (hunion : ∀ A ∈ G, ∀ B ∈ G, (fun x => A x ∨ B x) ∈ G)
    (hheight : NoSeven (fun R => R ∈ G)) :
    ∃ x, G.length < 2 * occ (fun y A => A y) G x := by
  apply FranklAcceptanceGateway.original_of_uniform
  · intro T U hm _ _
    exact FranklEnumerate.no_minimal_of_events hm
      (FranklAcceptanceFinal.actual_tickets hm)
  · exact hne
  · exact hd
  · exact hmember
  · exact hunion
  · exact hheight

end FranklHeightSix

#check FranklHeightSix.strict_majority
#print axioms FranklHeightSix.strict_majority
