import AcceptanceMinimalUniform

namespace FranklAcceptanceGateway
open FranklGenerators FranklProfile

universe u

/-- The exact outstanding case, phrased on arbitrary actual finite profile
    rows without imposing bounded word length. This is a parameter of the
    reduction, not an axiom or a declared proof of the case. -/
def PendingUniform : Prop :=
  ∀ T U, FranklWeakGround.Minimal T U →
    FranklRankAssemblyGround.EmptyGraph T →
    FranklDouble.UniformPairs (FApprovalR03.family T) → False

theorem original_of_uniform (uniform : PendingUniform)
    {α : Type u} (G : List (α → Prop))
    (hne : G ≠ []) (hd : G.Nodup)
    (hmember : ∀ A ∈ G, ∃ x, A x)
    (hunion : ∀ A ∈ G, ∀ B ∈ G, (fun x => A x ∨ B x) ∈ G)
    (hheight : NoSeven (fun R => R ∈ G)) :
    ∃ x, G.length < 2 * occ (fun y A => A y) G x := by
  apply FranklWeakGround.reduce_to_minimal (fun y A => A y) G
  · refine ⟨hne, hd, hmember, ?_, ?_, ?_⟩
    · intro A _ B _ h
      exact funext (fun x => propext (h x))
    · intro A ha B hb
      exact ⟨_, hunion A ha B hb, fun _ => Iff.rfl⟩
    · have hp : ∀ A B : α → Prop,
          strict (fun y R => R y) A B → Proper A B := by
        intro A B h
        refine ⟨h.1, ?_⟩
        intro e
        subst B
        exact h.2 (fun _ hx => hx)
      intro a ha b hb c hc d hd' e he f hf g hg h₁ h₂ h₃ h₄ h₅ h₆
      exact hheight a b c d e f g ha hb hc hd' he hf hg
        (hp a b h₁) (hp b c h₂) (hp c d h₃)
        (hp d e h₄) (hp e f h₅) (hp f g h₆)
  · intro T U hm
    have h := FranklRankAssemblyGround.minimal_uniform hm
    exact uniform T U hm h.1 h.2

end FranklAcceptanceGateway
#print axioms FranklAcceptanceGateway.original_of_uniform
