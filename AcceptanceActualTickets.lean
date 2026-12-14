import AcceptanceEnumerate
import AcceptancePick
import AcceptanceMinimalUniform

namespace FranklAcceptanceFinal
open FranklGenerators FApprovalR03 FranklLeafCount
open FranklRankAssemblyGround FranklLineBudget FranklEnumerate
open FranklDouble AcceptanceSlotAdapter AcceptanceSchedule
noncomputable section

theorem stranded_of_event {T : Rows} {U : List FranklProfile.Word}
    (hm : FranklWeakGround.Minimal T U) (eg : EmptyGraph T)
    (un : UniformPairs (family T)) :
    ∀ p ∈ events T, Stranded (family T) (left T) (right T) p := by
  rintro ⟨A,M⟩ hp
  obtain ⟨hl,hh⟩ := mem_keyed.mp hp
  have he := mem_lines.mp hl
  have hs := FranklEnumerate.site hm eg un he
  obtain ⟨hM,tri,all⟩ := hard_triple hs un hh
  exact ⟨depth_closed _ he.1,hM,hs.distinct,
    basis_eq un he,tri,fun L hL => (all L hL).2⟩

theorem actual_tickets {T : Rows} {U : List FranklProfile.Word}
    (hm : FranklWeakGround.Minimal T U) :
    (events T).length ≤ (slots T).length := by
  obtain ⟨eg,un⟩ := minimal_uniform hm
  have hf : FlatCover (family T) (allRows T) := fun _ h => mem_all.mpr h
  obtain ⟨sub,hle,_,_,he⟩ :=
    stranded_tickets (weak_closed hm.1.1) (cap_of_noSeven _ (noSeven hm.1.1))
      un hf (FranklEnumerate.endpoints T) (events_nd hm.1.1)
      (stranded_of_event hm eg un) (slots T) (slots_nd hm.1.1) (slots_complete T)
  exact Nat.le_trans he hle.length_le

end
end FranklAcceptanceFinal
#print axioms FranklAcceptanceFinal.stranded_of_event
#print axioms FranklAcceptanceFinal.actual_tickets
