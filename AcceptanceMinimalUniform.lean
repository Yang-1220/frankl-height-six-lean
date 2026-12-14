import AcceptanceLocalTwins
import AcceptanceRankAssemblyGround

namespace FranklRankAssemblyGround
open FranklLeafCount FApprovalR03
theorem minimal_uniform {T : Rows} {G : FranklWeakGround.Row}
    (hm : FranklWeakGround.Minimal T G) :
    EmptyGraph T ∧ FranklDouble.UniformPairs (family T) :=
  reduce_to_uniform hm.1.1 hm.1.2 (minimal_no_three hm) (minimal_unique hm)
    (fun _ _ ep => minimal_twins hm ep) (terminal_cap hm.1.1 hm.1.2 (minimal_no_three hm))
#print axioms minimal_uniform
end FranklRankAssemblyGround
