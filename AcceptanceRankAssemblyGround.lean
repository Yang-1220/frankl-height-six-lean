import AcceptanceWeakGround
import AcceptanceLeafCount
import AcceptanceRankTransfer
import AcceptanceDouble

namespace FranklRankAssemblyGround
open FranklGenerators FranklProfile FApprovalR03 FranklThreeLayers FranklLeafCount
open FranklRankThreeCore Classical
noncomputable section
variable {T : Rows} {x y p P : Word} {A M R : SetW}

def Few (T : Rows) (p P : Word) : Prop :=
  ∀ x y, Edge T x y → x = p ∧ y = P

theorem pair_labels (x y : Word) : labels [x,y] = Pair x y := by
  funext t
  simp [labels, Pair]

theorem all_good (ht : valid readWord T) (sm : Small T)
    (hx : x ∈ T.flatten) (hy : y ∈ T.flatten) : Good (family T) (Pair x y) := by
  have he : BottomInput ∈ (Present T x y).map (omission T) :=
    present_omission hx hy (empty_omission ht) (fun h => h) (fun h => h)
  have hp : 0 < (Present T x y).length := by
    obtain ⟨r,hr,_⟩ := List.mem_map.mp he
    exact List.length_pos_of_mem hr
  have hpos := Nat.lt_of_lt_of_le hp (balance sm x y)
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp hpos)
  have h := (avoid_rows_iff hx hy (omission T r)).mpr (List.mem_map.mpr ⟨r,hr,rfl⟩)
  exact ⟨_,h.1,fun t h' => h'.elim (fun e => e.symm ▸ h.2.1) (fun e => e.symm ▸ h.2.2)⟩

theorem Few.terminal (hf : Few T p P) (hx : x ∈ T.flatten) (hne : x ≠ p) :
    Terminal T x := by
  apply Classical.byContradiction
  intro h
  obtain ⟨y,hy⟩ := nonterminal_edge hx h
  exact hne (hf _ _ hy).1

theorem Few.small (hf : Few T p P) (ht : valid readWord T) (sm : Small T)
    (hx : x ∈ T.flatten) : ∀ a, Canon T x a → a = x ∨ a = p := by
  intro a ha
  by_cases he : a = x
  · exact Or.inl he
  exact Or.inr (hf _ _ (edge_of_canon ht sm hx he ha)).1

theorem Few.inj (hf : Few T p P) (ht : valid readWord T) (sm : Small T)
    (hx : x ∈ T.flatten) (hy : y ∈ T.flatten) (he : Canon T x = Canon T y) :
    x = y := by
  apply Classical.byContradiction
  intro h
  have h1 := hf _ _ (edge_of_canon ht sm hx (Ne.symm h) (he.symm ▸ canon_self T y))
  have h2 := hf _ _ (edge_of_canon ht sm hy h (he ▸ canon_self T x))
  exact h (h2.1.trans h1.1.symm)

def Base (T : Rows) (A : SetW) (b : Word × Word) : Prop :=
  b.1 ∈ T.flatten ∧ b.2 ∈ T.flatten ∧ b.1 ≠ b.2 ∧ span2 (family T) b.1 b.2 = A

def GoodBase (T : Rows) (b : Word × Word) := Terminal T b.1 ∧ Terminal T b.2

def Vertex (T : Rows) (A : SetW) := Depth (family T) A 3 ∧ ∃ b, Base T A b

def Prefer (T : Rows) (A : SetW) (b : Word × Word) : Prop :=
  Base T A b ∧ ((∃ c, Base T A c ∧ GoodBase T c) → GoodBase T b)

theorem prefer_exists (h : Vertex T A) : ∃ b, Prefer T A b := by
  by_cases hg : ∃ c, Base T A c ∧ GoodBase T c
  · obtain ⟨c,hb,ht⟩ := hg
    exact ⟨c,hb,fun _ => ht⟩
  obtain ⟨b,hb⟩ := h.2
  exact ⟨b,hb,fun he => False.elim (hg he)⟩

def base (T : Rows) (A : SetW) : Word × Word :=
  if h : Vertex T A then choose (prefer_exists h) else ([],[])

theorem chosen (h : Vertex T A) : Prefer T A (base T A) := by
  unfold base
  rw [dite_eq_left h]
  exact choose_spec (prefer_exists h)

theorem sole_strict (hf : Few T p P) (ht : valid readWord T) (sm : Small T)
    (ep : Edge T p P) : ∃ A, Vertex T A ∧ GoodBase T (base T A) := by
  have hs : NoThree T := by
    intro a b e
    obtain ⟨rfl,rfl⟩ := hf _ _ e
    exact hf.terminal ep.2.1 (Ne.symm ep.2.2.1)
  have hu : UniquePredecessor T :=
    fun _ _ _ e f => (hf _ _ e).1.trans (hf _ _ f).1.symm
  have hl := leaf_of_edge ht sm hs hu ep
  obtain ⟨r,hr,he⟩ := hl.both
  obtain ⟨q,hq⟩ := ht.2.2.1 r hr
  have hng : ¬ Pair p P q := by
    rw [he]
    exact fun h => h.2 hq
  have hqp : q ≠ p := fun e => hng (Or.inl e)
  have hqP : q ≠ P := fun e => hng (Or.inr e)
  have hqg : q ∈ T.flatten := List.mem_flatten.mpr ⟨r,hr,hq⟩
  have hd := hl.depth (weak_closed ht) hqp hqP (all_good ht sm ep.2.1 hqg)
  let D := cl (family T) (Pair P q)
  have hb : Base T D (P,q) := by
    refine ⟨ep.2.1,hqg,Ne.symm hqP,?_⟩
    change span2 (family T) P q = D
    unfold span2
    rw [pair_labels]
  have hv : Vertex T D := ⟨hd,_,hb⟩
  exact ⟨D,hv,(chosen hv).2 ⟨_,hb,hs _ _ ep,hf.terminal hqg hqp⟩⟩

def U (T : Rows) := (FranklWeakGround.ground_exists T).choose
theorem U_ground (T : Rows) : FranklWeakGround.Ground T (U T) :=
  (FranklWeakGround.ground_exists T).choose_spec
def RowsOf (T : Rows) := T.map (omission T)
def sel {α : Type} (L : List α) (P : α → Prop) := L.filter (fun z => decide (P z))
theorem mem_sel {α : Type} {L : List α} {P : α → Prop} {z : α} :
    z ∈ sel L P ↔ z ∈ L ∧ P z := by
  rw [sel,List.mem_filter,decide_eq_true_eq]

theorem sel_nodup {α : Type} {L : List α} (h : L.Nodup) (P : α → Prop) :
    (sel L P).Nodup := h.sublist List.filter_sublist

theorem mem_U : x ∈ U T ↔ x ∈ T.flatten := (U_ground T).2 x

theorem U_nodup (T : Rows) : (U T).Nodup := (U_ground T).1

theorem mem_rows : A ∈ RowsOf T ↔ family T A := by
  constructor
  · intro h
    obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    exact ⟨r,hr,he.symm⟩
  · rintro ⟨r,hr,rfl⟩
    exact List.mem_map.mpr ⟨_,hr,rfl⟩

theorem rows_nodup (ht : valid readWord T) : (RowsOf T).Nodup := by
  apply nodup_map_on _ _ ht.2.1
  intro a ha b hb he
  have hab : sub readWord a b :=
    (anti hb ha).mp (by rw [he]; exact incl_refl _)
  have hba : sub readWord b a :=
    (anti ha hb).mp (by rw [he]; exact incl_refl _)
  exact ht.2.2.2.1 a ha b hb (fun w => ⟨hab w,hba w⟩)

def V (T : Rows) := sel (RowsOf T) (Vertex T)
theorem mem_V : A ∈ V T ↔ Vertex T A := by
  rw [V,mem_sel,mem_rows]
  exact ⟨And.right,fun h => ⟨depth_closed _ h.1,h⟩⟩

theorem grounded (h : family T A) (hx : A x) : x ∈ T.flatten := by
  obtain ⟨r,_,rfl⟩ := h
  exact hx.1

def Event (T : Rows) (A R : SetW) : Prop :=
  ∃ M x y, family T M ∧ Minimum (family T) A M [x,y] ∧ span2 (family T) x y = R

def Miss (T : Rows) (A R : SetW) := ¬ R (base T A).1 ∧ ¬ R (base T A).2

def Pay (T : Rows) (A R : SetW) := Event T A R ∧ Miss T A R
def Arc (T : Rows) (A R : SetW) := Event T A R ∧ ¬ Miss T A R

theorem arc_vertex (ht : valid readWord T) (hv : Vertex T A) (e : Arc T A R) :
    Vertex T R := by
  obtain ⟨⟨M,x,y,hM,hm,rfl⟩,hn⟩ := e
  have hc := weak_closed ht
  have hA := depth_closed _ hv.1
  have sb := (chosen hv).1.2.2.2
  have hxy : x ≠ y := by simpa using minimum_nodup _ hc hM hm
  have hx := grounded hM (minimum_in_target _ hM hm x (by simp))
  have hy := grounded hM (minimum_in_target _ hM hm y (by simp))
  refine ⟨?_, (x,y),hx,hy,hxy,rfl⟩
  have hp : A (base T A).1 := (congrArg (fun D : SetW => D (base T A).1) sb).mp (span2_left _ _ _)
  have hq : A (base T A).2 := (congrArg (fun D : SetW => D (base T A).2) sb).mp (span2_right _ _ _)
  by_cases hit : span2 (family T) x y (base T A).1
  · exact hit_depth _ hc (empty_omission ht) hA hM hm hp hit
  have hit' : span2 (family T) x y (base T A).2 :=
    Classical.byContradiction (fun h => hn ⟨hit,h⟩)
  exact hit_depth _ hc (empty_omission ht) hA hM hm hq hit'

theorem incoming_miss (ht : valid readWord T) (hv : Vertex T A) (e : Arc T A R) :
    Miss T R A := by
  have hR := arc_vertex ht hv e
  obtain ⟨⟨M,x,y,hM,hm,rfl⟩,_⟩ := e
  exact pair_incoming_disjoint _ (weak_closed ht) (depth_closed _ hv.1) hM hm
    (chosen hR).1.2.2.2

theorem incoming_unpaid (ht : valid readWord T) (hv : Vertex T A) (e : Arc T A R) :
    ¬ Pay T R A := by
  obtain ⟨⟨M,x,y,hM,hm,rfl⟩,hn⟩ := e
  have sb := (chosen hv).1.2.2.2
  rintro ⟨⟨N,u,v,hN,hk,he⟩,_⟩
  by_cases hit : span2 (family T) x y (base T A).1
  · exact reverse_not_paid _ (weak_closed ht) hM hm sb hit hN hk (by simp) he
  have hit' : span2 (family T) x y (base T A).2 :=
    Classical.byContradiction (fun h => hn ⟨hit,h⟩)
  have sb' := (span2_swap (family T) (base T A).2 (base T A).1).trans sb
  exact reverse_not_paid _ (weak_closed ht) hM hm sb' hit' hN hk (by simp) he

def matrix (T : Rows) (A R : SetW) : Nat := if Arc T A R then 1 else 0
def paid (T : Rows) (A : SetW) := sel (RowsOf T) (Pay T A)
def ins (T : Rows) (A : SetW) := sel (V T) (fun R => Arc T R A)
def outs (T : Rows) (A : SetW) := sel (V T) (Arc T A)
def outside (T : Rows) (A : SetW) := sel (U T) (fun x => ¬ A x)
def low (T : Rows) (A : SetW) := (Present T (base T A).1 (base T A).2).length
def up (T : Rows) (A : SetW) := (avoidRows T (base T A).1 (base T A).2).length

theorem count_sel {α : Type} (L : List α) (P : α → Prop) :
    count L (fun x => if P x then 1 else 0) = (sel L P).length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    change (if P x then 1 else 0) + count L _ = _
    rw [ih]
    by_cases h : P x <;> simp [sel,h,Nat.add_comm]

theorem ins_count (T : Rows) (A : SetW) :
    incoming (V T) (matrix T) A = (ins T A).length :=
  count_sel (V T) (fun R => Arc T R A)

theorem outs_count (T : Rows) (A : SetW) :
    outgoing (V T) (matrix T) A = (outs T A).length :=
  count_sel (V T) (Arc T A)

theorem outside_bound (hv : Vertex T A) :
    (outside T A).length + 3 ≤ (U T).length := by
  obtain ⟨a,b,c,ha,hb',hc,hab,hac,hbc⟩ := depth_three_distinct _ hv.1
  have h : (outside T A ++ [a,b,c]).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨sel_nodup (U_nodup T) _,by simp [hab,hac,hbc],?_⟩
    intro x hx y hy he
    subst y
    have hnx := (mem_sel.mp hx).2
    simp at hy
    rcases hy with rfl | rfl | rfl
    · exact hnx ha
    · exact hnx hb'
    · exact hnx hc
  have hsub : (outside T A ++ [a,b,c]) ⊆ U T := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (mem_sel.mp hx).1
    apply mem_U.mpr
    apply grounded (depth_closed _ hv.1)
    simp at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb'
    · exact hc
  simpa using h.length_le_of_subset hsub

def joinW (T : Rows) (A R : SetW) : SetW :=
  cl (family T) (fun z => A z ∨ R z)

theorem event_join (ht : valid readWord T) (hM : family T M)
    (hm : Minimum (family T) A M [x,y]) :
    joinW T A (span2 (family T) x y) = M := by
  have hA : Incl A M := hm.1 ▸ grow_incl _ A [x,y]
  have hR := (cl_le_iff (family T) hM).mpr
    (show Incl (labels [x,y]) M from minimum_in_target _ hM hm)
  have hu : Incl (fun z => A z ∨ span2 (family T) x y z) M :=
    fun z hz => hz.elim (hA z) (hR z)
  have hc := weak_closed ht _ ⟨M,hM,hu⟩
  apply incl_antisymm ((cl_le_iff _ hM).mpr hu)
  rw [← hm.1]
  apply (grow_le_iff _ hc _ _).mpr
  intro z hz
  apply extensive
  exact hz.elim Or.inl (fun h => Or.inr (extensive _ (labels [x,y]) z h))

theorem minimum_at (ht : valid readWord T) (hv : Vertex T A)
    (hM : family T M) (hi : Incl A M) :
    ∃ L, Minimum (family T) A M L ∧ L.length ≤ 2 := by
  have hc := weak_closed ht
  have hA := depth_closed _ hv.1
  let L := T.flatten.filter (fun x => decide (M x))
  have hen : ∀ x, M x ↔ x ∈ L := by
    intro x
    unfold L
    rw [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => ⟨grounded hM h,h⟩,And.right⟩
  obtain ⟨K,hk⟩ := finite_minimum _ hc hA hM hi L hen
  exact ⟨K,hk,at_most_two _ hc (cap_of_noSeven _ (noSeven ht)) hv.1 (by decide) hM hk⟩

def upperList (T : Rows) (A : SetW) := A ::
    ((outside T A).map (step (family T) A) ++
      (paid T A ++ outs T A).map (joinW T A))

theorem upper_mem (ht : valid readWord T) (hv : Vertex T A)
    (hM : family T M) (hi : Incl A M) : M ∈ upperList T A := by
  obtain ⟨K,hm,hlen⟩ := minimum_at ht hv hM hi
  cases K with
  | nil => exact List.mem_cons.mpr (Or.inl hm.1.symm)
  | cons x xs =>
    apply List.mem_cons.mpr
    apply Or.inr
    apply List.mem_append.mpr
    cases xs with
    | nil =>
      have hx := grounded hM (minimum_in_target _ hM hm x (by simp))
      have hn := minimum_outside _ (weak_closed ht) (depth_closed _ hv.1) hM hm x (by simp)
      exact Or.inl (List.mem_map.mpr ⟨x, mem_sel.mpr ⟨mem_U.mpr hx,hn⟩,hm.1⟩)
    | cons y ys =>
      have hy : ys = [] := by simpa using hlen
      subst ys
      let R := span2 (family T) x y
      have hR : family T R := weak_closed ht _ ⟨M,hM,minimum_in_target _ hM hm⟩
      have e : Event T A R := ⟨M,x,y,hM,hm,rfl⟩
      apply Or.inr
      refine List.mem_map.mpr ⟨R, ?_, event_join ht hM hm⟩
      apply List.mem_append.mpr
      by_cases h : Miss T A R
      · exact Or.inl (mem_sel.mpr ⟨mem_rows.mpr hR,e,h⟩)
      · exact Or.inr (mem_sel.mpr ⟨mem_V.mpr (arc_vertex ht hv ⟨e,h⟩),e,h⟩)

theorem upper_bound (ht : valid readWord T) (hv : Vertex T A) :
    up T A ≤ 1 + (outside T A).length + (paid T A).length +
      outgoing (V T) (matrix T) A := by
  obtain ⟨hp,hq,_,hs⟩ := (chosen hv).1
  have hsub : (avoidRows T (base T A).1 (base T A).2).map (omission T) ⊆
      upperList T A := by
    intro M hm
    obtain ⟨hM,hp',hq'⟩ := (avoid_rows_iff hp hq M).mpr hm
    apply upper_mem ht hv hM
    exact (congrArg (fun D => Incl D M) hs).mp (span2_le _ hM hp' hq')
  have h := (avoid_rows_nodup ht).length_le_of_subset hsub
  simp only [upperList,List.length_cons,List.length_append,List.length_map] at h
  rw [outs_count]
  unfold up
  omega

def defect (T : Rows) (A : SetW) := if GoodBase T (base T A) then 2 else 3
def marks (T : Rows) (A : SetW) := sel (U T) (fun x => Miss T A (Canon T x))

theorem mark_bound (ht : valid readWord T) (sm : Small T)
    (hf : Few T p P) (A : SetW) :
    (U T).length ≤ (marks T A).length + defect T A := by
  let b := base T A
  let L := (U T).erase b.1
  let K := L.erase b.2
  have hL : L.Nodup := List.Nodup.erase _ (U_nodup _)
  have hK : K.Nodup := List.Nodup.erase _ hL
  have hk : (U T).length ≤ K.length + 2 := by
    have h1 : (U T).length ≤ L.length + 1 := by
      unfold L
      rw [List.length_erase]
      split <;> omega
    unfold K
    rw [List.length_erase]
    split <;> omega
  have hdata : ∀ z ∈ K, z ∈ U T ∧ z ≠ b.1 ∧ z ≠ b.2 := by
    intro z hz
    have hzl : z ∈ L := List.mem_of_mem_erase hz
    exact ⟨List.mem_of_mem_erase hzl,
      fun e => (U_nodup T).not_mem_erase (show b.1 ∈ L from e ▸ hzl),
      fun e => hL.not_mem_erase (show b.2 ∈ K from e ▸ hz)⟩
  unfold defect
  split
  · rename_i hgood
    have hsub : K ⊆ marks T A := by
      intro z hz
      obtain ⟨hzu,ha,ha'⟩ := hdata z hz
      have hzg := mem_U.mp hzu
      exact mem_sel.mpr ⟨hzu,hgood.1.avoid hzg ha,hgood.2.avoid hzg ha'⟩
    have := hK.length_le_of_subset hsub
    omega
  · have hsub : K.erase P ⊆ marks T A := by
      intro z hz
      obtain ⟨hzu,ha,ha'⟩ := hdata z (List.mem_of_mem_erase hz)
      have hzg := mem_U.mp hzu
      have hzp : z ≠ P := fun e => hK.not_mem_erase (show P ∈ K.erase P from e ▸ hz)
      exact mem_sel.mpr ⟨hzu,
        fun h => hzp (hf _ _ (edge_of_canon ht sm hzg (Ne.symm ha) h)).2,
        fun h => hzp (hf _ _ (edge_of_canon ht sm hzg (Ne.symm ha') h)).2⟩
    have h := (List.Nodup.erase _ hK).length_le_of_subset hsub
    rw [List.length_erase] at h
    split at h <;> omega

def Cand (T : Rows) (A : SetW) := paid T A ++ ins T A

theorem cand_miss (ht : valid readWord T) (h : R ∈ Cand T A) :
    family T R ∧ Miss T A R := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨hr,_,hs⟩ := mem_sel.mp h
    exact ⟨mem_rows.mp hr,hs⟩
  · obtain ⟨hr,he⟩ := mem_sel.mp h
    have hv := mem_V.mp hr
    exact ⟨depth_closed _ hv.1,incoming_miss ht hv he⟩

theorem cand_not_short (ht : valid readWord T) (sm : Small T) (hf : Few T p P)
    (hv : Vertex T A) (h : R ∈ Cand T A) :
    R ≠ BottomInput ∧ ∀ x ∈ T.flatten, R ≠ Canon T x := by
  have c1 : ∀ x : Word, labels [x] = FranklThreeLayers.One x := by
    intro x
    funext z
    simp [labels,FranklThreeLayers.One]
  rcases List.mem_append.mp h with h | h
  · obtain ⟨_,⟨M,x,y,hM,hm,rfl⟩,_⟩ := mem_sel.mp h
    constructor
    · intro e
      exact (show BottomInput x from e ▸ span2_left _ x y)
    intro z _ e
    have hn := pair_noncanonical _ (weak_closed ht) (depth_closed _ hv.1) hM hm [z] (by simp)
    rw [c1] at hn
    exact hn e.symm
  · have hR := (mem_V.mp (mem_sel.mp h).1).1
    constructor
    · intro e
      obtain ⟨x,_,_,hx,_⟩ := depth_three_distinct _ hR
      exact (show BottomInput x from e ▸ hx)
    intro z hz e
    have hsmall : ∀ t, cl (family T) (labels [z]) t → t = z ∨ t = p := by
      rw [c1]
      exact hf.small ht sm hz
    have hn := rank_three_noncanonical _ hR [z] z p hsmall
    rw [c1] at hn
    exact hn e.symm

theorem cand_nodup (ht : valid readWord T) (A : SetW) : (Cand T A).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨sel_nodup (rows_nodup ht) _,sel_nodup (sel_nodup (rows_nodup ht) _) _,?_⟩
  intro r hr s hs he
  subst s
  obtain ⟨hv,e⟩ := mem_sel.mp hs
  exact incoming_unpaid ht (mem_V.mp hv) e (mem_sel.mp hr).2

theorem lower_bound (ht : valid readWord T) (sm : Small T)
    (hf : Few T p P) (hv : Vertex T A) :
    (U T).length + 1 + (paid T A).length + incoming (V T) (matrix T) A ≤
      low T A + defect T A := by
  have hg : ∀ z ∈ marks T A, z ∈ T.flatten :=
    fun _ h => mem_U.mp (mem_sel.mp h).1
  have hmark : ((marks T A).map (Canon T)).Nodup :=
    nodup_map_on _ _ (sel_nodup (U_nodup _) _)
      (fun a ha b hb' => hf.inj ht sm (hg a ha) (hg b hb'))
  let Z := BottomInput :: ((marks T A).map (Canon T) ++ Cand T A)
  have hnd : Z.Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨z,_,e⟩ := List.mem_map.mp h
        exact (show BottomInput z from e ▸ canon_self T z)
      · exact (cand_not_short ht sm hf hv h).1 rfl
    · apply List.nodup_append.mpr
      refine ⟨hmark,cand_nodup ht A,?_⟩
      intro r hr s hs he
      obtain ⟨z,hz,hzz⟩ := List.mem_map.mp hr
      exact (cand_not_short ht sm hf hv hs).2 z (hg z hz) (hzz.trans he).symm
  obtain ⟨ha,ha',_⟩ := (chosen hv).1
  have hsub : Z ⊆ (Present T (base T A).1 (base T A).2).map (omission T) := by
    intro E he
    rcases List.mem_cons.mp he with rfl | h
    · exact present_omission ha ha' (empty_omission ht) (fun h => h) (fun h => h)
    rcases List.mem_append.mp h with h | h
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      have hmiss := (mem_sel.mp hz).2
      exact present_omission ha ha' (canon_closed ht sm (hg z hz)) hmiss.1 hmiss.2
    · obtain ⟨hE,hm⟩ := cand_miss ht h
      exact present_omission ha ha' hE hm.1 hm.2
  have hl := hnd.length_le_of_subset hsub
  simp only [Z,Cand,List.length_cons,List.length_append,List.length_map] at hl
  have hm := mark_bound ht sm hf A
  rw [ins_count]
  unfold low
  omega

theorem no_strict_vertex (ht : valid readWord T) (sm : Small T)
    (hf : Few T p P) (hv : Vertex T A) (hg : GoodBase T (base T A)) : False := by
  apply no_balance (V T) (matrix T) (U T).length (fun _ => 3) (defect T)
    (fun D => (outside T D).length) (fun D => (paid T D).length) (low T) (up T)
  · intro D _
    unfold defect
    split <;> decide
  · exact ⟨A,mem_V.mpr hv,by simp [defect,hg]⟩
  · exact fun _ h => outside_bound (mem_V.mp h)
  · exact fun _ h => lower_bound ht sm hf (mem_V.mp h)
  · exact fun D _ => balance sm (base T D).1 (base T D).2
  · exact fun _ h => upper_bound ht (mem_V.mp h)

theorem sole_edge_false (ht : valid readWord T) (sm : Small T)
    (hf : Few T p P) (ep : Edge T p P) : False := by
  obtain ⟨A,hv,hg⟩ := sole_strict hf ht sm ep
  exact no_strict_vertex ht sm hf hv hg

def EmptyGraph (T : Rows) := ∀ p P, ¬ Edge T p P

theorem empty_no_rank_three (ht : valid readWord T) (sm : Small T)
    (he : EmptyGraph T) (hv : Vertex T A) : False := by
  have hf : Few T [] [] := fun a b h => False.elim (he a b h)
  have term : ∀ x ∈ T.flatten, Terminal T x := by
    intro x hx
    apply Classical.byContradiction
    intro h
    obtain ⟨y,e⟩ := nonterminal_edge hx h
    exact he x y e
  have hc := (chosen hv).1
  exact no_strict_vertex ht sm hf hv ⟨term _ hc.1,term _ hc.2.1⟩

theorem drop_depth {F : Region Word → Prop} {n : Nat} {D : SetW}
    (h : Depth F D (n+1)) : Depth F D n := by
  induction n generalizing D with
  | zero => exact Depth.base (depth_closed _ h)
  | succ n ih =>
    cases h with
    | next hd hc hp => exact Depth.next (ih hd) hc hp

theorem depth_le {F : Region Word → Prop} {n k : Nat} {D : SetW}
    (h : Depth F D k) (hle : n ≤ k) : Depth F D n := by
  induction k with
  | zero =>
    have hn : n = 0 := by omega
    exact hn.symm ▸ h
  | succ k ih =>
    by_cases he : n = k+1
    · exact he.symm ▸ h
    exact ih (drop_depth h) (by omega)

theorem uniform_of_empty (ht : valid readWord T) (sm : Small T)
    (he : EmptyGraph T) : FranklDouble.UniformPairs (family T) := by
  intro a b hne good
  obtain ⟨D,hD,hd⟩ := good
  have ha := grounded hD (hd a (by simp [labels]))
  have hb' := grounded hD (hd b (by simp [labels]))
  have hc : family T (FranklThreeLayers.One a) := by
    have heq : Canon T a = FranklThreeLayers.One a := by
      apply incl_antisymm _ (extensive _ _)
      intro x hx
      change x = a
      apply Classical.byContradiction
      intro hxa
      exact he x a (edge_of_canon ht sm ha hxa hx)
    exact heq ▸ canon_closed ht sm ha
  have h₁ : Depth (family T) (FranklThreeLayers.One a) 1 :=
    Depth.next (Depth.base (empty_omission ht)) hc
      ⟨fun _ h => False.elim h, fun e => (show BottomInput a from e.symm ▸
        (show FranklThreeLayers.One a a from rfl))⟩
  have hF := weak_closed ht _ ⟨D,hD,hd⟩
  have h₂ : Proper (FranklThreeLayers.One a) (span2 (family T) a b) := by
    refine ⟨fun x hx => (show x = a from hx).symm ▸ span2_left _ a b,?_⟩
    intro e
    exact hne (show FranklThreeLayers.One a b from e.symm ▸ span2_right _ a b).symm
  refine ⟨Depth.next h₁ hF h₂,?_⟩
  intro n hn
  apply Classical.byContradiction
  intro hn'
  exact empty_no_rank_three ht sm he ⟨depth_le hn (show 3 ≤ n by omega),
    (a,b),ha,hb',hne,rfl⟩

/-- The many-edge inputs are used only in the many-edge case.
    Neither a pair cap nor numeric transfer inequalities are assumed
    for the sole-edge or zero-edge cases. -/
theorem reduce_to_uniform (ht : valid readWord T) (sm : Small T)
    (hs : NoThree T) (hu : UniquePredecessor T)
    (htw : ∀ z t, Edge T z t → LocalTwins T z t) (cap : TerminalCap T) :
    EmptyGraph T ∧ FranklDouble.UniformPairs (family T) := by
  have he : EmptyGraph T := by
    intro a b ep
    have hf : Few T a b := by
      intro c d eq
      have hbd : b = d := by
        apply Classical.byContradiction
        intro hne
        exact many_branch ht sm hs hu htw cap ep eq hne
      subst d
      exact ⟨hu _ _ _ eq ep,rfl⟩
    exact sole_edge_false ht sm hf ep
  exact ⟨he,uniform_of_empty ht sm he⟩

#print axioms arc_vertex
#print axioms incoming_miss
#print axioms incoming_unpaid
#print axioms upper_bound
#print axioms lower_bound
#print axioms no_strict_vertex
#print axioms sole_edge_false
#print axioms empty_no_rank_three
#print axioms uniform_of_empty
#print axioms reduce_to_uniform
end
end FranklRankAssemblyGround
