import AcceptanceRankAssemblyGround
import AcceptanceLineBudget
import AcceptanceSlotAdapter
import AcceptanceTerminalCap

namespace FranklEnumerate
open FranklProfile FranklGenerators FApprovalR03 FranklThreeLayers FranklLeafCount
open FranklRankAssemblyGround FranklLineBudget FranklDouble AcceptanceSlotAdapter Classical
noncomputable section

abbrev Flat := Region Word
abbrev Place := Flat × Flat

def lineList (T : Rows) : List Flat :=
  pick (allRows T) (fun A => Exact (family T) A 2)

theorem mem_lines {T : Rows} {A : Flat} :
    A ∈ lineList T ↔ Exact (family T) A 2 := by
  constructor
  · exact fun h => (mem_pick.mp h).2
  · intro h
    exact mem_pick.mpr ⟨mem_all.mpr (depth_closed _ h.1),h⟩

theorem lines_nd {T : Rows} (h : valid readWord T) : (lineList T).Nodup :=
  (rows_nd h).sublist List.filter_sublist

theorem basis_exists (T : Rows) (A : Flat) :
    ∃ z : Word × Word, Exact (family T) A 2 → A z.1 ∧ A z.2 ∧ z.1 ≠ z.2 := by
  by_cases ha : Exact (family T) A 2
  · obtain ⟨l,hn,hl,hmem⟩ := depth_points ha.1
    match l with
    | [p,q] =>
      exact ⟨(p,q),fun _ => ⟨hmem p (by simp),hmem q (by simp),
        fun h => (List.nodup_cons.mp hn).1 (by change p = q at h; simp [h])⟩⟩
    | [] => simp at hl
    | [_] => simp at hl
    | _::_::_::_ => simp at hl
  · exact ⟨([], []),fun h => False.elim (ha h)⟩

def bases (T : Rows) (A : Flat) : Word × Word := Classical.choose (basis_exists T A)
def left (T : Rows) (A : Flat) : Word := (bases T A).1
def right (T : Rows) (A : Flat) : Word := (bases T A).2

theorem endpoints (T : Rows) : Endpoints (family T) (left T) (right T) :=
  fun A h => Classical.choose_spec (basis_exists T A) h

theorem basis_eq {T : Rows}
    (un : UniformPairs (family T)) {A : Flat} (h : Exact (family T) A 2) :
    span2 (family T) (left T A) (right T A) = A := by
  obtain ⟨hp,hq,hn⟩ := endpoints T A h
  have hA := depth_closed _ h.1
  have hi := span2_le _ hA hp hq
  have good : Good (family T) (labels [left T A,right T A]) := by
    refine ⟨A,hA,?_⟩
    intro z hz
    simp [labels] at hz
    rcases hz with rfl | rfl
    · exact hp
    · exact hq
  have r := un _ _ hn good
  apply Classical.byContradiction
  intro he
  have hd := Depth.next r.1 hA ⟨hi,he⟩
  exact (by decide : ¬ 3 ≤ 2) (h.2 3 hd)

theorem singleton_closed {T : Rows} (ht : valid readWord T) (sm : Small T)
    (eg : EmptyGraph T) (x : Word) (hx : x ∈ T.flatten) :
    family T (One x) := by
  have h : Canon T x = One x := by
    apply incl_antisymm _ (extensive _ _)
    intro z hz
    change z = x
    apply Classical.byContradiction
    intro hn
    exact eg z x (edge_of_canon ht sm hx hn hz)
  exact h ▸ canon_closed ht sm hx

theorem site {T : Rows} {U : List Word} (hm : FranklWeakGround.Minimal T U)
    (eg : EmptyGraph T) (un : UniformPairs (family T)) {A : Flat}
    (h : Exact (family T) A 2) : Site T U A (left T A) (right T A) := by
  obtain ⟨hp,hq,hn⟩ := endpoints T A h
  have hc := depth_closed _ h.1
  exact ⟨hm.1.1,hm.1.2,hm.2.1,singleton_closed hm.1.1 hm.1.2 eg,
    grounded hc hp,grounded hc hq,hn,(basis_eq un h).symm,h.1⟩

def keyed {α β : Type} (xs : List α) (v : α → List β) : List (α × β) :=
  xs.flatMap (fun a => (v a).map (fun b => (a,b)))

theorem mem_keyed {α β : Type} {xs : List α} {v : α → List β} {a : α} {b : β} :
    (a,b) ∈ keyed xs v ↔ a ∈ xs ∧ b ∈ v a := by
  constructor
  · intro h
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,h⟩ := List.mem_map.mp h
    cases h
    exact ⟨hx,hy⟩
  · rintro ⟨ha,hb⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

theorem keyed_nd {α β : Type} {xs : List α} {v : α → List β}
    (hn : xs.Nodup) (hi : ∀ a ∈ xs, (v a).Nodup) :
    (keyed xs v).Nodup := by
  induction xs with
  | nil => simp [keyed]
  | cons a xs ih =>
    have hh := List.nodup_cons.mp hn
    have h₁ := hi a (by simp)
    have h₂ := ih hh.2 (fun x hx => hi x (by simp [hx]))
    change (((v a).map (fun b => (a,b))) ++ keyed xs v).Nodup
    apply List.nodup_append.mpr
    refine ⟨List.Pairwise.map _ (fun _ _ h e => h (congrArg Prod.snd e)) h₁,h₂,?_⟩
    rintro _ hₐ ⟨x,y⟩ hᵦ he
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hₐ
    have hax : a = x := congrArg Prod.fst he
    exact hh.1 (hax.symm ▸ (mem_keyed.mp hᵦ).1)

theorem keyed_length {α β : Type} (xs : List α) (v : α → List β) :
    (keyed xs v).length = FranklRankThreeCore.count xs (fun a => (v a).length) := by
  simp [keyed, List.length_flatMap, FranklRankThreeCore.count]

def events (T : Rows) : List Place :=
  keyed (lineList T) (fun A => hard T A (left T A) (right T A))

def slots (T : Rows) : List Place :=
  keyed (lineList T) (fun A => usable T A (left T A) (right T A))

theorem events_nd {T : Rows} (ht : valid readWord T) : (events T).Nodup :=
  keyed_nd (lines_nd ht) (fun _ _ => hard_nd ht)

theorem slots_nd {T : Rows} (ht : valid readWord T) : (slots T).Nodup :=
  keyed_nd (lines_nd ht) (fun _ _ => usable_nd ht)

theorem slots_complete (T : Rows) : Complete (family T) (left T) (right T) (slots T) := by
  intro B D h
  apply mem_keyed.mpr
  refine ⟨mem_lines.mpr h.line,usable_of_unpaid h.closed ?_ h.left h.right ?_ h.unpaid⟩
  · have h₂ : Depth (family T) D 2 := by
      rcases h.high with h₃ | h₄
      · exact drop_depth h₃.1
      · exact drop_depth (drop_depth h₄.1)
    obtain ⟨l,hn,hl,hm⟩ := depth_points h₂
    match l with
    | [p,q] =>
      exact ⟨p,q,hm p (by simp),hm q (by simp),
        fun e => (List.nodup_cons.mp hn).1 (by simp [e])⟩
    | [] => simp at hl
    | [_] => simp at hl
    | _::_::_::_ => simp at hl
  · obtain ⟨M,hM,hi⟩ := h.bounded
    exact ⟨M,hM,fun x hx => hi x (Or.inl hx),fun x hx => hi x (Or.inr hx)⟩

end
end FranklEnumerate
#print axioms FranklEnumerate.basis_eq
#print axioms FranklEnumerate.site
#print axioms FranklEnumerate.keyed_nd
#print axioms FranklEnumerate.slots_complete
