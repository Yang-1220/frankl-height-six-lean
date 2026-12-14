import AcceptanceGenerators

/- Section 4, double-hit branch. All closures are taken under a common
   closed target; no ambient top or globally total closure is required. -/
namespace FranklDouble
open FranklGenerators
universe u
variable {α : Type u} (F : Region α → Prop)

def Exact (D : Region α) (r : Nat) : Prop :=
  Depth F D r ∧ ∀ k, Depth F D k → k ≤ r

def UniformPairs : Prop :=
  ∀ x y : α, x ≠ y → Good F (labels [x,y]) →
    Exact F (cl F (labels [x,y])) 2

def merge (A B : Region α) : Region α := fun x => A x ∨ B x

def DoubleHit (a b : α) (A M : Region α) : Prop :=
  ∀ K : List α, Minimum F A M K → cl F (labels K) a ∧ cl F (labels K) b

private theorem equal_at_depth {X Y : Region α} {r : Nat}
    (hx : Depth F X r) (hy : Exact F Y r) (hi : Incl X Y) : X = Y := by
  apply Classical.byContradiction
  intro hne
  have h := hy.2 _ (Depth.next hx (depth_closed F hy.1) ⟨hi,hne⟩)
  omega

private theorem grow_data (hc : ClosedWhenGood F)
    {A M : Region α} (ha : F A) (hm : F M) (L : List α)
    (hi : Incl A M) (hl : Incl (labels L) M) :
    F (grow F A L) ∧ Incl (grow F A L) M ∧ Incl (labels L) (grow F A L) := by
  have h := (grow_le_iff F hm A L).mpr (fun x hx => hx.elim (hi x) (hl x))
  have hd := grow_closed F hc ha hm L h
  exact ⟨hd, h, fun x hx => (grow_le_iff F hd A L).mp (incl_refl _) x (Or.inr hx)⟩

private theorem forced_global (hc : ClosedWhenGood F)
    {A M : Region α} {a b : α} (ha : A = cl F (labels [a,b]))
    (hm : F M) (hd : DoubleHit F a b A M) {L : List α}
    (h : Minimum F A M L) : cl F (labels L) = M := by
  have hin : Incl (labels L) M := minimum_in_target F hm h
  have ht := hc _ ⟨M, hm, hin⟩
  obtain ⟨h1,h2⟩ := hd L h
  have hA : Incl A (cl F (labels L)) := by
    rw [ha]
    apply (cl_le_iff F ht).mpr
    intro z hz
    simp [labels] at hz
    rcases hz with rfl | rfl
    · exact h1
    · exact h2
  refine incl_antisymm ((cl_le_iff F hm).mpr hin) ?_
  rw [← h.1]
  apply (grow_le_iff F ht A L).mpr
  intro x hx
  exact hx.elim (hA x) (extensive F (labels L) x)

private theorem step_pair {u v w : α} {M : Region α} (hm : F M)
    (h : cl F (labels [u,v,w]) = M) :
    step F (cl F (labels [u,v])) w = M := by
  have hl : Incl (labels [u,v,w]) M := by
    rw [← h]
    exact extensive F _
  have hl' : Incl (labels [u,v]) M := by
    intro x hx
    apply hl
    simp [labels] at hx ⊢
    exact hx.elim Or.inl (fun e => Or.inr (Or.inl e))
  have hw : M w := hl w (by simp [labels])
  have ht := (cl_le_iff F hm).mpr hl'
  apply incl_antisymm
  · apply (cl_le_iff F hm).mpr
    intro x hx
    exact hx.elim (ht x) (fun e => e.symm ▸ hw)
  · rw [← h]
    intro x hx D hd hD
    apply hx D hd
    intro y hy
    simp [labels] at hy
    rcases hy with rfl | rfl | rfl
    · exact hD _ (Or.inl (extensive F _ _ (by simp [labels])))
    · exact hD _ (Or.inl (extensive F _ _ (by simp [labels])))
    · exact hD _ (Or.inr rfl)

private theorem swap_to_front (hc : ClosedWhenGood F)
    {u v w : α} {A M : Region α}
    (ha : F A) (hm : F M) (h : Minimum F A M [u,v,w]) :
    Minimum F A M [w,u,v] := by
  have hi : Incl A M := by rw [← h.1]; exact grow_incl F A _
  have hl : Incl (labels [u,v,w]) M := minimum_in_target F hm h
  have hl' : Incl (labels [w,u,v]) M := by
    intro y hy
    apply hl
    simp [labels] at hy ⊢
    rcases hy with h1 | h2 | h3
    · exact Or.inr (Or.inr h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inl h3)
  obtain ⟨hd,hdm,hLD⟩ := grow_data F hc ha hm _ hi hl'
  refine ⟨incl_antisymm hdm ?_,h.2⟩
  rw [← h.1]
  apply (grow_le_iff F hd _ _).mpr
  intro y hy
  rcases hy with hy | hy
  · exact grow_incl F A [w,u,v] y hy
  apply hLD
  simp [labels] at hy ⊢
  rcases hy with h1 | h2 | h3
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)
  · exact Or.inl h3

private theorem not_two (hc : ClosedWhenGood F) {A M : Region α}
    {u v w : α} (ha : F A) (hm : F M) (h : Minimum F A M [u,v,w])
    (x y : α) (hx : M x) (hy : M y) : ¬ Incl M (grow F A [x,y]) := by
  intro hle
  have hi : Incl A M := by rw [← h.1]; exact grow_incl F A _
  have hl : Incl (labels [x,y]) M := by
    intro z hz
    simp [labels] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  have he := (grow_data F hc ha hm _ hi hl).2.1
  have hk := h.2 [x,y] (incl_antisymm he hle)
  simp at hk

/-- The exact certificate for one receipt (B,S). -/
structure Receipt (A M B S : Region α) (w : α) : Prop where
  line : Exact F B 2
  plane : Exact F S 3
  top : Exact F M 5
  disjoint : ∀ t, S t → ¬ B t
  join : cl F (merge B S) = M
  cost : Minimum F B M [w]
  recover : ∀ t, A t ↔ S t ∧ step F B t ≠ M

theorem double_receipt (hc : ClosedWhenGood F) (cap : Cap F 5)
    (hp : UniformPairs F) {a b u v w : α} {A M : Region α}
    (hab : a ≠ b) (hA : A = cl F (labels [a,b]))
    (ha : F A) (hm : F M) (h : Minimum F A M [u,v,w])
    (hd : DoubleHit F a b A M) :
    Receipt F A M (cl F (labels [u,v])) (step F A w) w := by
  let B := cl F (labels [u,v])
  let S := step F A w
  have ha2 : Exact F A 2 := by
    have hsub : Incl (labels [a,b]) A := by rw [hA]; exact extensive F _
    have ht := hp a b hab ⟨A,ha,hsub⟩
    exact hA.symm ▸ ht
  have hma : Incl A M := by rw [← h.1]; exact grow_incl F A _
  have hout := minimum_outside F hc ha hm h
  have haU : ¬ A u := hout _ (by simp)
  have hmu : M u := minimum_in_target F hm h _ (by simp)
  have hmv : M v := minimum_in_target F hm h _ (by simp)
  have hmw : M w := minimum_in_target F hm h _ (by simp)
  have huv : u ≠ v := by
    intro he
    exact (List.nodup_cons.mp (minimum_nodup F hc hm h)).1 (by simp [he])
  have hl : Incl (labels [u,v]) M := by
    intro z hz
    simp [labels] at hz
    rcases hz with rfl | rfl
    · exact hmu
    · exact hmv
  have hb2 : Exact F B 2 := hp u v huv ⟨M,hm,hl⟩
  have hb := depth_closed F hb2.1
  have hbm : Incl B M := (cl_le_iff F hm).mpr hl
  have hbu : B u := extensive F (labels [u,v]) u (by simp [labels])
  have hrot := swap_to_front F hc ha hm h
  have htail : Minimum F S M [u,v] := tail_minimum F hrot
  have hsm : Incl S M := by rw [← htail.1]; exact grow_incl F S _
  have hs : F S := hc _ ⟨M,hm,(cl_le_iff F hm).mp hsm⟩
  have hsw : S w := extensive F (add A w) _ (Or.inr rfl)
  have has : Incl A S := step_incl F A w
  have hs3 : Exact F S 3 := by
    refine ⟨Depth.next ha2.1 hs (prefix_strict F [] w [u,v] hrot), ?_⟩
    intro k hk
    have hu := cost_bound F hc cap hk hm htail
    simp at hu
    omega
  have hm5 : Exact F M 5 :=
    ⟨depth_of_minimum F hc ha2.1 hm h, cap M⟩
  have hstep : step F B w = M :=
    step_pair F hm (forced_global F hc hA hm hd h)
  have hunique : ∀ t, S t → ¬ A t → step F A t = S := by
    intro t hst hat
    have hi : Incl (add A t) S := fun x hx => hx.elim (has x) (fun he => he.symm ▸ hst)
    have hc' := hc _ ⟨S,hs,hi⟩
    have hp' : Proper A (step F A t) := by
      refine ⟨step_incl F _ _, ?_⟩
      intro he
      exact hat (he.symm ▸ (show step F A t t from extensive F _ t (Or.inr rfl)))
    exact equal_at_depth F (Depth.next ha2.1 hc' hp') hs3 ((cl_le_iff F hs).mpr hi)
  let D := grow F A [u,v]
  obtain ⟨hD,_,hXD⟩ := grow_data F hc ha hm _ hma hl
  have hAD : Incl A D := grow_incl F _ _
  have hBD : Incl B D := (cl_le_iff F hD).mpr hXD
  have hno : ¬ Incl M D := not_two F hc ha hm h u v hmu hmv
  have hj : cl F (merge B S) = M := by
    refine incl_antisymm ((cl_le_iff F hm).mpr (fun z hz => hz.elim (hbm z) (hsm z))) ?_
    rw [← hstep]
    intro z hz E hE he
    apply hz E hE
    intro x hx
    rcases hx with hx | rfl
    · exact he x (Or.inl hx)
    · exact he _ (Or.inr hsw)
  have hrec : ∀ t, A t ↔ S t ∧ step F B t ≠ M := by
    intro t
    constructor
    · intro hat
      refine ⟨has t hat, ?_⟩
      intro he
      apply hno
      rw [← he]
      apply (cl_le_iff F hD).mpr
      intro x hx
      exact hx.elim (hBD x) (fun e => e.symm ▸ hAD t hat)
    · rintro ⟨hst,hne⟩
      apply Classical.byContradiction
      intro hat
      have hs' := hunique t hst hat
      have hml : Minimum F A M [u,v,t] := by
        refine ⟨?_,h.2⟩
        have htm := hsm t hst
        have hlist : Incl (labels [u,v,t]) M := by
          intro z hz
          simp [labels] at hz
          rcases hz with rfl | rfl | rfl
          · exact hmu
          · exact hmv
          · exact htm
        obtain ⟨he,hem,hxe⟩ := grow_data F hc ha hm _ hma hlist
        refine incl_antisymm hem ?_
        rw [← hj]
        apply (cl_le_iff F he).mpr
        have hbE : Incl B (grow F A [u,v,t]) := by
          apply (cl_le_iff F he).mpr
          intro z hz
          apply hxe
          simp [labels] at hz ⊢
          exact hz.elim Or.inl (fun e => Or.inr (Or.inl e))
        have hsE : Incl S (grow F A [u,v,t]) := by
          rw [← hs']
          apply (cl_le_iff F he).mpr
          intro z hz
          rcases hz with hz | rfl
          · exact grow_incl F _ _ z hz
          · exact hxe _ (by simp [labels])
        exact fun x hx => hx.elim (hbE x) (hsE x)
      exact hne (step_pair F hm (forced_global F hc hA hm hd hml))
  have hcost : Minimum F B M [w] := by
    refine ⟨hstep, ?_⟩
    intro L he
    cases L with
    | nil =>
      have he' : B = M := he
      exact False.elim (hno (he' ▸ hBD))
    | cons x xs => simp
  refine ⟨hb2,hs3,hm5,?_,hj,hcost,hrec⟩
  intro t hst hbt
  by_cases hat : A t
  · have htu : t ≠ u := fun e => haU (e ▸ hat)
    have hpB : Incl (labels [t,u]) B := by
      intro z hz
      simp [labels] at hz
      rcases hz with rfl | rfl
      · exact hbt
      · exact hbu
    have heq := equal_at_depth F (hp t u htu ⟨B,hb,hpB⟩).1 hb2
      ((cl_le_iff F hb).mpr hpB)
    have hl' : Incl (labels [u,w]) M := by
      intro z hz
      simp [labels] at hz
      rcases hz with rfl | rfl
      · exact hmu
      · exact hmw
    obtain ⟨he,_,hxe⟩ := grow_data F hc ha hm _ hma hl'
    apply not_two F hc ha hm h u w hmu hmw
    rw [← hstep]
    apply (cl_le_iff F he).mpr
    have hi : Incl B (grow F A [u,w]) := by
      rw [← heq]
      apply (cl_le_iff F he).mpr
      intro z hz
      simp [labels] at hz
      rcases hz with rfl | rfl
      · exact grow_incl F A [u,w] _ hat
      · exact hxe _ (by simp [labels])
    intro z hz
    rcases hz with hz | rfl
    · exact hi _ hz
    · exact hxe _ (by simp [labels])
  · apply hno
    rw [← hj]
    apply (cl_le_iff F hD).mpr
    have hSD : Incl S D := by
      rw [← hunique t hst hat]
      apply (cl_le_iff F hD).mpr
      intro z hz
      exact hz.elim (hAD z) (fun e => e.symm ▸ hBD t hbt)
    exact fun z hz => hz.elim (hBD z) (hSD z)

theorem receipt_injective {A A' M M' B S : Region α} {w w' : α}
    (h : Receipt F A M B S w) (h' : Receipt F A' M' B S w') :
    A = A' ∧ M = M' := by
  have he := h.join.symm.trans h'.join
  subst M'
  exact ⟨funext (fun t => propext ((h.recover t).trans (h'.recover t).symm)), rfl⟩

/-- Any list whose global closure is S gives the same join at B.
    Thus it cannot be a selected payment of cost at least two. -/
theorem receipt_unpaid {A M B S N : Region α}
    {w : α} (h : Receipt F A M B S w) {L : List α}
    (hN : F N) (hn : Minimum F B N L) (hl : cl F (labels L) = S)
    (hlen : 2 ≤ L.length) : False := by
  have hm := depth_closed F h.top.1
  have hlm : Incl (labels L) M := by
    intro x hx
    rw [← h.join]
    exact extensive F (merge B S) x (Or.inr (hl ▸ extensive F (labels L) x hx))
  have hbm : Incl B M := by rw [← h.cost.1]; exact grow_incl F _ _
  have hnm : Incl N M := by
    rw [← hn.1]
    exact (grow_le_iff F hm B L).mpr (fun x hx => hx.elim (hbm x) (hlm x))
  have hbn : Incl B N := by rw [← hn.1]; exact grow_incl F _ _
  have hsn : Incl S N := by
    rw [← hl]
    exact (cl_le_iff F hN).mpr (minimum_in_target F hN hn)
  have hmn : Incl M N := by
    rw [← h.join]
    exact (cl_le_iff F hN).mpr (fun x hx => hx.elim (hbn x) (hsn x))
  have he := incl_antisymm hmn hnm
  have hc1 := hn.2 [w] (h.cost.1.trans he)
  simp at hc1
  omega

#print axioms double_receipt
#print axioms receipt_injective
#print axioms receipt_unpaid
end FranklDouble
