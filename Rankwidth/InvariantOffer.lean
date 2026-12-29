module

public import Rankwidth.SelectOffer

/-! Isomorphism transport for all choices in the search. The charts
and the enumerations on the two inputs need no compatibility. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Probe.Offer
open Finset Matrix Minor Roles Layout
variable {V D A T : Type} [DecidableEq D] [LinearOrder A] [Nonempty A] [Fintype T]
  {c : V → D} {M : Matrix V V Bit} {b : ℕ} {o : Offer b}
  (ds : Enumeration D) (build : ∀ r z : ℕ, Make c (Fin r) (Fin z) A)
  (t : Chart M c T) (order : Offer b ↪ ℕ)

variable {W E U : Type} [DecidableEq E] [Fintype U]
  {d : W → E} {N : Matrix W W Bit}
  (es : Enumeration E) (make : ∀ r z : ℕ, Make d (Fin r) (Fin z) A)
  (u : Chart N d U) {e : V ≃ W} {a : D ≃ E}

structure Correspond (e : V ≃ W) (a : D ≃ E) (M : Matrix V V Bit) (N : Matrix W W Bit)
    (build : ∀ r z : ℕ, Make c (Fin r) (Fin z) A) (make : ∀ r z : ℕ, Make d (Fin r) (Fin z) A) : Prop where
  child : ∀ x, d (e x) = a (c x)
  edge : ∀ x y, M x y = N (e x) (e y)
  copies : ∀ r z i j k (l : {x // c x = i} → Fin z → Option Bit)
    (w : {y // d y = j} → Fin z → Option Bit), a i = j →
    (∀ (x : {x // c x = i}) (y : {y // d y = j}), e x.val = y.val → l x = w y) → build r z i k l = make r z j k w

omit [DecidableEq D] [LinearOrder A] [Nonempty A] [DecidableEq E] in
theorem Correspond.symm (iso : Correspond e a M N build make) :
    Correspond e.symm a.symm N M make build := by
  constructor
  · intro y
    simpa using (congrArg a.symm (iso.child (e.symm y))).symm
  · intro x y
    simpa using (iso.edge (e.symm x) (e.symm y)).symm
  · intro r z i j k l w eq agree
    exact (iso.copies r z j i k w l (a.symm_apply_eq.mp eq).symm
      (fun x y h => (agree y x (e.symm_apply_eq.mpr h.symm)).symm)).symm

omit [Nonempty A] in
theorem transfer (iso : Correspond e a M N build make) (o : Offer b) (s : List A) :
    actual ds (build o.r (6*o.d)) o.layout.role M o.table s →
    actual es (make o.r (6*o.d)) o.layout.role N o.table s :=
  actual_map _ _ _ _ _ _ _ e a iso.child iso.edge
    (fun i r l w h => iso.copies _ _ _ _ _ _ _ rfl (by
      intro x y eq
      exact (h x).trans (congrArg w (Subtype.ext eq))))

theorem winner_map (live : Available M build) (full : Available N make)
    (iso : Correspond e a M N build make) (o : Offer b) (s : List A) :
    Winner ds build t order o s ↔ Winner es make u order o s := by
  have act (p : Offer b) : actual ds (build p.r (6*p.d)) p.layout.role M p.table =
      actual es (make p.r (6*p.d)) p.layout.role N p.table :=
    funext fun l => propext ⟨transfer ds build es make iso p l,
      transfer es make ds build (iso.symm build make) p l⟩
  have poss (p : Offer b) : Possible M c p ↔ Possible N d p := by
    have test (p : Offer b) : Possible M c p ↔
        ∃ l, actual ds (build p.r (6*p.d)) p.layout.role M p.table l := by
      constructor
      · rintro ⟨f,v,h,m,r⟩
        choose g w using live p.r (6*p.d) f v
        exact ⟨_,f,v,g,h,m,r,w,rfl⟩
      · rintro ⟨l,f,v,g,h,m,r,_⟩
        exact ⟨f,v,h,m,r⟩
    rw [test p,act p]
    constructor
    · rintro ⟨l,f,v,g,h,m,r,_⟩
      exact ⟨f,v,h,m,r⟩
    · rintro ⟨f,v,h,m,r⟩
      choose g w using full p.r (6*p.d) f v
      exact ⟨_,f,v,g,h,m,r,w,rfl⟩
  rw [winner_iff ds build t order live,winner_iff es make u order full,act]
  simp only [Best,poss]

omit [DecidableEq D] [Nonempty A] [Fintype T] in
theorem winner_unique {p : Offer b} {s l : List A}
    (x : Winner ds build t order o s) (y : Winner ds build t order p l) :
    o = p ∧ s = l := by
  have e := order.injective (le_antisymm (x.2 _ _ y.1) (y.2 _ _ x.1))
  subst p
  exact ⟨rfl,le_antisymm (x.1.1.2 _ y.1.1.1) (y.1.1.2 _ x.1.1.1)⟩

end Rankwidth.Probe.Offer
end
