module

public import Rankwidth.Tangles

/-! Section 6.1. We count atoms instead of using rational probabilities.
The only structural input beyond the terminal tangle conditions is the
rounded cut from Section 5.3 of Hexagon 2612.07401v1. -/
@[expose] public section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {X Y : Finset V} {k p : ℕ}

def Balanced (X Y : Finset V) (r : ℕ) :=
  X.card ≤ r*(X ∩ Y).card ∧ X.card ≤ r*(X ∩ Yᶜ).card

theorem Balanced.flip {r} (h : Balanced X Y r) : Balanced X Yᶜ r :=
  ⟨h.2,by rw [compl_compl]; exact h.1⟩

theorem Balanced.part (h : Balanced X Y 6) :
    X.card ≤ 6*(X ∩ Y).card ∧ 6*(X ∩ Y).card ≤ 5*X.card := by
  have t := h.2
  rw [← sdiff_eq_inter_compl] at t
  have := card_sdiff_add_card_inter X Y
  exact ⟨h.1,by omega⟩

theorem Balanced.six (h : Balanced X Y 3) : Balanced X Y 6 := by
  obtain ⟨l,r⟩ := h
  constructor <;> omega

/-- If no cut of order at most t balances X, the minority sides
give a tangle. The strict one-third threshold rules out triple covers. -/
def minority (f : Finset V → ℕ) (X : Finset V) (t : ℕ) (h : Connectivity f)
    (size : 6 ≤ X.card) (no : ∀ Y, f Y ≤ t → ¬ Balanced X Y 3) : Tangle f t where
  small Y := f Y ≤ t ∧ 3*(X ∩ Y).card < X.card
  low _ m := m.1
  orient Y low := by
    have q := no Y low
    unfold Balanced at q
    have e := card_sdiff_add_card_inter X Y
    rw [sdiff_eq_inter_compl] at e
    rw [h.symm]; omega
  single x low := by
    have r := card_le_card (inter_subset_right (s₁ := X) (s₂ := {x}))
    rw [card_singleton] at r
    exact ⟨low,by omega⟩
  three A B C a b c := by
    intro cover
    have sum := card_union_le (X ∩ (A ∪ B)) (X ∩ C)
    rw [← inter_union_distrib_left,cover,inter_univ,inter_union_distrib_left] at sum
    have := card_union_le (X ∩ A) (X ∩ B)
    have := a.2
    have := b.2
    have := c.2
    omega

/-- Terminal data, allowing p = 0. Uniqueness is stated only for
orders at most p. At order t+1 the low cuts have order at most t. -/
structure Terminal (f : Finset V → ℕ) (k p : ℕ) where
  small : Finset V → Prop
  low : ∀ S, small S → f S < p
  orient : ∀ S, f S < p → (small Sᶜ ↔ ¬ small S)
  cover : ∀ S T U, small S → small T → f U < p → U ⊆ S ∪ T → small U
  unique : ∀ t < p, ∀ z : Tangle f t, ∀ S, f S ≤ t → (small S ↔ z.small S)
  maximal : p ≤ k → Tangle f p → False
  realized : ∀ i, p = i+1 → ∃ t : Tangle f i, small = t.small

namespace Terminal
variable (T : Terminal f k p)

def Weak (X : Finset V) := ∃ S, T.small S ∧ X ⊆ S

def Suitable (X : Finset V) := T.Weak X ∨
  ∀ A B, T.small A → T.small B → ¬ Xᶜ ⊆ A ∪ B

theorem hereditary (ok : T.Suitable X) (sub : Y ⊆ X) : T.Suitable Y := by
  rcases ok with ⟨S,h,m⟩ | no
  · exact Or.inl ⟨S,h,sub.trans m⟩
  · exact Or.inr fun A B a b n => no A B a b ((compl_subset_compl.mpr sub).trans n)

variable (h : Connectivity f)
include h

theorem weak_cut (size : 6 ≤ X.card) (weak : T.Weak X) :
    ∃ Y, Balanced X Y 6 ∧ f (X ∩ Y) ≤ f X := by
  classical
  let F := univ.filter (fun S => T.small S ∧ X ⊆ S)
  have mem (S) : S ∈ F ↔ T.small S ∧ X ⊆ S := by simp [F]
  obtain ⟨W,w,sub⟩ := weak
  obtain ⟨S,s,least⟩ := F.exists_min_image f ⟨W,(mem W).mpr ⟨w,sub⟩⟩
  obtain ⟨small,inside⟩ := (mem S).mp s
  have lt := T.low S small
  have bal : ∃ U, f U ≤ f S ∧ Balanced X U 3 := by
    by_contra! no
    have m := (T.unique (f S) lt (minority f X _ h size no) S le_rfl).mp small
    have q : 3*(X ∩ S).card < X.card := m.2
    rw [inter_eq_left.mpr inside] at q
    omega
  obtain ⟨U,low,b⟩ := bal
  have side : ∃ Y, T.small Y ∧ f Y ≤ f S ∧ Balanced X Y 3 := by
    by_cases sm : T.small U
    · exact ⟨U,sm,low,b⟩
    exact ⟨Uᶜ,(T.orient U (low.trans_lt lt)).mpr sm,by rwa [h.symm],b.flip⟩
  obtain ⟨Y,y,sle,both⟩ := side
  refine ⟨Y,both.six,?_⟩
  by_contra! bad
  have := h.submod X Y
  have u := T.cover _ _ (X ∪ Y) small y (by omega) (union_subset_union inside (Subset.refl _))
  have := least _ ((mem _).mpr ⟨u,subset_union_left⟩)
  omega

/-- The nonweak case uses rounding only at the largest possible order. -/
theorem balanced_subset (pos : 1 ≤ k) (size : 6*k ≤ X.card) (ok : T.Suitable X)
    (rounded : ∃ Y, f Y ≤ k ∧ Balanced X Y 6) :
    ∃ Z ⊆ X, X.card ≤ 6*Z.card ∧ 6*Z.card ≤ 5*X.card ∧ f Z ≤ f X := by
  suffices ∃ Y, Balanced X Y 6 ∧ f (X ∩ Y) ≤ f X by
    obtain ⟨Y,b,lo⟩ := this
    exact ⟨_,inter_subset_left,b.part.1,b.part.2,lo⟩
  by_cases weak : T.Weak X
  · exact T.weak_cut h (by omega) weak
  have no := ok.resolve_left weak
  have bal : ∃ Y, f Y ≤ p ∧ Balanced X Y 6 := by
    by_cases lo : p ≤ k
    · by_contra! bad
      exact T.maximal lo (minority f X _ h (by omega) (fun Y y b => bad Y y b.six))
    obtain ⟨Y,y,b⟩ := rounded
    exact ⟨Y,by omega,b⟩
  obtain ⟨Y,y,b⟩ := bal
  by_cases l : f (X ∩ Y) ≤ f X
  · exact ⟨Y,b,l⟩
  by_cases r : f (X ∩ Yᶜ) ≤ f X
  · exact ⟨Yᶜ,b.flip,r⟩
  have left := h.submod X Y
  have right := h.submod X Yᶜ
  rw [h.symm] at right
  have sm (U : Finset V) (lt : f (X ∪ U) < p) : T.small (X ∪ U)ᶜ :=
    (T.orient _ lt).mpr (fun s => weak ⟨_,s,subset_union_left⟩)
  exfalso
  apply no _ _ (sm Y (by omega)) (sm Yᶜ (by omega))
  intro i hi
  simp only [mem_compl,mem_union] at *
  tauto

end Terminal
end Rankwidth
