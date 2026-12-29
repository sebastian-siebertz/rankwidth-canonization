module

public import Rankwidth.Reward

/-! The three outcomes of the search in Section 6.2. The two families
are defined by their mathematical predicates, including all ties. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {D : Type} [Fintype D] [DecidableEq D]
  {X : Finset D} {f : Finset D → ℕ} {F : Finset (Finset D)}

def largestSides (f : Finset D → ℕ) (X : Finset D) : Finset (Finset D) := by
  classical
  exact X.powerset.filter fun A => A ⊂ X ∧ f A ≤ f X ∧
    ∀ B, B ⊂ X → f B ≤ f X → B.card ≤ A.card

theorem mem_largest (A : Finset D) :
    A ∈ largestSides f X ↔ A ⊂ X ∧ f A ≤ f X ∧
      ∀ B, B ⊂ X → f B ≤ f X → B.card ≤ A.card := by
  simp only [largestSides,mem_filter,mem_powerset]
  exact ⟨And.right,fun p => ⟨p.1.1,p⟩⟩

omit [Fintype D] in
theorem cover_size (inside : ∀ A ∈ F, A ⊂ X)
    (cover : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → A ∪ B = X) : F.card ≤ X.card := by
  classical
  have pick : ∀ A : ↥F, ∃ x ∈ X, x ∉ (A : Finset D) :=
    fun A => exists_of_ssubset (inside _ A.property)
  choose g h using pick
  have inj : Function.Injective g := by
    intro A B eq
    apply Subtype.ext
    by_contra ne
    have mem := (h A).1
    rw [← cover _ A.property _ B.property ne] at mem
    have m := (mem_union.mp mem).resolve_left (h A).2
    exact (h B).2 (eq ▸ m)
  have size := card_le_card_of_injOn (s := (univ : Finset ↥F)) (t := X)
    g (fun A _ => (h A).1) inj.injOn
  simpa using size

structure CoverSplit (f : Finset D → ℕ) (X : Finset D) (F : Finset (Finset D)) : Prop where
  many : F.Nonempty
  bounded : F.card ≤ X.card
  proper : ∀ A ∈ F, A.Nonempty ∧ A ⊂ X
  covers : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → A ∪ B = X
  unions : ∀ G ⊆ F, f (X \ G.biUnion (fun A => X \ A)) ≤ f X

structure Tests (f : Finset D → ℕ) (X : Finset D) (F : Finset (Finset D))
    (size order : ℕ) : Prop where
  many : F.Nonempty
  bounded : F.card ≤ size
  proper : ∀ A ∈ F, A.Nonempty ∧ A ⊂ X ∧ f A ≤ order

theorem largest_split (h : Connectivity f) (pos : X.Nonempty)
    (span : ∀ Y ⊆ X, X.card ≤ 128*Y.card → f X ≤ f Y)
    (bal : ∃ Z ⊆ X, X.card ≤ 6*Z.card ∧ 6*Z.card ≤ 5*X.card ∧ f Z ≤ f X) :
    CoverSplit f X (largestSides f X) ∨ Tests f X (largestSides f X) 6 (f X) := by
  classical
  obtain ⟨Z,sub,mass,upper,lo⟩ := bal
  have nz := card_pos.mpr pos
  have strict : Z ⊂ X := Finset.ssubset_iff_subset_ne.mpr
    ⟨sub,fun e => by rw [e] at upper; omega⟩
  let P := X.powerset.filter fun B => B ⊂ X ∧ f B ≤ f X
  have mem (B) : B ∈ P ↔ B ⊂ X ∧ f B ≤ f X := by
    simp only [P,mem_filter,mem_powerset]
    exact ⟨And.right,fun t => ⟨t.1.1,t⟩⟩
  obtain ⟨A,a,maxi⟩ := P.exists_max_image card ⟨Z,(mem _).mpr ⟨strict,lo⟩⟩
  have ne : (largestSides f X).Nonempty := ⟨A,(mem_largest _).mpr
    ⟨((mem _).mp a).1,((mem _).mp a).2,fun B s l => maxi B ((mem B).mpr ⟨s,l⟩)⟩⟩
  have good (B) (b : B ∈ largestSides f X) : B ⊂ X ∧ f B ≤ f X ∧ X.card ≤ 6*B.card := by
    obtain ⟨s,l,m⟩ := (mem_largest _).mp b
    exact ⟨s,l,mass.trans (Nat.mul_le_mul_left _ (m Z strict lo))⟩
  have non (B) (b : B ∈ largestSides f X) : B.Nonempty := by
    have := (good B b).2.2
    exact card_pos.mp (by omega)
  rcases largest_dichotomy h pos span good (fun B b => ((mem_largest _).mp b).2.2) with c | s
  · left
    refine ⟨ne,cover_size (fun B b => (good B b).1) c,
      fun B b => ⟨non B b,(good B b).1⟩,c,?_⟩
    intro G g
    exact cover_intersections h (fun B b => ⟨(good B (g b)).1.1,(good B (g b)).2.1⟩)
      (fun B b C d => c B (g b) C (g d))
  · exact Or.inr ⟨ne,s,fun B b => ⟨non B b,(good B b).1,(good B b).2.1⟩⟩

variable {V : Type} [Fintype V] [DecidableEq V]
  (M : Matrix V V Bit) (a : V → D)

def flatTests (X : Finset D) : Finset (Finset D) := by
  classical
  exact univ.filter fun Y => Y.Nonempty ∧ ∃ p : Patterns M (expand a X), p ≠ 0 ∧
    Best (cutRank M ∘ expand a) X (flat M a X p) Y

theorem division (sym : ∀ i j, M i j = M j i) {k p : ℕ}
    (T : Terminal (cutRank M ∘ expand a) k p)
    (pos : 1 ≤ k) (size : 6*k ≤ X.card) (ok : T.Suitable X)
    (rounded : ∃ Y, cutRank M (expand a Y) ≤ k ∧ Balanced X Y 6) :
    let r := cutRank M ∘ expand a
    let q := r X
    Tests r X (flatTests M a X) (2^q-1) (128*(q+1)) ∨
      (flatTests M a X = ∅ ∧ (CoverSplit r X (largestSides r X) ∨
        Tests r X (largestSides r X) 6 q)) := by
  classical
  intro r q
  have h : Connectivity r := (cutRank_connectivity M sym).contract a
  have live : X.Nonempty := card_pos.mp (by omega)
  let P := Patterns M (expand a X)
  let : Fintype P := Fintype.ofFinite _
  let Y := fun p : P => (best_exists h X (flat M a X p)).choose
  have best (p : P) : Best r X (flat M a X p) (Y p) := (best_exists h _ _).choose_spec.1
  have mem (Z) : Z ∈ flatTests M a X ↔ Z.Nonempty ∧ ∃ p : P, p ≠ 0 ∧ Y p = Z := by
    simp only [flatTests,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨n,t,z,b⟩
      exact ⟨n,t,z,((best_exists h _ _).choose_spec.2 Z b).symm⟩
    · rintro ⟨n,t,z,rfl⟩; exact ⟨n,t,z,best t⟩
  by_cases ne : (flatTests M a X).Nonempty
  · left
    refine ⟨ne,?_,?_⟩
    · have sub : flatTests M a X ⊆ (univ.erase (0 : P)).image Y := by
        intro Z m
        obtain ⟨_,t,z,rfl⟩ := (mem Z).mp m
        exact mem_image.mpr ⟨t,mem_erase.mpr ⟨z,mem_univ _⟩,rfl⟩
      apply (card_le_card sub).trans
      apply card_image_le.trans
      rw [card_erase_of_mem (mem_univ _),card_univ,← Nat.card_eq_fintype_card]
      exact le_of_eq (congrArg (· - 1) (patterns_card M _))
    · intro Z m
      obtain ⟨n,t,z,rfl⟩ := (mem Z).mp m
      have strict := flat_proper M a X z
      have zero : r ∅ = 0 := by
        have e : expand a ∅ = ∅ := by ext; simp [mem_expand]
        change cutRank M (expand a ∅) = 0
        rw [e,cutRank]
        simpa using (rectangle M ∅ ∅ᶜ).rank_le_card_height
      exact ⟨n,⟨(best t).inside.trans strict.1,fun rev => strict.2 (rev.trans (best t).inside)⟩,
        (best t).order zero live strict.1⟩
  · right
    refine ⟨not_nonempty_iff_eq_empty.mp ne,largest_split h live ?_
      (T.balanced_subset h pos size ok rounded)⟩
    apply failed_search M a live
    intro t z
    have e : Y t = ∅ := not_nonempty_iff_eq_empty.mp
      (fun n => ne ⟨_,(mem _).mpr ⟨n,t,z,rfl⟩⟩)
    rw [← e]
    exact best t

end Rankwidth
end
