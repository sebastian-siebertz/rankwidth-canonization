module

public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset

/-! Assigning roles in Section 3.1. A local option specifies the roles
it uses and its copy. Use the empty set for role zero and a singleton
for each other role. The proof allows arbitrary sets of roles. -/
@[expose] public section
namespace Rankwidth.Roles
open Finset
variable {A R : Type} [LinearOrder A] [DecidableEq R]

/-- Two states at the same stage have lists of the same length.
Inserting a common future copy preserves their lexicographic order. -/
theorem insert_le (z : A) {xs ys : List A} (len : xs.length = ys.length) (le : xs ≤ ys) :
    xs.orderedInsert (· ≤ ·) z ≤ ys.orderedInsert (· ≤ ·) z := by
  rcases le.eq_or_lt with rfl | le
  · exact le_rfl
  apply le_of_lt
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      rw [List.orderedInsert_cons,List.orderedInsert_cons]
      rcases List.cons_lt_cons_iff.mp le with xy | ⟨rfl,t⟩
      · by_cases zx : z ≤ x
        · rw [ite_eq_left zx,ite_eq_left (zx.trans xy.le)]
          exact List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl,le⟩)
        · rw [ite_eq_right zx]
          split
          · exact List.cons_lt_cons_iff.mpr (Or.inl (lt_of_not_ge zx))
          · exact List.cons_lt_cons_iff.mpr (Or.inl xy)
      · split
        · exact List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl,le⟩)
        · exact List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl,ih (by simpa using len) t.le t⟩)

abbrev State (R A : Type) := Finset R × List A
abbrev Options (R A : Type) := Finset (Finset R × A)

def step (O : Options R A) (S : Finset (State R A)) : Finset (State R A) :=
  ((S ×ˢ O).filter fun z => Disjoint z.1.1 z.2.1).image fun z =>
    (z.1.1 ∪ z.2.1, z.1.2.orderedInsert (· ≤ ·) z.2.2)

theorem mem_step {O : Options R A} {S : Finset (State R A)} {u : State R A} :
    u ∈ step O S ↔ ∃ p ∈ S, ∃ q ∈ O, Disjoint p.1 q.1 ∧
      (p.1 ∪ q.1, p.2.orderedInsert (· ≤ ·) q.2) = u := by
  simp only [step,mem_image,mem_filter,mem_product,Prod.exists]
  aesop

def prune (S : Finset (State R A)) : Finset (State R A) :=
  S.filter fun p => ∀ q ∈ S, p.1 = q.1 → p.2 ≤ q.2

theorem prune_best {S : Finset (State R A)} {p : State R A} (hp : p ∈ S) :
    ∃ r ∈ prune S, r.1 = p.1 ∧ r.2 ≤ p.2 := by
  let T := S.filter fun q => q.1 = p.1
  have pm : p ∈ T := mem_filter.mpr ⟨hp,rfl⟩
  obtain ⟨r,hr,best⟩ := T.exists_min_image Prod.snd ⟨p,pm⟩
  obtain ⟨m,e⟩ := mem_filter.mp hr
  exact ⟨r,mem_filter.mpr ⟨m,fun q h eq => best q (mem_filter.mpr ⟨h,eq.symm.trans e⟩)⟩,
    e,best p pm⟩

theorem prune_size [Fintype R] (S : Finset (State R A)) :
    (prune S).card ≤ 2 ^ Fintype.card R := by
  have inj : Set.InjOn Prod.fst (prune S : Set (State R A)) := by
    intro x hx y hy e
    obtain ⟨m,a⟩ := mem_filter.mp hx
    obtain ⟨n,b⟩ := mem_filter.mp hy
    exact Prod.ext e (le_antisymm (a y n e) (b x m e.symm))
  rw [← card_image_of_injOn inj]
  simpa using card_le_univ ((prune S).image Prod.fst)

def all : List (Options R A) → Finset (State R A)
  | [] => {(∅,[])}
  | o :: os => step o (all os)

def scan : List (Options R A) → Finset (State R A)
  | [] => {(∅,[])}
  | o :: os => prune (step o (scan os))

theorem scan_size [Fintype R] (os : List (Options R A)) :
    (scan os).card ≤ 2 ^ Fintype.card R := by
  cases os with
  | nil => simp [scan]; exact Nat.one_le_pow _ _ (by decide)
  | cons o os => exact prune_size _

theorem lengths {os : List (Options R A)} {p : State R A} (hp : p ∈ all os) :
    p.2.length = os.length := by
  induction os generalizing p with
  | nil => simp [all] at hp; simp [hp]
  | cons o os ih =>
    obtain ⟨q,hq,r,_,_,rfl⟩ := mem_step.mp hp
    simp [List.orderedInsert_length,ih hq]

/-- Every stored state comes from an assignment. For every assignment,
we store a state on the same roles with a sequence at least as good. -/
theorem scan_correct (os : List (Options R A)) :
    scan os ⊆ all os ∧ ∀ p ∈ all os, ∃ r ∈ scan os, r.1 = p.1 ∧ r.2 ≤ p.2 := by
  induction os with
  | nil => exact ⟨Subset.refl _,fun p hp => ⟨p,hp,rfl,le_rfl⟩⟩
  | cons o os ih =>
    constructor
    · intro u hu
      obtain ⟨p,hp,q,hq,d,e⟩ := mem_step.mp (mem_filter.mp hu).1
      exact mem_step.mpr ⟨p,ih.1 hp,q,hq,d,e⟩
    · intro u hu
      obtain ⟨p,hp,q,hq,d,rfl⟩ := mem_step.mp hu
      obtain ⟨r,hr,e,t⟩ := ih.2 p hp
      have m : (r.1 ∪ q.1,r.2.orderedInsert (· ≤ ·) q.2) ∈ step o (scan os) :=
        mem_step.mpr ⟨r,hr,q,hq,by rwa [e],rfl⟩
      obtain ⟨w,hw,eq,le⟩ := prune_best m
      exact ⟨w,hw,eq.trans (by simp [e]),le.trans (insert_le _
        ((lengths (ih.1 hr)).trans (lengths hp).symm) t)⟩

end Rankwidth.Roles
