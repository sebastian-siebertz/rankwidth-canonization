module

public import Rankwidth.OrientedQuery

/-! A depth-first listing using one feasibility query at each visited prefix. The waiting time counts those queries, including the first query and the final failed branches. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace Listing
variable {α β : Type} [DecidableEq α]

structure Trace (α : Type) where
  out : List α
  calls : ℕ
  before : ℕ
  after : ℕ
  delay : ℕ

namespace Trace

def dead : Trace α := ⟨[],1,1,1,1⟩

def emit (x : α) : Trace α := ⟨[x],1,1,0,1⟩

def fork (l r : Trace α) : Trace α :=
  let first := 1 + l.before + if l.out = [] then r.before else 0
  let last := if r.out = [] then l.after + r.after else r.after
  ⟨l.out ++ r.out,1 + l.calls + r.calls,first,last,
    max first (max last (max l.delay (max r.delay (l.after + r.before))))⟩

end Trace

def Split (bit : α → β → Prop) (F : Finset α) (L : List β) :=
  ∀ x ∈ F, ∀ y ∈ F, (∀ i ∈ L, bit x i ↔ bit y i) → x = y

open Classical in
def branch (bit : α → β → Prop) (F : Finset α) (i : β) (d : Bool) :=
  F.filter fun x => bit x i ↔ d = true

inductive Walk (bit : α → β → Prop) : Finset α → List β → Trace α → Prop
  | dead (L : List β) : Walk bit ∅ L .dead
  | emit (x : α) : Walk bit {x} [] (.emit x)
  | fork {F : Finset α} {i : β} {L : List β} {l r : Trace α} (live : F.Nonempty)
      (left : Walk bit (branch bit F i false) L l)
      (right : Walk bit (branch bit F i true) L r) : Walk bit F (i::L) (.fork l r)

variable {bit : α → β → Prop} {F : Finset α} {L : List β} {t : Trace α}

omit [DecidableEq α] in
theorem split_walk (ok : Split bit F L) : ∃ t, Walk bit F L t := by
  classical
  induction L generalizing F with
  | nil =>
    rcases F.eq_empty_or_nonempty with h|⟨x,m⟩
    · subst F; exact ⟨_,.dead _⟩
    have e : F = {x} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr m)
      intro y n
      exact mem_singleton.mpr (ok y n x m (by simp))
    rw [e]
    exact ⟨_,.emit _⟩
  | cons i L ih =>
    rcases F.eq_empty_or_nonempty with h|live
    · subst F; exact ⟨_,.dead _⟩
    have step (d) : Split bit (branch bit F i d) L := by
      intro x m y n same
      obtain ⟨a,p⟩ := mem_filter.mp m
      obtain ⟨b,q⟩ := mem_filter.mp n
      apply ok x a y b
      intro z v
      rcases List.mem_cons.mp v with rfl|u
      · exact p.trans q.symm
      exact same _ u
    obtain ⟨l,h⟩ := ih (step false)
    obtain ⟨r,g⟩ := ih (step true)
    exact ⟨_,.fork live h g⟩

open Classical
omit [DecidableEq α] in
theorem Walk.exact (run : Walk bit F L t) : t.out.Nodup ∧ ∀ x, x ∈ t.out ↔ x ∈ F := by
  induction run with
  | dead | emit => simp [Trace.emit,Trace.dead]
  | @fork F i L l r live left right a b =>
    simp only [Trace.fork]
    refine ⟨List.nodup_append.mpr ⟨a.1,b.1,?_⟩,?_⟩
    · rintro x m _ n rfl
      have l := (mem_filter.mp ((a.2 _).mp m)).2
      have r := (mem_filter.mp ((b.2 _).mp n)).2
      exact Bool.false_ne_true (l.mp (r.mpr rfl))
    intro x
    simp [a.2,b.2,branch]
    tauto

omit [DecidableEq α] in
theorem Walk.silent (run : Walk bit F L t) (e : t.out = []) : t.before = 1 ∧ t.after = 1 := by
  have empty : ¬ F.Nonempty := by
    rintro ⟨x,m⟩
    have := (run.exact.2 x).mpr m
    rw [e] at this
    contradiction
  cases run with
  | dead => exact ⟨rfl,rfl⟩
  | emit => simp [Trace.emit] at e
  | fork live _ _ => exact False.elim (empty live)

omit [DecidableEq α] in
theorem Walk.wait_bound (run : Walk bit F L t) :
    t.before ≤ 2*L.length+1 ∧ t.after ≤ L.length+1 ∧ t.delay ≤ 3*L.length+2 := by
  induction run with
  | dead => simp [Trace.dead]
  | emit => simp [Trace.emit]
  | @fork F i L l r live left right a b =>
    simp only [Trace.fork,List.length_cons]
    by_cases h : l.out = []
    · have := (left.silent h).1
      by_cases g : r.out = []
      · have := (right.silent g).2
        simp only [h,g,ite_true]; omega
      simp only [h,g,ite_true,ite_false]; omega
    by_cases g : r.out = []
    · have := (right.silent g).2
      simp only [h,g,ite_true,ite_false]; omega
    simp only [h,g,ite_false]; omega

omit [DecidableEq α] in
theorem Walk.total (run : Walk bit F L t) : t.calls ≤ 1 + 2 * t.out.length * L.length := by
  induction run with
  | dead | emit => simp [Trace.dead,Trace.emit]
  | @fork F i L l r live left right a b =>
    obtain ⟨x,m⟩ := live
    have h := (Walk.exact (.fork ⟨x,m⟩ left right)).2 x |>.mpr m
    have pos := List.length_pos_of_mem h
    simp only [Trace.fork,List.length_append,List.length_cons] at pos ⊢
    rw [Nat.mul_add,Nat.mul_add,add_mul,mul_one]
    omega

end Listing

end Rankwidth
end
