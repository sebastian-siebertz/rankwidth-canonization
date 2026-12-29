module

public import Rankwidth.SixProbes

/-! A record uses blanks in the positions occupied by its own
child. The pattern of blanks suffices to tell which probes to use. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Minor
open Finset
variable {V D : Type} [DecidableEq V] [DecidableEq D]
  {M : Matrix V V Bit} {c : V → D} {P : Finset V} {x y u v : V}

def record (M : Matrix V V Bit) (c : V → D) (P : Finset V) (x : V) (i : ↥P) :=
  if c x = c i then none else some (M x i)

omit [DecidableEq V] in
theorem mask_of_eq (h : record M c P x = record M c P u) : Mask c P x u := by
  intro i m
  have eq := congrFun h ⟨i,m⟩
  by_cases a : c x = c i <;> by_cases b : c u = c i <;> simp [record,a,b] at eq ⊢

omit [DecidableEq V] in
theorem bit_of_eq (h : record M c P x = record M c P u) (i : V) (m : i ∈ P)
    (diff : c x ≠ c i) : M x i = M u i := by
  have ne := mt ((mask_of_eq h) i m).mpr diff
  simpa [record,diff,ne] using congrFun h ⟨i,m⟩

theorem Reads.same (read : Reads M c P x y) (sym : ∀ i j, M i j = M j i)
    (l : record M c P x = record M c P u) (r : record M c P y = record M c P v)
    (xy : c x ≠ c y) (uv : c u ≠ c v) : M x y = M u v := by
  obtain ⟨q,_,sub,left,right,blocked⟩ := read
  apply q.same_entry _ _ (blocked x y (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) xy)
    (blocked u v (mask_of_eq l) (mask_of_eq r) uv)
  · intro j
    apply bit_of_eq l _ (sub (mem_union_right _ (mem_image_of_mem _ (mem_univ j))))
    exact fun e => left (mem_image.mpr ⟨j,mem_univ _,e.symm⟩)
  · intro i
    rw [sym _ y,sym _ v]
    apply bit_of_eq r _ (sub (mem_union_left _ (mem_image_of_mem _ (mem_univ i))))
    exact fun e => right (mem_image.mpr ⟨i,mem_univ _,e.symm⟩)

theorem Complete.same (all : Complete M c P) (sym : ∀ i j, M i j = M j i)
    (l : record M c P x = record M c P u) (r : record M c P y = record M c P v)
    (xy : c x ≠ c y) (uv : c u ≠ c v) : M x y = M u v := by
  rcases all x y xy with a | b
  · exact a.same sym l r xy uv
  · rw [sym x y,sym u v]
    exact b.same sym r l xy.symm uv.symm

open Classical in
def lookup (M : Matrix V V Bit) (c : V → D) (P : Finset V)
    (l r : ↥P → Option Bit) : Bit :=
  if ∃ x y, c x ≠ c y ∧ record M c P x = l ∧ record M c P y = r ∧ M x y = 1 then 1 else 0

theorem Complete.lookup_eq (all : Complete M c P) (sym : ∀ i j, M i j = M j i)
    (xy : c x ≠ c y) :
    lookup M c P (record M c P x) (record M c P y) = M x y := by
  unfold lookup
  split
  · next yes =>
    obtain ⟨u,v,ne,l,r,e⟩ := yes
    exact e.symm.trans (all.same sym l r ne xy)
  · next no =>
    exact (by decide : ∀ t : Bit, t ≠ 1 → 0 = t) _ (fun e => no ⟨x,y,xy,rfl,rfl,e⟩)

end Rankwidth.Minor
end
