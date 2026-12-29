module

public import Rankwidth.Roles
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Finset.Union

/-! A scan over the children is equivalent to assigning each nonzero role
to precisely one child and taking the least sorted list of their copies. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Roles
open Finset
variable {D R A : Type} [DecidableEq R] [Fintype R] [LinearOrder A]

def charge : Option R → Finset R
  | none => ∅
  | some r => {r}

omit [DecidableEq R] [Fintype R] in
theorem mem_charge {u : Option R} {r : R} : r ∈ charge u ↔ u = some r := by
  cases u <;> simp [charge,eq_comm]

def options (choices : D → Option R → Finset A) (d : D) : Options R A :=
  univ.biUnion fun u => (choices d u).image fun a => (charge u,a)

theorem mem_options {choices : D → Option R → Finset A} {d : D} {v : Finset R × A} :
    v ∈ options choices d ↔ ∃ u a, a ∈ choices d u ∧ (charge u,a) = v := by
  simp [options]

def sorted (ds : List D) (g : D → A) := (ds.map g).insertionSort (· ≤ ·)

structure Fits (choices : D → Option R → Finset A) (ds : List D) (p : State R A)
    (f : D → Option R) (g : D → A) : Prop where
  local_ok : ∀ i ∈ ds, g i ∈ choices i (f i)
  used : ∀ r, r ∈ p.1 ↔ ∃ i ∈ ds, f i = some r
  unique : ∀ i ∈ ds, ∀ j ∈ ds, ∀ r, f i = some r → f j = some r → i = j
  copies : sorted ds g = p.2

variable {choices : D → Option R → Finset A} {ds : List D} {p : State R A}

theorem from_assignment {f : D → Option R} {g : D → A}
    (nd : ds.Nodup) (h : Fits choices ds p f g) : p ∈ all (ds.map (options choices)) := by
  induction ds generalizing p with
  | nil =>
    have e : p.1 = ∅ := by ext r; simp [h.used]
    have l : p.2 = [] := by simpa [sorted] using h.copies.symm
    exact mem_singleton.mpr (Prod.ext e l)
  | cons d ds ih =>
    obtain ⟨outside,nodup⟩ := List.nodup_cons.mp nd
    let T := univ.filter fun r => ∃ i ∈ ds, f i = some r
    have occ (r) : r ∈ T ↔ ∃ i ∈ ds, f i = some r := by simp [T]
    have rest : Fits choices ds (T,sorted ds g) f g :=
      ⟨fun i m => h.local_ok i (List.mem_cons_of_mem _ m),occ,
        fun i m j n => h.unique _ (List.mem_cons_of_mem _ m) _ (List.mem_cons_of_mem _ n),rfl⟩
    refine mem_step.mpr ⟨_,ih nodup rest,_,mem_options.mpr
      ⟨f d,g d,h.local_ok d (by simp),rfl⟩,?_,Prod.ext ?_ (by simpa only [sorted,List.map_cons,List.insertionSort_cons] using h.copies)⟩
    · apply disjoint_left.mpr
      intro r m n
      obtain ⟨i,hi,e⟩ := (occ r).mp m
      have eq := h.unique d (by simp) i (List.mem_cons_of_mem _ hi) r (mem_charge.mp n) e
      exact outside (eq.symm ▸ hi)
    · change T ∪ charge (f d) = p.1
      ext r
      simp only [mem_union,occ,mem_charge,h.used,List.mem_cons]
      grind

theorem assignment_of_all [Nonempty A] (nd : ds.Nodup)
    (h : p ∈ all (ds.map (options choices))) : ∃ f g, Fits choices ds p f g := by
  classical
  induction ds generalizing p with
  | nil =>
    simp [all] at h
    subst p
    exact ⟨fun _ => none,fun _ => Classical.arbitrary _,by constructor <;> simp [sorted]⟩
  | cons d ds ih =>
    obtain ⟨outside,nodup⟩ := List.nodup_cons.mp nd
    obtain ⟨q,m,v,n,dis,rfl⟩ := mem_step.mp h
    obtain ⟨u,a,allowed,rfl⟩ := mem_options.mp n
    obtain ⟨f,g,ok⟩ := ih nodup m
    let F := Function.update f d u
    let G := Function.update g d a
    have ne (i) (m : i ∈ ds) : i ≠ d := fun e => outside (e ▸ m)
    have ef (i) (m : i ∈ ds) : F i = f i := Function.update_of_ne (ne i m) ..
    have eg (i) (m : i ∈ ds) : G i = g i := Function.update_of_ne (ne i m) ..
    have hd : F d = u := Function.update_self ..
    have ha : G d = a := Function.update_self ..
    have sep (i) (hi : i ∈ ds) (r) (e : F i = some r) (t : F d = some r) : False :=
      disjoint_left.mp dis ((ok.used r).mpr ⟨i,hi,(ef i hi).symm.trans e⟩)
        (mem_charge.mpr (hd.symm.trans t))
    refine ⟨F,G,?_,?_,?_,?_⟩
    · intro i mi
      rcases List.mem_cons.mp mi with rfl | m
      · rwa [ha,hd]
      · rw [ef i m,eg i m]
        exact ok.local_ok i m
    · intro r
      change r ∈ q.1 ∪ charge u ↔ _
      rw [mem_union,ok.used,mem_charge]
      simp only [List.mem_cons]
      grind
    · intro i mi j mj r a b
      rcases List.mem_cons.mp mi with rfl | l <;> rcases List.mem_cons.mp mj with rfl | t
      · rfl
      · exact (sep _ t r b a).elim
      · exact (sep _ l r a b).elim
      · exact ok.unique _ l _ t r ((ef i l).symm.trans a) ((ef j t).symm.trans b)
    · have eq : ds.map G = ds.map g := List.map_congr_left eg
      simp only [sorted,List.map_cons,eq,ha,List.insertionSort_cons]
      rw [show (ds.map g).insertionSort (· ≤ ·) = q.2 from ok.copies]

def Exact (f : D → Option R) := ∀ r, ∃! i, f i = some r

structure Enumeration (D : Type) where
  seq : List D
  once : seq.Nodup
  total : ∀ i, i ∈ seq

variable (ds : Enumeration D) (choices : D → Option R → Finset A)

def feasible (s : List A) :=
  ∃ (f : D → Option R) (g : D → A), Exact f ∧ (∀ i, g i ∈ choices i (f i)) ∧ sorted ds.seq g = s

def found (s : List A) := (univ,s) ∈ scan (ds.seq.map (options choices))

theorem all_iff [Nonempty A] (s : List A) :
    (univ,s) ∈ all (ds.seq.map (options choices)) ↔ feasible ds choices s := by
  constructor
  · intro h
    obtain ⟨f,g,ok⟩ := assignment_of_all ds.once h
    refine ⟨f,g,?_,fun i => ok.local_ok _ (ds.total i),ok.copies⟩
    intro r
    obtain ⟨i,m,e⟩ := (ok.used r).mp (mem_univ _)
    exact ⟨i,e,fun j eq => ok.unique _ (ds.total j) _ m r eq e⟩
  · rintro ⟨f,g,h,a,e⟩
    apply from_assignment (f := f) (g := g) ds.once
    refine ⟨fun i _ => a i,fun r => ⟨fun _ => ?_,fun _ => mem_univ _⟩,
      fun i _ j _ r hi hj => (h r).unique hi hj,e⟩
    obtain ⟨i,m,_⟩ := h r
    exact ⟨i,ds.total i,m⟩

theorem found_iff [Nonempty A] (s : List A) :
    found ds choices s ↔ feasible ds choices s ∧ ∀ t, feasible ds choices t → s ≤ t := by
  let os := ds.seq.map (options choices)
  have dominates (t) (h : feasible ds choices t) : ∃ w, found ds choices w ∧ w ≤ t := by
    obtain ⟨⟨u,w⟩,m,e,l⟩ := (scan_correct os).2 _ ((all_iff ds choices t).mpr h)
    change u = univ at e
    subst u
    exact ⟨w,m,l⟩
  have real (t) (h : found ds choices t) := (all_iff ds choices t).mp ((scan_correct os).1 h)
  constructor
  · intro h
    refine ⟨real _ h,?_⟩
    intro t ht
    obtain ⟨w,m,l⟩ := dominates t ht
    change (univ,s) ∈ scan os at h
    change (univ,w) ∈ scan os at m
    have equal : ∀ L : List (Options R A), (univ,s) ∈ scan L → (univ,w) ∈ scan L → s ≤ w := by
      rintro (_|⟨o,tail⟩) i j
      · simp only [scan,mem_singleton,Prod.mk.injEq] at i j
        rw [i.2,j.2]
      · simp only [scan,prune,mem_filter] at i j
        exact i.2 _ j.1 rfl
    exact (equal os h m).trans l
  · rintro ⟨a,b⟩
    obtain ⟨w,m,l⟩ := dominates _ a
    rwa [le_antisymm (b w (real _ m)) l]

end Rankwidth.Roles
end
