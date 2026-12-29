module

public import Rankwidth.Assignments
public import Rankwidth.Stored

/-! Compare the compressed search with direct enumeration of vertices.
The type table may put arbitrary bits in unused entries. A successful
assignment witnesses every lookup made between different children. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Probe
open Roles Finset
variable {V D R T Z A : Type} [DecidableEq D] [DecidableEq R]
  {M : Matrix V V Bit} {c : V → D} {b : ℕ}

structure Chart (M : Matrix V V Bit) (c : V → D) (T : Type) where
  code : V → T
  lookup : T → T → Bit
  correct : ∀ x y, c x ≠ c y → lookup (code x) (code y) = M x y

theorem chart_exists [Fintype V] [DecidableEq V] [Fintype D]
    (sym : ∀ i j, M i j = M j i) (h : BoundedUnions M c b) :
    Nonempty (Chart M c (Fin ((2*b+1)*2^b))) := by
  classical
  obtain ⟨t,ok⟩ := temporary_types sym h
  have cell (a b) : ∃ v, ∀ x y, c x ≠ c y → t x = a → t y = b → v = M x y := by
    by_cases h : ∃ x y, c x ≠ c y ∧ t x = a ∧ t y = b
    · obtain ⟨x,y,n,l,r⟩ := h
      exact ⟨M x y,fun u v e p q => ok _ _ _ _ n e (l.trans p.symm) (r.trans q.symm)⟩
    · exact ⟨0,fun x y n p q => (h ⟨x,y,n,p,q⟩).elim⟩
  choose L same using cell
  exact ⟨t,L,fun x y n => same _ _ x y n rfl rfl⟩

abbrev Make (c : V → D) (R Z A : Type) :=
  ∀ d : D, Option R → ({x // c x = d} → Z → Option Bit) → Finset A

def mask (M : Matrix V V Bit) (c : V → D) (v : Z → V) (x : V) (z : Z) :=
  if c x = c (v z) then none else some (M x (v z))

def common (M : Matrix V V Bit) (c : V → D) (v : Z → V) : Matrix Z Z Bit :=
  Matrix.of fun i j => (mask M c v (v i) j).getD 0

variable (ds : Enumeration D) (make : Make c R Z A) (role : Z → R)
  (t : Chart M c T) (want : Z → T)

def compressed : Matrix Z Z Bit :=
  Matrix.of fun i j => if role i = role j then 0 else t.lookup (want i) (want j)

def report (r : Option R) (x : V) (i : Z) :=
  if r = some (role i) then none else some (t.lookup (t.code x) (want i))

def hasTypes (d : D) (r : Option R) :=
  ∀ i, r = some (role i) → ∃ x, c x = d ∧ t.code x = want i

open Classical in
def choices (d : D) (r : Option R) :=
  if hasTypes role t want d r then make d r (fun x => report role t want r x.val) else ∅

variable [LinearOrder A]

def actual (M : Matrix V V Bit) (C : Matrix Z Z Bit) (s : List A) :=
  ∃ (f : D → Option R) (v : Z → V) (g : D → A), Exact f ∧
    (∀ i, f (c (v i)) = some (role i)) ∧ common M c v = C ∧
    (∀ d, g d ∈ make d (f d) (fun x => mask M c v x.val)) ∧ sorted ds.seq g = s

variable {role t want} {f : D → Option R} {v : Z → V}

omit [DecidableEq D] [DecidableEq R] in
theorem same_child (hf : Exact f) (pos : ∀ i, f (c (v i)) = some (role i)) (x i) :
    c x = c (v i) ↔ f (c x) = some (role i) :=
  ⟨fun e => e.symm ▸ pos i,fun e => (hf _).unique e (pos i)⟩

theorem common_eq (hf : Exact f) (pos : ∀ i, f (c (v i)) = some (role i))
    (ty : ∀ i, t.code (v i) = want i) : common M c v = compressed role t want := by
  ext i j
  have e : c (v i) = c (v j) ↔ role i = role j := by rw [same_child hf pos,pos,Option.some.injEq]
  by_cases n : c (v i) = c (v j)
  · simp [common,mask,compressed,n,e.mp n]
  · simp [common,mask,compressed,n,mt e.mpr n,← ty,t.correct _ _ n]

theorem report_eq (hf : Exact f) (pos : ∀ i, f (c (v i)) = some (role i))
    (ty : ∀ i, t.code (v i) = want i) (d : D) :
    (fun x : {x // c x = d} => report role t want (f d) x.val) =
      fun x => mask M c v x.val := by
  funext x i
  have e : c x.val = c (v i) ↔ f d = some (role i) :=
    (same_child hf pos _ _).trans (by rw [x.property])
  by_cases n : c x.val = c (v i)
  · simp [report,mask,n,e.mp n]
  · simp [report,mask,n,mt e.mpr n,← ty,t.correct _ _ n]

variable (role t)

theorem compression_iff (C : Matrix Z Z Bit) (s : List A) :
    actual ds make role M C s ↔
      ∃ want, compressed role t want = C ∧ feasible ds (choices make role t want) s := by
  classical
  constructor
  · rintro ⟨f,v,g,hf,pos,rfl,m,rfl⟩
    let w := fun i => t.code (v i)
    have ty : ∀ i, t.code (v i) = w i := fun _ => rfl
    refine ⟨w,(common_eq hf pos ty).symm,f,g,hf,?_,rfl⟩
    intro d
    have ok : hasTypes role t w d (f d) :=
      fun i eq => ⟨v i,(hf _).unique (pos i) eq,rfl⟩
    rw [choices,ite_eq_left ok,report_eq hf pos ty]
    exact m d
  · rintro ⟨w,rfl,f,g,hf,m,rfl⟩
    have ok (d) : hasTypes role t w d (f d) := by
      by_contra n
      simpa [choices,n] using m d
    have pick (i) : ∃ x, f (c x) = some (role i) ∧ t.code x = w i := by
      obtain ⟨d,e,_⟩ := hf (role i)
      obtain ⟨x,hx,a⟩ := ok d i e
      exact ⟨x,hx.symm ▸ e,a⟩
    choose v pos ty using pick
    refine ⟨f,v,g,hf,pos,common_eq hf pos ty,?_,rfl⟩
    intro d
    have z := m d
    rwa [choices,ite_eq_left (ok d),report_eq hf pos ty] at z

end Rankwidth.Probe
end
