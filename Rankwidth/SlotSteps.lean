module

public import Rankwidth.SlotTable

/-! At an update choose a prescribed set or the union of two stored sets. Insert the greatest member of a target family inside this source. At a fixed point every derivable set lies inside a stored set. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace Slots
variable {P : Finset V → Prop} {T U : Table V j} {i : Key V j}

def Greatest (f : Finset V → ℕ) (i : Key V j) (A S : Finset V) :=
  Member f i S ∧ S ⊆ A ∧ ∀ Y, Member f i Y → Y ⊆ A → Y ⊆ S

theorem greatest (h : Connectivity f) (m : Member f i X) (sub : X ⊆ A) :
    ∃ S, Greatest f i A S := by
  classical
  let L := univ.filter fun Y => Member f i Y ∧ Y ⊆ A
  obtain ⟨S,hit,maxi⟩ := exists_max_image L card ⟨X,mem_filter.mpr ⟨mem_univ _,m,sub⟩⟩
  obtain ⟨good,inc⟩ := (mem_filter.mp hit).2
  refine ⟨S,good,inc,?_⟩
  intro Y y n
  have le := maxi _ (mem_filter.mpr ⟨mem_univ _,good.union h y,union_subset inc n⟩)
  exact subset_union_right.trans (eq_of_subset_of_card_le subset_union_left le).ge

def Source (P : Finset V → Prop) (T : Table V j) (A : Finset V) :=
  P A ∨ ∃ L R, Stored T L ∧ Stored T R ∧ A = L ∪ R

inductive Step (f : Finset V → ℕ) (P : Finset V → Prop) (T : Table V j) : Table V j → Prop
  | put {i : Key V j} {S A : Finset V} (fromSet : Source P T A)
      (top : Greatest f i A S) (fresh : New T i S) : Step f P T (add T i S)

def Stable (f : Finset V → ℕ) (P : Finset V → Prop) (T : Table V j) := ∀ U, ¬ Step f P T U

theorem Step.preserve (h : Connectivity f) (ok : Sound f P T)
    (step : Step f P T U) : Sound f P U ∧ used T < used U := by
  cases step with
  | put src top fresh =>
    refine ⟨ok.add_ok h top.1 ?_,increases fresh⟩
    rcases src with base|⟨L,R,⟨a,ma⟩,⟨b,mb⟩,eq⟩
    · exact ⟨_,.leaf base top.2.1 top.1.2⟩
    exact close_join (ok a _ ma).2 (ok b _ mb).2 top.1.2 (top.2.1.trans eq.le)

theorem Stable.covers (h : Connectivity f) (done : Stable f P T) (src : Source P T A)
    (sub : X ⊆ A) (low : f X ≤ j) : ∃ S, Stored T S ∧ X ⊆ S := by
  obtain ⟨i,m⟩ := member_exists h low
  obtain ⟨S,top⟩ := greatest h m sub
  have old : ¬ New T i S := fun n => done _ (.put src top n)
  unfold New at old
  push Not at old
  obtain ⟨Y,eq,le⟩ := old
  exact ⟨Y,⟨i,eq⟩,(top.2.2 _ m sub).trans le⟩

theorem Stable.complete (h : Connectivity f) (done : Stable f P T) (ok : Sound f P T)
    (low : f X ≤ j) : closure f j P X ↔ ∃ U, Stored T U ∧ X ⊆ U := by
  constructor
  · rintro ⟨_,t⟩
    clear low
    induction t with
    | leaf base sub l => exact done.covers h (.inl base) sub l
    | node _ _ inc lo l r =>
      obtain ⟨L,u,x⟩ := l
      obtain ⟨R,v,y⟩ := r
      exact done.covers h (.inr ⟨L,R,u,v,rfl⟩) (inc.trans (union_subset_union x y)) lo
  · rintro ⟨S,⟨i,m⟩,sub⟩
    have d := (ok i S m).2
    exact close_join d d low (sub.trans subset_union_left)

inductive Steps (f : Finset V → ℕ) (P : Finset V → Prop) :
    Table V j → Table V j → ℕ → Prop
  | stop {T : Table V j} : Stable f P T → Steps f P T T 0
  | next {T U R : Table V j} {n : ℕ} : Step f P T U → Steps f P U R n → Steps f P T R (n+1)

theorem terminate (h : Connectivity f) (ok : Sound f P T) :
    ∃ U n, Steps f P T U n ∧ n + used T ≤ cap V j := by
  suffices aux : ∀ s, ∀ T : Table V j, Sound f P T → cap V j ≤ s + used T →
      ∃ U n, Steps f P T U n ∧ n ≤ s by
    obtain ⟨U,n,p,l⟩ := aux (cap V j - used T) T ok (by omega)
    have := used_le T
    exact ⟨U,n,p,by omega⟩
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro T ok bound
    by_cases stop : Stable f P T
    · exact ⟨_,_,.stop stop,Nat.zero_le _⟩
    unfold Stable at stop
    push Not at stop
    obtain ⟨U,next⟩ := stop
    obtain ⟨good,lt⟩ := next.preserve h ok
    have := used_le U
    obtain ⟨Z,n,p,l⟩ := ih (s-1) (by omega) U good (by omega)
    exact ⟨Z,n+1,.next next p,by omega⟩

theorem Steps.result (h : Connectivity f) (ok : Sound f P T) {n : ℕ} (p : Steps f P T U n) :
    Stable f P U ∧ Sound f P U ∧ n + used T ≤ used U := by
  induction p with
  | stop done => exact ⟨done,ok,by omega⟩
  | next s _ ih =>
    obtain ⟨a,b⟩ := s.preserve h ok
    obtain ⟨d,o,l⟩ := ih a
    exact ⟨d,o,by omega⟩

end Slots

end Rankwidth
end
