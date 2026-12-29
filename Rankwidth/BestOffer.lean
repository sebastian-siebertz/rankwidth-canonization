module

public import Rankwidth.Offers

/-! A selected table decodes every realization. Competing probe sets
can change the layout and the common table in the second comparison.
The maximality test is independent of the realizing assignment. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Probe.Offer
open Finset Matrix Minor Roles Layout
variable {V D : Type} [Fintype V] [DecidableEq V] [DecidableEq D]
  {c : V → D} {M : Matrix V V Bit} {b : ℕ} {o : Offer b}

theorem possible (sym : ∀ i j, M i j = M j i) (h : BoundedUnions M c b) :
    ∃ o : Offer b, Possible M c o := by
  obtain ⟨p,opt,w⟩ := first_exists h
  obtain ⟨P,win⟩ := winners_exist sym opt
  obtain ⟨u,ok,_⟩ := offer_of_minor sym opt.1 w win.1
  exact ⟨u,ok⟩

theorem Best.read (sym : ∀ i j, M i j = M j i) (h : BoundedUnions M c b)
    (best : Best M c o) {v : Fin (6*o.d) → V} {f : D → Option (Fin o.r)}
    (ex : Exact f) (pos : ∀ i, f (c (v i)) = some (o.layout.role i))
    (eq : common M c v = o.table) {x y : V} (ne : c x ≠ c y) :
    o.layout.decode o.table (mask M c v x) (mask M c v y) = M x y := by
  obtain ⟨P,s,a,p,rfl,rep,ok⟩ := possible_minor ex pos eq
  have size : p.size = o.d := rep.size.trans (Fintype.card_fin _)
  have first : p.First c := by
    obtain ⟨t,opt,bd⟩ := first_exists h
    obtain ⟨Q,win⟩ := winners_exist sym opt
    obtain ⟨u,m,e,_⟩ := offer_of_minor sym opt.1 bd win.1
    refine ⟨rep.sep,fun w sep => (opt.2 w sep).trans ?_⟩
    rw [size,← e]
    exact (best.2 u m).1
  have won : Wins sym p c P := by
    refine ⟨ok,?_⟩
    intro Q can
    obtain ⟨u,m,e,l⟩ := offer_of_minor sym first.1 (separated_bound h first.1) can
    rw [← l,← rep.prize_eq sym,eq]
    exact (best.2 u m).2 (e.trans size)
  rw [← eq]
  exact rep.read first won ne

variable {A T : Type} [LinearOrder A] [Nonempty A] (ds : Enumeration D)
  (build : ∀ r z : ℕ, Make c (Fin r) (Fin z) A) (t : Chart M c T)

def scanned (o : Offer b) (s : List A) :=
  reached ds (build o.r (6*o.d)) o.layout.role t o.table s

def Available (M : Matrix V V Bit) (build : ∀ r z : ℕ, Make c (Fin r) (Fin z) A) :=
  ∀ r z (f : D → Option (Fin r)) (v : Fin z → V) (d : D),
    (build r z d (f d) (fun x => mask M c v x.val)).Nonempty

omit [Fintype V] [DecidableEq V] in
theorem scanned_iff (live : Available M build) (u : Offer b) :
    (∃ s, scanned ds build t u s) ↔ Possible M c u := by
  constructor
  · rintro ⟨s,m⟩
    obtain ⟨f,v,_,ex,pos,eq,_⟩ := reached_sound _ _ _ _ _ _ m
    exact ⟨f,v,ex,pos,eq⟩
  · rintro ⟨f,v,ex,pos,eq⟩
    choose g m using live u.r (6*u.d) f v
    obtain ⟨s,w,_⟩ := reached_le ds (build u.r (6*u.d)) u.layout.role t u.table
      (sorted ds.seq g) ⟨f,v,g,ex,pos,eq,m,rfl⟩
    exact ⟨s,w⟩

def selected (o : Offer b) (s : List A) :=
  least (scanned ds build t o) s ∧ ∀ u : Offer b, ∀ l, scanned ds build t u l →
    u.d ≤ o.d ∧ (u.d = o.d → u.value ≤ o.value)

omit [Fintype V] [DecidableEq V] in
theorem selected_iff (live : Available M build) (u : Offer b) (s : List A) :
    selected ds build t u s ↔ Best M c u ∧
      least (actual ds (build u.r (6*u.d)) u.layout.role M u.table) s := by
  have min : least (scanned ds build t u) s ↔
      least (actual ds (build u.r (6*u.d)) u.layout.role M u.table) s := scan_minimum ..
  constructor
  · rintro ⟨a,z⟩
    refine ⟨⟨(scanned_iff ds build t live u).mp ⟨s,a.1⟩,?_⟩,min.mp a⟩
    intro w m
    obtain ⟨l,h⟩ := (scanned_iff ds build t live w).mpr m
    exact z w l h
  · rintro ⟨a,z⟩
    exact ⟨min.mpr z,fun w l h => a.2 w ((scanned_iff ds build t live w).mp ⟨l,h⟩)⟩

end Rankwidth.Probe.Offer
end
