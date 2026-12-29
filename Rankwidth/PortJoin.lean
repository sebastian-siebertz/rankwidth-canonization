module

public import Rankwidth.ManyJoin
public import Rankwidth.Stored

/-! The semantic part of the many-child join. Given one displaying
entry per child, replace the port names by the parent's word and
the masked record. The assembled entry displays the parent. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V D C S R I U : Type} [DecidableEq D] {G : Graph V C}
  {X : Finset V} {c : V → D} {s : V → S} {k : ℕ}

def Entry.rename (a : Entry I C U) (l : U → R) : Entry I C R :=
  ⟨a.graph,l ∘ a.name⟩

theorem Displays.rename {a : Entry I C U} {p : V → U} {q : V → R}
    (d : Displays G X p a) (l : U → R) (ok : ∀ x ∈ X, l (p x) = q x) :
    Displays G X q (a.rename l) := by
  obtain ⟨e,inj,onto,h,g,n⟩ := d
  refine ⟨e,inj,onto,h,g,?_⟩
  intro i
  exact (congrArg l (n i)).trans (ok _ ((onto _).mpr ⟨i,rfl⟩))

def bits (G : Graph V C) (c : V → D) (P : Finset ↥X) (x : V) (z : ↥P) :=
  if c x = c z.val.val then none else some (G.edge x z.val.val)

theorem port_records {i : D} {p : V → U}
    (ports : PortNames G (child X c i) p) (parent : PortNames G X s)
    (P : Finset ↥X) (x y : V) (mx : x ∈ child X c i) (my : y ∈ child X c i)
    (eq : p x = p y) :
    (s x,bits G c P x) = (s y,bits G c P y) := by
  obtain ⟨lx,hx⟩ := mem_filter.mp mx
  obtain ⟨ly,hy⟩ := mem_filter.mp my
  have outside := (ports x mx y my).mp eq
  apply Prod.ext
  · exact (parent x lx y ly).mpr (fun z hz => outside z (fun m => hz (mem_filter.mp m).1))
  · change bits G c P x = bits G c P y
    funext z
    unfold bits
    rw [hx,hy]
    by_cases same : i = c z.val.val
    · simp [same]
    · have out : z.val.val ∉ child X c i := fun m => same (mem_filter.mp m).2.symm
      rw [outside _ out]

variable [DecidableEq V] {J : D → Type} {W : D → Type}

theorem port_join_listed {Z : Type} [Fintype Z] [DecidableEq Z] (h : BoundedUnions (rectangle G.edge X X) (fun x : ↥X => c x) k)
    (parent : PortNames G X s) (nonempty : ∀ i, (child X c i).Nonempty)
    (p : ∀ i, V → W i) (ports : ∀ i, PortNames G (child X c i) (p i))
    (E : ∀ i, Entry (J i) C (W i)) (copies : ∀ i, Displays G (child X c i) (p i) (E i))
    (m : Minor (rectangle G.edge X X)) (P : Finset ↥X) (t : Probe.Listing P Z)
    (opt : m.First (fun x : ↥X => c x))
    (win : Probe.Wins (fun i j => G.sym i.val j.val) m (fun x : ↥X => c x) P) :
    let M := rectangle G.edge X X
    let d := fun x : ↥X => c x
    let link := Probe.stored (Probe.visible M d t) (Probe.left m d t) (Probe.right m d t)
    P.card ≤ 6*k ∧ (P.image d).card ≤ 2*k ∧
      ∃ (l : ∀ i, W i → S × (Z → Option Bit)),
      ∃ out, Assembled (fun i => (E i).rename (l i)) link out ∧ Displays G X s out := by
  intro M d link
  have sym : ∀ i j, M i j = M j i := fun i j => G.sym i j
  obtain ⟨bd,roles⟩ := Probe.bounds h opt win.1
  let lift := fun i u => rep (child X c i) (p i) u (nonempty i)
  let f : Z → ↥P := fun z => ⟨t.vertex z,(t.covers _).mpr ⟨z,rfl⟩⟩
  let B := fun x => bits G c P x ∘ f
  let l := fun i u => (s (lift i u),B (lift i u))
  refine ⟨bd,roles,l,?_⟩
  apply assemble (c := c) (r := B)
  · intro i
    apply (copies i).rename
    intro x m
    obtain ⟨a,b⟩ := rep_spec (nonempty i) (p i) m
    exact congrArg (fun w : S × (↥P → Option Bit) => (w.1,w.2 ∘ f))
      (port_records (ports i) parent P _ x a m b)
  · intro x mx y my ne
    exact Probe.stored_correct t sym opt win (x := ⟨x,mx⟩) (y := ⟨y,my⟩) ne

theorem port_join (h : BoundedUnions (rectangle G.edge X X) (fun x : ↥X => c x) k)
    (parent : PortNames G X s) (nonempty : ∀ i, (child X c i).Nonempty)
    (p : ∀ i, V → W i) (ports : ∀ i, PortNames G (child X c i) (p i))
    (E : ∀ i, Entry (J i) C (W i)) (copies : ∀ i, Displays G (child X c i) (p i) (E i)) :
    ∃ P : Finset ↥X, P.card ≤ 6*k ∧ (P.image (fun x => c x.val)).card ≤ 2*k ∧
      ∃ (l : ∀ i, W i → S × (↥P → Option Bit)) (link : (↥P → Option Bit) → (↥P → Option Bit) → Bit),
      ∃ out, Assembled (fun i => (E i).rename (l i)) link out ∧ Displays G X s out := by
  let M := rectangle G.edge X X
  let d := fun x : ↥X => c x
  have sym : ∀ i j, M i j = M j i := fun i j => G.sym i j
  obtain ⟨m,opt,_⟩ := Minor.first_exists h
  obtain ⟨P,win⟩ := Probe.winners_exist sym opt
  obtain ⟨bd,roles,l,output⟩ := port_join_listed h parent nonempty p ports E copies m P (Probe.identityList P) opt win
  exact ⟨P,bd,roles,l,_,output⟩

end Rankwidth
end
