module

public import Rankwidth.TerminalMap

/-! For the identity relabelling, agreement of tables is ordinary equality. This lets us substitute computed entries for recursive calls. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem PortBasis.unitWord {U : Finset V} {q : ℕ} {u : Fin q → V}
    (b : PortBasis G U u) (i : Fin q) :
    b.word (u i) = fun j => if i = j then 1 else 0 := by
  apply (b.basis (u i) (b.inside i)).unique (b.spec (b.inside i))
  intro y _
  simp [ite_mul]

theorem Across.identity {U : Finset V} {q : ℕ} {u v : Index G U q}
    (eq : Across (Equiv.refl V) u v) : u = v := by
  apply Subtype.ext
  rw [← u.tuple_eq,← v.tuple_eq]
  funext i
  apply Subtype.ext
  funext y
  have m := u.basisOf.inside i
  have e : v.basisOf.word (u.rep i) = u.basisOf.word (u.rep i) := eq _ m
  have h := v.basisOf.spec m y.val (mem_compl.mp y.property)
  rw [e,u.basisOf.unitWord] at h
  change G.edge (u.rep i) y.val = G.edge (v.rep i) y.val
  simpa [ite_mul] using h.symm

omit [Fintype D] in
theorem Bank.equal {A B : Bank G a} :
    At (Equiv.refl V) (Equiv.refl D) A B X ↔ A X = B X := by
  unfold At
  rw [show X.map (Equiv.refl D).toEmbedding = X by ext; simp]
  constructor
  · intro h
    have eq := funext fun i => h.matches i i (fun _ _ => rfl)
    exact (Table.mk.injEq ..).mpr eq
  intro eq
  rw [eq]
  exact .of_match fun i j u => congrArg (B X).entry u.identity

end Rankwidth
end
