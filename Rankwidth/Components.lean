module

public import Rankwidth.Paths

/-! A packing argument for residual components. We use integer
weights and a list of cuts, allowing repetitions. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Metric
open Finset Weight
variable {V D : Type} [DecidableEq D] {X C Z : Finset D}
  {w : D → ℕ} {E B : ℕ}

theorem cover_mass {I : Type} (T : Finset I) (A : I → Finset D)
    (cover : ∀ x ∈ C, ∃ t ∈ T, x ∈ A t)
    (each : ∀ t ∈ T, E * total (X ∩ A t) w ≤ B) :
    E * total (X ∩ C) w ≤ T.card * B := by
  have one (x : D) (hx : x ∈ X ∩ C) :
      w x ≤ ∑ t ∈ T, if x ∈ A t then w x else 0 := by
    obtain ⟨t,m,inA⟩ := cover x (mem_inter.mp hx).2
    exact le_trans (by rw [ite_eq_left inA])
      (single_le_sum (f := fun t => if x ∈ A t then w x else 0) (fun _ _ => Nat.zero_le _) m)
  have bd := Nat.mul_le_mul_left E (sum_le_sum one)
  rw [sum_comm] at bd
  apply bd.trans
  rw [mul_sum,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro t ht
  rw [← sum_filter]
  apply le_trans _ (each t ht)
  apply Nat.mul_le_mul_left
  apply sum_le_sum_of_subset
  intro x hx
  obtain ⟨h,m⟩ := mem_filter.mp hx
  exact mem_inter.mpr ⟨(mem_inter.mp h).1,m⟩

variable [Fintype D] {L : List (Finset D)}

theorem net (C F : Finset D) (L : List (Finset D)) :
    ∃ Z ⊆ C, (∀ z ∈ Z, ∀ c ∈ F, 8*L.length < dist L c z) ∧
      (∀ z ∈ Z, ∀ t ∈ Z, z ≠ t → 8*L.length < dist L z t) ∧
      ∀ x ∈ C, ∃ z ∈ F ∪ Z, x ∈ ball L z (L.length/32) := by
  classical
  let Good (Z : Finset D) := (∀ z ∈ Z, ∀ c ∈ F, 8*L.length < dist L c z) ∧
      (∀ z ∈ Z, ∀ t ∈ Z, z ≠ t → 8*L.length < dist L z t)
  obtain ⟨Z,h,maxi⟩ := exists_max_image (C.powerset.filter Good) card
    ⟨∅,by simp [Good]⟩
  obtain ⟨sub,out,sep⟩ := mem_filter.mp h
  have inc := mem_powerset.mp sub
  refine ⟨Z,inc,out,sep,?_⟩
  intro x hx
  by_contra! no
  have far (t) (ht : t ∈ F ∪ Z) : 8*L.length < dist L t x := by
    have := no t ht
    simp [ball] at this
    unfold dist
    omega
  have nx : x ∉ Z := by
    intro m
    have := far x (mem_union_right _ m)
    rw [dist_self] at this
    omega
  have more : Good (insert x Z) := by
    constructor
    · intro z hz c hc
      rcases mem_insert.mp hz with rfl | m
      · exact far c (mem_union_left _ hc)
      · exact out z m c hc
    · intro z hz t ht ne
      rcases mem_insert.mp hz with rfl | m <;> rcases mem_insert.mp ht with rfl | n
      · exact False.elim (ne rfl)
      · rw [dist_symm]; exact far t (mem_union_right _ n)
      · exact far z (mem_union_right _ m)
      · exact sep z m t n ne
  have := maxi (insert x Z)
    (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx inc),more⟩)
  rw [card_insert_of_notMem nx] at this
  omega

theorem expectation (v : D → D)
    (bd : ∀ S ∈ L, (Z.filter fun z => ¬ (z ∈ S ↔ v z ∈ S)).card ≤ B) :
    ∑ z ∈ Z, distance L z (v z) ≤ L.length * B := by
  induction L with
  | nil => simp [distance_counts]
  | cons S L ih =>
    have prev := ih (fun U u => bd U (List.mem_cons_of_mem _ u))
    have step (z : D) : distance (S::L) z (v z) =
        distance L z (v z) + if ¬ (z ∈ S ↔ v z ∈ S) then 1 else 0 := by
      by_cases m : z ∈ S <;> by_cases n : v z ∈ S <;> simp [distance_counts,m,n]
    simp only [step,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
      List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add prev (bd S (by simp))

variable [Fintype V] [DecidableEq V] {M : Matrix V V Bit} {a : V → D} {k d : ℕ}

theorem component_bound (p : Prediction M a L d) (sym : ∀ i j, M i j = M j i)
    (pos : 0 < d) (ne : 0 < L.length) (low : ∀ S ∈ L, cutRank M (expand a S) ≤ k)
    (small : ∀ z, E * total (X ∩ ball L z (L.length/32)) w ≤ B)
    (conn : ∀ x ∈ C, ∀ y ∈ C, Relation.ReflTransGen (Link a (M+p.correction)) x y) :
    E * total (X ∩ C) w ≤ (4*d + 256*(k+d*(d+1))) * B := by
  classical
  let A := fun z => ball L z (L.length/32)
  by_cases single : ∃ z, C ⊆ A z
  · obtain ⟨z,h⟩ := single
    apply le_trans (Nat.mul_le_mul_left E (sum_le_sum_of_subset
      (inter_subset_inter (Subset.refl X) h))) ((small z).trans _)
    exact Nat.le_mul_of_pos_left B (by omega)
  obtain ⟨Z,sub,out,apart,cover⟩ := net C p.centers L
  have exits (z : D) : ∃ v, z ∈ Z → L.length ≤ dist L z v ∧ Cross a (M+p.correction) L z v := by
    by_cases hz : z ∈ Z
    · have h : ¬ C ⊆ A z := fun e => single ⟨z,e⟩
      obtain ⟨y,hy,miss⟩ := not_subset.mp h
      simp [A,ball] at miss
      have far : L.length ≤ dist L z y := by unfold dist; omega
      obtain ⟨v,hv⟩ := (follow p sym (out z hz) (conn _ (sub hz) y hy)).resolve_left
        (fun s => far.not_gt s.1)
      exact ⟨v,fun _ => hv⟩
    · exact ⟨z,fun m => False.elim (hz m)⟩
  choose v hv using exits
  have bd := expectation (Z := Z) (B := k+d*(d+1)) (L := L) v (fun S m =>
    (separated_bound p sym S Z v out apart (fun z hz => (hv z hz).2)).trans
      (Nat.add_le_add_right (low S m) _))
  have card : Z.card ≤ 256*(k+d*(d+1)) := by
    apply Nat.le_of_mul_le_mul_left _ ne
    have lb := sum_le_sum (s := Z) (fun z hz => (hv z hz).1)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,dist,← mul_sum] at lb
    rw [mul_comm Z.card] at lb
    rw [mul_left_comm]
    exact lb.trans (Nat.mul_le_mul_left _ bd)
  apply (cover_mass (p.centers ∪ Z) A cover (fun z _ => small z)).trans
  exact Nat.mul_le_mul_right _ ((card_union_le _ _).trans (Nat.add_le_add p.few card))

theorem component_small (p : Prediction M a L d) (sym : ∀ i j, M i j = M j i)
    (ne : 0 < L.length) (low : ∀ S ∈ L, cutRank M (expand a S) ≤ k)
    {r : ℕ} (size : d*(d+1) = r) (large : 1032 ≤ r) (kr : k ≤ r)
    (small : ∀ z, r^5 * total (X ∩ ball L z (L.length/32)) w ≤ 2*total X w)
    (conn : ∀ x ∈ C, ∀ y ∈ C, Relation.ReflTransGen (Link a (M+p.correction)) x y) :
    r^3 * total (X ∩ C) w ≤ total X w := by
  have pos : 0 < d := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at size; omega
  have dr : d ≤ r := size ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos d)
  have bd := component_bound p sym pos ne low small conn
  rw [size] at bd
  have cap : (4*d + 256*(k+r))*2 ≤ r^2 :=
    le_trans (b := 1032*r) (by omega) (by rw [sq]; exact Nat.mul_le_mul_right _ large)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < r^2 from pow_pos (by omega) _)
  rw [← mul_assoc,← pow_add]
  rw [← mul_assoc] at bd
  exact bd.trans (Nat.mul_le_mul_right _ cap)

end Rankwidth.Metric
end
