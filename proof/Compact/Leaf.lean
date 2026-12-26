module

public import Compact.Defs

@[expose] public section

/-!
# The leaf

Contacts are vectors `c k` with `∑ c k = 0`, each with an inner vertex `s k`. The directions `n × c k` are perpendicular to the view, and their sum is 0, so a translation doesn't
change the weighted sum of the heights. `gap` is this sum for the inner vertices minus the sum of the outer supports. If it is positive, the inner shadow doesn't fit
(`not_fits_of_gap_pos`), not even with contact.

`good_of_contacts` is a more general form for passages; the local charts use it. `good_identity`: the identity isn't a passage.
-/

namespace Compact

open scoped Matrix

variable {J : Type*} [Nonempty J] {V : J → Fin 3 → ℝ}

/-- **The general leaf.** The directions and the weights may depend on the pose. The bounds `M k` of the outer supports need not be sharp. For a fit, the inner side is at most
the outer side; here it is larger, unless `u = 0`. -/
theorem good_of_contacts {ι : Type*} [Fintype ι] {n : Fin 3 → ℝ} {q₀ : ℝ} {u : Fin 3 → ℝ}
    (d : ι → Fin 3 → ℝ) (lam M : ι → ℝ) (s : ι → J)
    (hn : ∀ k, d k ⬝ᵥ n = 0) (hlam : ∀ k, 0 ≤ lam k) (hbal : ∑ k, lam k • d k = 0) (hM : ∀ k j, d k ⬝ᵥ V j ≤ M k)
    (hw : qsq q₀ u * ∑ k, lam k * M k + u ⬝ᵥ u ≤ ∑ k, lam k * (d k ⬝ᵥ turn q₀ u (V (s k)))) : Good V n q₀ u := by
  rintro ⟨τ, h⟩
  have hq := qsq_nonneg q₀ u
  have hle : ∀ k, d k ⬝ᵥ turn q₀ u (V (s k)) + d k ⬝ᵥ τ ≤ qsq q₀ u * M k := by
    intro k
    by_cases hk : d k = 0
    · have := hM k (Classical.arbitrary J)
      rw [hk, zero_dotProduct] at this ⊢
      rw [zero_dotProduct, add_zero]
      exact mul_nonneg hq this
    · obtain ⟨j, hj⟩ := h (d k) (hn k) hk (s k)
      exact hj.trans (mul_le_mul_of_nonneg_left (hM k j) hq)
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hle k) (hlam k)
  have h0 : ∑ k, lam k * (d k ⬝ᵥ τ) = 0 := by
    have : ∑ k, lam k * (d k ⬝ᵥ τ) = (∑ k, lam k • d k) ⬝ᵥ τ := by simp [sum_dotProduct, smul_dotProduct]
    rw [this, hbal, zero_dotProduct]
  have h1 : ∑ k, lam k * (qsq q₀ u * M k) = qsq q₀ u * ∑ k, lam k * M k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  simp only [mul_add, Finset.sum_add_distrib, h0, add_zero, h1] at hsum
  refine dotProduct_self_eq_zero.mp (le_antisymm (by linarith) ?_)
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

variable [Fintype J] (V)

/-- The support function of the vertices. -/
noncomputable def H (d : Fin 3 → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j => d ⬝ᵥ V j

theorem le_H (d : Fin 3 → ℝ) (j : J) : d ⬝ᵥ V j ≤ H V d := Finset.le_sup' (fun j => d ⬝ᵥ V j) (Finset.mem_univ j)

variable {V}

theorem H_le {d : Fin 3 → ℝ} {M : ℝ} (h : ∀ j, d ⬝ᵥ V j ≤ M) : H V d ≤ M := Finset.sup'_le _ _ fun j _ => h j

variable (V)

/-- The gap of the contacts `(c k, s k)`: the inner side minus the outer side. -/
noncomputable def gap {ι : Type*} [Fintype ι] (c : ι → Fin 3 → ℝ) (s : ι → J) (n : Fin 3 → ℝ) (q₀ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  ∑ k, (n ⨯₃ c k) ⬝ᵥ turn q₀ u (V (s k)) - qsq q₀ u * ∑ k, H V (n ⨯₃ c k)

variable {V}

/-- **The leaf.** Any number of contacts, with `∑ c k = 0`. -/
theorem not_fits_of_gap_pos {ι : Type*} [Fintype ι] {n : Fin 3 → ℝ} {q₀ : ℝ} {u : Fin 3 → ℝ} (c : ι → Fin 3 → ℝ) (s : ι → J)
    (hc : ∑ k, c k = 0) (h : 0 < gap V c s n q₀ u) : ¬ Fits V n q₀ u := by
  rintro ⟨τ, hτ⟩
  have hq := qsq_nonneg q₀ u
  have hle : ∀ k, (n ⨯₃ c k) ⬝ᵥ turn q₀ u (V (s k)) + (n ⨯₃ c k) ⬝ᵥ τ ≤ qsq q₀ u * H V (n ⨯₃ c k) := by
    intro k
    by_cases hk : n ⨯₃ c k = 0
    · have := le_H V (n ⨯₃ c k) (s k)
      rw [hk, zero_dotProduct] at this ⊢
      rw [zero_dotProduct, add_zero]
      exact mul_nonneg hq this
    · obtain ⟨j, hj⟩ := hτ (n ⨯₃ c k) (by rw [dotProduct_comm]; exact dot_self_cross n (c k)) hk (s k)
      exact hj.trans (mul_le_mul_of_nonneg_left (le_H V _ j) hq)
  have h0 : ∑ k, (n ⨯₃ c k) ⬝ᵥ τ = 0 := by rw [← sum_dotProduct, ← map_sum, hc, map_zero, zero_dotProduct]
  have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hle k
  rw [Finset.sum_add_distrib, h0, add_zero, ← Finset.mul_sum] at this
  unfold gap at h
  linarith

/-- The identity isn't a passage: a vertex that is extreme in the direction `d` doesn't move, for `d` and for `-d`. -/
theorem not_passage_identity (n : Fin 3 → ℝ) (q₀ : ℝ) : ¬ Passage V n q₀ 0 := by
  rintro ⟨τ, h⟩
  have key : ∀ d : Fin 3 → ℝ, d ⬝ᵥ n = 0 → d ≠ 0 → d ⬝ᵥ τ < 0 := by
    intro d hn hd
    obtain ⟨i, hi⟩ := Finite.exists_max fun j => d ⬝ᵥ V j
    obtain ⟨j, hj⟩ := h d hn hd i
    have := mul_le_mul_of_nonneg_left (hi j) (sq_nonneg q₀)
    simp only [turn, qsq, zero_dotProduct, dotProduct_zero, map_zero, LinearMap.zero_apply, mul_zero, sub_zero, add_zero, smul_zero, dotProduct_smul, smul_eq_mul] at hj this
    linarith
  obtain ⟨d, hn, hd⟩ : ∃ d : Fin 3 → ℝ, d ⬝ᵥ n = 0 ∧ d ≠ 0 := by
    by_cases h0 : n 0 = 0
    · exact ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three, h0], fun h => by simpa using congrFun h 0⟩
    · exact ⟨![-n 1, n 0, 0], by simp [dotProduct, Fin.sum_univ_three]; ring, fun h => h0 (by simpa using congrFun h 1)⟩
  have h1 := key d hn hd
  have h2 := key (-d) (by rw [neg_dotProduct, hn, neg_zero]) (neg_ne_zero.mpr hd)
  rw [neg_dotProduct] at h2
  linarith

omit [Nonempty J] [Fintype J] in
theorem good_identity (n : Fin 3 → ℝ) (q₀ : ℝ) : Good V n q₀ 0 := fun _ => rfl

theorem Good.not_passage {n : Fin 3 → ℝ} {q₀ : ℝ} {u : Fin 3 → ℝ} (h : Good V n q₀ u) : ¬ Passage V n q₀ u := by
  intro hp
  rw [h hp.fits] at hp
  exact not_passage_identity n q₀ hp

/-- The support function is sublinear. -/
theorem H_sum_le {κ : Type*} (S : Finset κ) (w : κ → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (d : κ → Fin 3 → ℝ) :
    H V (∑ i ∈ S, w i • d i) ≤ ∑ i ∈ S, w i * H V (d i) := by
  refine H_le fun j => ?_
  rw [sum_dotProduct]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [smul_dotProduct, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (le_H _ _ _) (hw i hi)

/-- The gap is concave and homogeneous in the view: it is at least the combination of its values. -/
theorem gap_view {ι κ : Type*} [Fintype ι] (S : Finset κ) (w : κ → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (N : κ → Fin 3 → ℝ)
    (c : ι → Fin 3 → ℝ) (s : ι → J) (q₀ : ℝ) (u : Fin 3 → ℝ) :
    ∑ i ∈ S, w i * gap V c s (N i) q₀ u ≤ gap V c s (∑ i ∈ S, w i • N i) q₀ u := by
  have hq := qsq_nonneg q₀ u
  have e : ∀ k, (∑ i ∈ S, w i • N i) ⨯₃ c k = ∑ i ∈ S, w i • (N i ⨯₃ c k) := by
    intro k; simp [map_sum, map_smul, LinearMap.sum_apply]
  have h1 : ∀ k, H V ((∑ i ∈ S, w i • N i) ⨯₃ c k) ≤ ∑ i ∈ S, w i * H V (N i ⨯₃ c k) := by
    intro k; rw [e]; exact H_sum_le S w hw _
  have h2 : ∑ i ∈ S, w i * gap V c s (N i) q₀ u = ∑ k, (∑ i ∈ S, w i • N i) ⨯₃ c k ⬝ᵥ turn q₀ u (V (s k)) -
      qsq q₀ u * ∑ k, ∑ i ∈ S, w i * H V (N i ⨯₃ c k) := by
    simp only [e, gap, sum_dotProduct, smul_dotProduct, smul_eq_mul, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [Finset.sum_comm, Finset.sum_comm (s := S)]
    congr 1
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  rw [h2]
  unfold gap
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => h1 k) hq) _

/-- The gap is concave and homogeneous in the vertices. -/
theorem gap_vertices {ι κ : Type*} [Fintype ι] (S : Finset κ) (w : κ → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (X : κ → J → Fin 3 → ℝ)
    (c : ι → Fin 3 → ℝ) (s : ι → J) (n : Fin 3 → ℝ) (q₀ : ℝ) (u : Fin 3 → ℝ) :
    ∑ i ∈ S, w i * gap (X i) c s n q₀ u ≤ gap (fun j => ∑ i ∈ S, w i • X i j) c s n q₀ u := by
  have h1 : ∀ d, H (fun j => ∑ i ∈ S, w i • X i j) d ≤ ∑ i ∈ S, w i * H (X i) d := fun d => H_le fun j => by
    rw [dotProduct_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (le_H _ _ _) (hw i hi)
  have h2 : ∀ d j, d ⬝ᵥ turn q₀ u (∑ i ∈ S, w i • X i j) = ∑ i ∈ S, w i * (d ⬝ᵥ turn q₀ u (X i j)) := fun d j => by
    simp only [turn, dotProduct_add, dotProduct_smul, dotProduct_sum, map_sum, map_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ i ∈ S, w i * gap (X i) c s n q₀ u = ∑ k, ∑ i ∈ S, w i * ((n ⨯₃ c k) ⬝ᵥ turn q₀ u (X i (s k))) - qsq q₀ u * ∑ k, ∑ i ∈ S, w i * H (X i) (n ⨯₃ c k) := by
    simp only [gap, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [Finset.sum_comm, Finset.sum_comm (s := S)]
    congr 1
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  rw [h3]
  unfold gap
  simp only [h2]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => h1 _) (qsq_nonneg q₀ u)) _

/-- The gap in scaled coordinates. -/
theorem gap_scale {ι : Type*} [Fintype ι] (c : ι → Fin 3 → ℝ) (s : ι → J) (n : Fin 3 → ℝ) (q₀ : ℝ) (u : Fin 3 → ℝ) {k : ℝ} (hk : 0 ≤ k) :
    gap V c s (k • n) (k * q₀) (k • u) ≤ k ^ 3 * gap V c s n q₀ u := by
  have e1 : ∀ x, turn (k * q₀) (k • u) x = (k ^ 2) • turn q₀ u x := fun x => by
    funext j
    simp only [turn, smul_dotProduct, dotProduct_smul, map_smul, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e2 : qsq (k * q₀) (k • u) = k ^ 2 * qsq q₀ u := by
    unfold qsq; simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  have h : ∀ i, k * H V (n ⨯₃ c i) ≤ H V ((k • n) ⨯₃ c i) := fun i => by
    obtain ⟨j, hj⟩ := Finite.exists_max fun j => (n ⨯₃ c i) ⬝ᵥ V j
    refine (mul_le_mul_of_nonneg_left (H_le hj) hk).trans ((le_of_eq ?_).trans (le_H V _ j))
    simp only [map_smul, LinearMap.smul_apply, smul_dotProduct, smul_eq_mul]
  have h' := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i) (mul_nonneg (sq_nonneg k) (qsq_nonneg q₀ u))
  rw [← Finset.mul_sum] at h'
  unfold gap
  simp only [e1, e2, dotProduct_smul, map_smul, LinearMap.smul_apply, smul_dotProduct, smul_eq_mul, ← Finset.mul_sum] at h' ⊢
  linarith

end Compact

end
