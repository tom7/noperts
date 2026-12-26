module

public import CompactSeptopert.Defs

@[expose] public section

/-!
# The leaf

`good_of_contacts`: directions `d k` perpendicular to the view, inner vertices `s k` and weights `lam k ≥ 0` with
`∑ lam k • d k = 0` exclude a passage if, in the weighted sum, the inner vertices reach the outer supports.

`good_of_gap`: the case `d k = n × c k` with `∑ c k = 0`; the condition is `0 ≤ gap`.
`good_of_gap_pos`: if `0 < gap`, nothing else is needed. `good_identity`: the identity isn't a passage.
-/

namespace CompactSeptopert

open scoped Matrix

/-- The support function of the vertices. -/
noncomputable def H (d : Fin 3 → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : Fin 7 => d ⬝ᵥ vR j

theorem le_H (d : Fin 3 → ℝ) (j : Fin 7) : d ⬝ᵥ vR j ≤ H d :=
  Finset.le_sup' (fun j : Fin 7 => d ⬝ᵥ vR j) (Finset.mem_univ j)

theorem H_le {d : Fin 3 → ℝ} {M : ℝ} (h : ∀ j, d ⬝ᵥ vR j ≤ M) : H d ≤ M := Finset.sup'_le _ _ fun j _ => h j

theorem qsq_nonneg (q₀ : ℝ) (u : Fin 3 → ℝ) : 0 ≤ qsq q₀ u := by
  unfold qsq
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg q₀, mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2)]

/-- **The general leaf.** The directions and the weights may depend on the pose. The bounds `M k` of the outer supports need not
be sharp. -/
theorem good_of_contacts {ι : Type*} [Fintype ι] {n : Fin 3 → ℝ} {q₀ : ℝ} {u : Fin 3 → ℝ}
    (d : ι → Fin 3 → ℝ) (lam M : ι → ℝ) (s : ι → Fin 7)
    (hn : ∀ k, d k ⬝ᵥ n = 0) (hlam : ∀ k, 0 ≤ lam k) (hbal : ∑ k, lam k • d k = 0) (hpos : ∃ k, 0 < lam k ∧ d k ≠ 0)
    (hM : ∀ k j, d k ⬝ᵥ vR j ≤ M k)
    (hw : qsq q₀ u * ∑ k, lam k * M k ≤ ∑ k, lam k * (d k ⬝ᵥ turn q₀ u (vR (s k)))) : Good n q₀ u := by
  intro hP
  have hq := qsq_nonneg q₀ u
  obtain ⟨τ, h⟩ := hP
  have hlt : ∀ k, d k ≠ 0 → d k ⬝ᵥ turn q₀ u (vR (s k)) + d k ⬝ᵥ τ < qsq q₀ u * M k := by
    intro k hk
    obtain ⟨j, hj⟩ := h (d k) (hn k) hk (s k)
    exact hj.trans_le (mul_le_mul_of_nonneg_left (hM k j) hq)
  have hle : ∀ k, d k ⬝ᵥ turn q₀ u (vR (s k)) + d k ⬝ᵥ τ ≤ qsq q₀ u * M k := by
    intro k
    by_cases hk : d k = 0
    · have := hM k 0
      rw [hk, zero_dotProduct] at this ⊢
      rw [zero_dotProduct, add_zero]
      exact mul_nonneg hq this
    · exact (hlt k hk).le
  have hsum : ∑ k, lam k * (d k ⬝ᵥ turn q₀ u (vR (s k)) + d k ⬝ᵥ τ) < ∑ k, lam k * (qsq q₀ u * M k) := by
    obtain ⟨k, hk, hk0⟩ := hpos
    exact Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hle k) (hlam k))
      ⟨k, Finset.mem_univ k, mul_lt_mul_of_pos_left (hlt k hk0) hk⟩
  have h0 : ∑ k, lam k * (d k ⬝ᵥ τ) = 0 := by
    have : ∑ k, lam k * (d k ⬝ᵥ τ) = (∑ k, lam k • d k) ⬝ᵥ τ := by simp [sum_dotProduct, smul_dotProduct]
    rw [this, hbal, zero_dotProduct]
  have h1 : ∑ k, lam k * (qsq q₀ u * M k) = qsq q₀ u * ∑ k, lam k * M k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  simp only [mul_add, Finset.sum_add_distrib, h0, add_zero, h1] at hsum
  exact absurd hw (not_le.mpr hsum)

/-- The gap of the contacts `(c k, s k)`: the inner side minus the outer side. -/
noncomputable def gap {ι : Type*} [Fintype ι] (c : ι → Fin 3 → ℝ) (s : ι → Fin 7) (n : Fin 3 → ℝ) (q₀ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  ∑ k, (n ⨯₃ c k) ⬝ᵥ turn q₀ u (vR (s k)) - qsq q₀ u * ∑ k, H (n ⨯₃ c k)

/-- **The leaf.** Any number of contacts, with `∑ c k = 0`. -/
theorem good_of_gap {ι : Type*} [Fintype ι] {n : Fin 3 → ℝ} {q₀ : ℝ} {u : Fin 3 → ℝ} (c : ι → Fin 3 → ℝ) (s : ι → Fin 7)
    (hc : ∑ k, c k = 0) (hpos : ∃ k, n ⨯₃ c k ≠ 0) (h : 0 ≤ gap c s n q₀ u) : Good n q₀ u := by
  refine good_of_contacts (fun k => n ⨯₃ c k) (fun _ => 1) (fun k => H (n ⨯₃ c k)) s ?_ (fun _ => zero_le_one) ?_ ?_
    (fun k j => le_H _ j) ?_
  · intro k; rw [dotProduct_comm]; exact dot_self_cross n (c k)
  · simp only [one_smul]; rw [← map_sum, hc, map_zero]
  · obtain ⟨k, hk⟩ := hpos; exact ⟨k, one_pos, hk⟩
  · simp only [one_mul]; unfold gap at h; linarith

/-- If the gap is positive, then some direction isn't 0. -/
theorem good_of_gap_pos {ι : Type*} [Fintype ι] {n : Fin 3 → ℝ} {q₀ : ℝ} {u : Fin 3 → ℝ} (c : ι → Fin 3 → ℝ) (s : ι → Fin 7)
    (hc : ∑ k, c k = 0) (h : 0 < gap c s n q₀ u) : Good n q₀ u := by
  refine good_of_gap c s hc ?_ h.le
  by_contra h0
  push Not at h0
  have H0 : H 0 = 0 := le_antisymm (H_le fun j => by simp) (by simpa using le_H 0 0)
  unfold gap at h
  simp only [h0, zero_dotProduct, H0, Finset.sum_const_zero, mul_zero, sub_zero, lt_irrefl] at h

/-- The identity isn't a passage: a vertex that is extreme in the direction `d` doesn't move, for `d` and for `-d`. -/
theorem good_identity (n : Fin 3 → ℝ) (q₀ : ℝ) : Good n q₀ 0 := by
  rintro ⟨τ, h⟩
  have key : ∀ d : Fin 3 → ℝ, d ⬝ᵥ n = 0 → d ≠ 0 → d ⬝ᵥ τ < 0 := by
    intro d hn hd
    obtain ⟨i, hi⟩ := Finite.exists_max fun j : Fin 7 => d ⬝ᵥ vR j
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

/-- The support function is sublinear. -/
theorem H_sum_le {κ : Type*} (S : Finset κ) (w : κ → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (d : κ → Fin 3 → ℝ) :
    H (∑ i ∈ S, w i • d i) ≤ ∑ i ∈ S, w i * H (d i) := by
  refine H_le fun j => ?_
  rw [sum_dotProduct]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [smul_dotProduct, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (le_H _ _) (hw i hi)

/-- The gap is concave and homogeneous in the view: it is at least the combination of its values. -/
theorem gap_view {ι κ : Type*} [Fintype ι] (S : Finset κ) (w : κ → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (N : κ → Fin 3 → ℝ)
    (c : ι → Fin 3 → ℝ) (s : ι → Fin 7) (q₀ : ℝ) (u : Fin 3 → ℝ) :
    ∑ i ∈ S, w i * gap c s (N i) q₀ u ≤ gap c s (∑ i ∈ S, w i • N i) q₀ u := by
  have hq := qsq_nonneg q₀ u
  have e : ∀ k, (∑ i ∈ S, w i • N i) ⨯₃ c k = ∑ i ∈ S, w i • (N i ⨯₃ c k) := by
    intro k; simp [map_sum, map_smul, LinearMap.sum_apply]
  have h1 : ∀ k, H ((∑ i ∈ S, w i • N i) ⨯₃ c k) ≤ ∑ i ∈ S, w i * H (N i ⨯₃ c k) := by
    intro k; rw [e]; exact H_sum_le S w hw _
  have h2 : ∑ i ∈ S, w i * gap c s (N i) q₀ u = ∑ k, (∑ i ∈ S, w i • N i) ⨯₃ c k ⬝ᵥ turn q₀ u (vR (s k)) -
      qsq q₀ u * ∑ k, ∑ i ∈ S, w i * H (N i ⨯₃ c k) := by
    simp only [e, gap, sum_dotProduct, smul_dotProduct, smul_eq_mul, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [Finset.sum_comm, Finset.sum_comm (s := S)]
    congr 1
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  rw [h2]
  unfold gap
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => h1 k) hq) _

/-! ### Cyclic permutations of the coordinates -/

/-- `x` with its coordinates shifted by `f`. -/
def rot (f : Fin 3) (x : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => x (i + f)

theorem dot_rot (f : Fin 3) (x y : Fin 3 → ℝ) : rot f x ⬝ᵥ rot f y = x ⬝ᵥ y := by
  fin_cases f <;> simp [rot, dotProduct, Fin.sum_univ_three] <;> ring

theorem turn_rot (f : Fin 3) (q₀ : ℝ) (u x : Fin 3 → ℝ) : turn q₀ (rot f u) (rot f x) = rot f (turn q₀ u x) := by
  unfold turn
  rw [dot_rot, dot_rot]
  funext i
  fin_cases f <;> fin_cases i <;> simp [rot, crossProduct]

theorem exists_vR_rot (f : Fin 3) (i : Fin 7) : ∃ i', rot f (vR i) = vR i' := by
  have h : ∀ f : Fin 3, ∀ i : Fin 7, ∃ i', ∀ k, V i (k + f) = V i' k := by decide
  obtain ⟨i', hi⟩ := h f i
  exact ⟨i', funext fun k => by simp [vR, rot, hi k]⟩

theorem rot_rot_neg (f : Fin 3) (x : Fin 3 → ℝ) : rot f (rot (-f) x) = x := by
  funext i; simp [rot]

/-- The Septopert has a threefold axis: it is enough to treat a pose with its coordinates shifted. -/
theorem good_of_rot (f : Fin 3) {n : Fin 3 → ℝ} {q₀ : ℝ} {u : Fin 3 → ℝ} (h : Good (rot f n) q₀ (rot f u)) : Good n q₀ u := by
  rintro ⟨τ, hτ⟩
  refine h ⟨rot f τ, fun d hd hd0 i => ?_⟩
  obtain ⟨i', hi'⟩ := exists_vR_rot (-f) i
  have e1 : rot f (rot (-f) d) = d := rot_rot_neg f d
  have e2 : rot f (vR i') = vR i := by rw [← hi']; exact rot_rot_neg f _
  obtain ⟨j, hj⟩ := hτ (rot (-f) d) (by rw [← dot_rot f, e1, hd]) (fun h0 => hd0 (by
    rw [← e1, h0]; rfl)) i'
  obtain ⟨j', hj'⟩ := exists_vR_rot f j
  refine ⟨j', ?_⟩
  rw [← e1, ← e2, ← hj', turn_rot, dot_rot, dot_rot, dot_rot, qsq, dot_rot]
  exact hj

theorem rot_ev (f : Fin 3) (a b s : ℝ) : rot f (s • ev f a b) = s • ev 0 a b := by
  funext i
  fin_cases f <;> fin_cases i <;> simp [rot, ev]

end CompactSeptopert

end
