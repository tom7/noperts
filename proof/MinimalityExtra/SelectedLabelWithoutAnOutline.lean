module

public import MinimalityExtra.ApexEdgeRowsWithASelectedLabel
public import MinimalityExtra.ViewAlongAnEdgeToTheOtherApex
public import MinimalityExtra.SelectedLabel
public import MinimalityExtra.CentersOfABipyramid

/-!
# A bipyramid with a selected label and without the outline `3 5 0 6`

The solid and the nine numbers are those of `ApexEdgeRowsWithASelectedLabel`. Without a view with the outline `3 5 0 6`:

- `of_missing`: for `b J + c ≤ 1` the inequality `J m < k` holds.
- `low_b`: for `b ≤ 1` the numbers `m - a f` and `a i - 1` are negative.
- `shape_of_low`: for `b J + c ≤ 1` and a low face `015` the numbers satisfy `EdgeToTheOtherApex.Shape`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.ApexEdgeRows

open Minimality.TricappedViews (on off off' side)
open CentersOfABipyramid (Cen)
open StoppedWall (Ring)

variable {x y : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 G E K N v F' I : ℝ}

/-- **A view with the outline `3 5 0 6`.** It is `-X p + e - Z g`, where `p`, `e`, `g` are the vectors from `3` to `5`, `4`, `6`. -/
theorem cen_of (W : Ring x U V a b m i d f J c k) (C : Coords x U V a b m i d f J c k H s0 s1 G E K N v F' I) {X Z : ℝ}
    (X0 : 0 < X) (bX : b * X < 1) (Z0 : 0 < Z) (Zr : Z < m / b) (h0 : s1 * G < X + Z * G) (h4 : X < 1 - Z * F')
    (z0 : s0 < H * X + Z) (z4 : I * X + Z < 1) : ∃ w, Cen x 3 0 5 6 w := by
  obtain ⟨-, b0, -, -, -, -, -, -⟩ := W.pos
  obtain ⟨q, q0, val⟩ := C.val
  obtain ⟨w, hw⟩ : ∃ w, w = (-X) • (x 5 - x 3) + (1 : ℝ) • (x 4 - x 3) + (-Z) • (x 6 - x 3) := ⟨_, rfl⟩
  have pos : ∀ n, ∀ z : ℝ, (![-X + 1 * (s1 * G) + -Z * G, -X + 1 * E + -Z * K, -(m / b) * 1 - -Z, - -Z, -X + 1 + -Z * F',
      H * -X + s0 * 1 + -Z, N * -X + v * 1 + -Z, - -X - 1 / b, - -X, I * -X + 1 + -Z] : Fin 10 → ℝ) n = z →
      ⟪F U V n, w⟫ = q n * z := fun n z h => by rw [hw, val, ← h]
  have neg : ∀ n, ∀ z : ℝ, (![-X + 1 * (s1 * G) + -Z * G, -X + 1 * E + -Z * K, -(m / b) * 1 - -Z, - -Z, -X + 1 + -Z * F',
      H * -X + s0 * 1 + -Z, N * -X + v * 1 + -Z, - -X - 1 / b, - -X, I * -X + 1 + -Z] : Fin 10 → ℝ) n = z → z < 0 →
      ⟪F U V n, w⟫ < 0 := fun n z h hz => by rw [pos n z h]; exact mul_neg_of_pos_of_neg (q0 n) hz
  have po : ∀ n, ∀ z : ℝ, (![-X + 1 * (s1 * G) + -Z * G, -X + 1 * E + -Z * K, -(m / b) * 1 - -Z, - -Z, -X + 1 + -Z * F',
      H * -X + s0 * 1 + -Z, N * -X + v * 1 + -Z, - -X - 1 / b, - -X, I * -X + 1 + -Z] : Fin 10 → ℝ) n = z → 0 < z →
      0 < ⟪F U V n, w⟫ := fun n z h hz => by rw [pos n z h]; exact mul_pos (q0 n) hz
  have X1 : X < 1 / b := (lt_div_iff₀ b0).2 (by linarith)
  have s1' : ⟪U 0, w⟫ < 0 := neg 0 _ rfl (by simp only [Matrix.cons_val]; linarith)
  have s7 : ⟪U 2, w⟫ < 0 := neg 2 _ rfl (by simp only [Matrix.cons_val]; linarith)
  have s5 : 0 < ⟪U 3, w⟫ := po 3 _ rfl (by simp only [Matrix.cons_val]; linarith)
  have s3 : 0 < ⟪U 4, w⟫ := po 4 _ rfl (by simp only [Matrix.cons_val]; linarith)
  have s2 : ⟪V 0, w⟫ < 0 := neg 5 _ rfl (by simp only [Matrix.cons_val]; linarith)
  have s8 : ⟪V 2, w⟫ < 0 := neg 7 _ rfl (by simp only [Matrix.cons_val]; linarith)
  have s6 : 0 < ⟪V 3, w⟫ := po 8 _ rfl (by simp only [Matrix.cons_val]; linarith)
  have s4 : 0 < ⟪V 4, w⟫ := po 9 _ rfl (by simp only [Matrix.cons_val]; linarith)
  have w0 : w ≠ 0 := fun h => by rw [h, inner_zero_right] at s5; exact lt_irrefl _ s5
  exact ⟨w, w0, side W.a3 W.a2 s5 s7 3 5, side W.a4 W.a0 s3 s1' 0 5, side W.b3 W.b2 s6 s8 3 6, side W.b4 W.b0 s4 s2 0 6⟩

/-- **The missing outline.** If there is no view with the outline `3 5 0 6`, then `H X + m / b ≤ s0` for all `X` with `b X ≤ 1` and
`X ≤ 1 - F' m / b`. -/
private theorem missing (W : Ring x U V a b m i d f J c k) (C : Coords x U V a b m i d f J c k H s0 s1 G E K N v F' I)
    (s10 : 0 < s1) (mb : b * s1 < m) (s00 : s0 < 1) (IH : I < H) (rs : m / b ≤ s0) (F0 : F' ≤ 0) (H0 : 0 < H)
    (no : ¬ ∃ w, Cen x 3 0 5 6 w) {X : ℝ} (bX : b * X ≤ 1) (XF : X ≤ 1 - m / b * F') : H * X + m / b ≤ s0 := by
  obtain ⟨-, b0, m0, -⟩ := W.pos
  have G0 := C.G0
  refine not_lt.1 fun h => no ?_
  obtain ⟨r, hr⟩ : ∃ r, r = m / b := ⟨_, rfl⟩
  rw [← hr] at h XF rs
  have r0 : 0 < r := hr ▸ div_pos m0 b0
  have sr : s1 < r := hr ▸ (lt_div_iff₀ b0).2 (by linarith)
  obtain ⟨X', hX⟩ : ∃ z, z = (s0 - r) / H := ⟨_, rfl⟩
  have HX : H * X' = s0 - r := by rw [hX, mul_div_cancel₀ _ H0.ne']
  have X'0 : 0 ≤ X' := hX ▸ div_nonneg (sub_nonneg.2 rs) H0.le
  have X'X : X' < X := lt_of_mul_lt_mul_left (a := H) (by linarith) H0.le
  obtain ⟨δ, δ0, δ1, δ2⟩ : ∃ δ, 0 < δ ∧ δ ≤ (X - X') / 2 ∧ H * δ ≤ (1 - s0) / 2 := by
    refine ⟨min ((X - X') / 2) ((1 - s0) / 2 / H), lt_min (by linarith) (div_pos (by linarith) H0), min_le_left _ _, ?_⟩
    have := mul_le_mul_of_nonneg_left (min_le_right ((X - X') / 2) ((1 - s0) / 2 / H)) H0.le
    rwa [mul_div_cancel₀ _ H0.ne'] at this
  obtain ⟨τ, τ0, τ1, τ2, τ3⟩ : ∃ τ, 0 < τ ∧ τ < H * δ ∧ τ * (1 - F') < δ ∧ τ < r - s1 := by
    have F1 : 0 < 1 - F' := by linarith
    have p1 : 0 < H * δ := mul_pos H0 δ0
    have p2 : 0 < δ / (1 - F') := div_pos δ0 F1
    have p3 : 0 < r - s1 := sub_pos.2 sr
    refine ⟨min (min (H * δ) (δ / (1 - F'))) (r - s1) / 2, half_pos (lt_min (lt_min p1 p2) p3),
      lt_of_lt_of_le (half_lt_self (lt_min (lt_min p1 p2) p3)) ((min_le_left _ _).trans (min_le_left _ _)), ?_,
      lt_of_lt_of_le (half_lt_self (lt_min (lt_min p1 p2) p3)) (min_le_right _ _)⟩
    exact (lt_div_iff₀ F1).1 (lt_of_lt_of_le (half_lt_self (lt_min (lt_min p1 p2) p3)) ((min_le_left _ _).trans (min_le_right _ _)))
  have x0 : 0 < X' + δ := by linarith
  have xX : X' + δ < X := by linarith
  have τF : τ * F' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos τ0.le F0
  have e : H * (X' + δ) = s0 - r + H * δ := by rw [mul_add, HX]
  refine cen_of W C (X := X' + δ) (Z := r - τ) x0 ?_ (by linarith) (by rw [← hr]; linarith) ?_ ?_ (by linarith) ?_
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left xX b0) bX
  · have h1 := mul_lt_mul_of_pos_right (show s1 < r - τ by linarith) G0
    linarith
  · have h1 : (r - τ) * F' = r * F' - τ * F' := by ring
    have h2 : τ * (1 - F') = τ - τ * F' := by ring
    linarith
  · have h1 := mul_lt_mul_of_pos_right IH x0
    linarith

/-- **For `b J + c ≤ 1` without the outline `3 5 0 6`:** `J m < k`, and if the face `015` is low then `(a - m + b s1) G < 1`. -/
theorem of_missing (W : Ring x U V a b m i d f J c k) (C : Coords x U V a b m i d f J c k H s0 s1 G E K N v F' I)
    (L : SelectedLabel.Label a b m i d f J c k H s0 s1) (bc : b * J + c ≤ 1) (no : ¬ ∃ w, Cen x 3 0 5 6 w) :
    J * m < k ∧ (b - m ≤ I → (1 - c) * (m / b) < k ∧ b * J + c < 1) := by
  obtain ⟨-, b0, m0, k0, i0, -, -, -⟩ := W.pos
  have c0 := W.c0
  have J0 : 0 < J := i0.trans W.iJ
  have F0 : F' ≤ 0 := nonpos_of_mul_nonpos_right (a := k) (by linarith [C.hF, L.Jc]) k0
  have rs : m / b ≤ s0 := (div_le_iff₀ b0).2 (by linarith [L.Ec])
  have r0 : 0 < m / b := div_pos m0 b0
  have rb : m / b * b = m := div_mul_cancel₀ _ b0.ne'
  have b1 : b ≤ 1 := sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := J) (b := 1 - b) (by linarith [L.Jc]) J0)
  have IH : I < H := by
    have h : J * (I - H) = c * (s0 - 1) := by linear_combination C.hI - L.e1
    have : J * (I - H) < 0 := h ▸ mul_neg_of_pos_of_neg c0 (sub_neg.2 L.s0')
    exact sub_neg.1 (neg_of_mul_neg_right this J0.le)
  have bJ : J * m = b * J * (m / b) := by
    have e : b * J * (m / b) = J * (m / b * b) := by ring
    rw [e, rb]
  have far : b - m ≤ I → (1 - c) * (m / b) < k ∧ b * J + c < 1 ∧ J * m < k := by
    intro h
    have mb : m < b := by
      have := mul_lt_mul_of_pos_left L.s0' b0
      linarith [L.Ec]
    have H0 : 0 < H := lt_of_lt_of_le (sub_pos.2 mb) (h.trans IH.le)
    have two := fun {X : ℝ} => missing W C L.s10 L.mb L.s0' IH rs F0 H0 no (X := X)
    have rF : m / b * F' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos r0.le F0
    have short : b * (1 - m / b * F') < 1 := by
      refine not_le.1 fun hb => ?_
      have h1 : 1 / b ≤ 1 - m / b * F' := (div_le_iff₀ b0).2 (by linarith)
      have h2 := two (X := 1 / b) (by rw [mul_one_div_cancel b0.ne']) h1
      have h3 : (H * (1 / b) + m / b) * b = H + m := by field_simp
      have h4 := mul_le_mul_of_nonneg_right h2 b0.le
      have h5 := mul_lt_mul_of_pos_right L.s0' b0
      linarith
    have h2 := two (X := 1 - m / b * F') short.le le_rfl
    have h3 : I * (1 - m / b * F') + m / b < 1 := by
      have := mul_lt_mul_of_pos_right IH (show 0 < 1 - m / b * F' by linarith)
      linarith [L.s0']
    have key : k * (1 - m / b - I * (1 - m / b * F')) = (1 - I) * (k - (1 - c) * (m / b)) := by
      linear_combination (I * (m / b)) * C.hF - (m / b) * C.hI
    have I1 : I < 1 := lt_of_mul_lt_mul_left (a := J) (by linarith [C.hI, L.Jc, k0]) J0.le
    have h4 : 0 < k - (1 - c) * (m / b) :=
      by
        have h6 : 0 < 1 - m / b - I * (1 - m / b * F') := by linarith only [h3]
        have h7 := mul_pos k0 h6
        rw [key] at h7
        exact pos_of_mul_pos_right h7 (sub_pos.2 I1).le
    have h5 : b * J * (m / b) ≤ (1 - c) * (m / b) := mul_le_mul_of_nonneg_right (by linarith) r0.le
    have km : J * m < k := by linarith
    refine ⟨by linarith, bc.lt_of_ne fun e => ?_, km⟩
    have h6 : k = 1 - c - J * I := by linear_combination C.hI
    have h7 := mul_le_mul_of_nonneg_left h J0.le
    have h8 : J * (b - m) = 1 - c - J * m := by linear_combination e
    linarith
  refine ⟨?_, fun h => ⟨(far h).1, (far h).2.1⟩⟩
  rcases lt_or_ge I (b - m) with h | h
  · have h1 := mul_lt_mul_of_pos_left h J0
    have h2 : J * (b - m) = b * J - J * m := by ring
    linarith [C.hI]
  · exact (far h).2.2

/-- **For `b ≤ 1` without the outline `3 5 0 6`:** the face `126` is such that `v < 0`, and so `m - a f < 0`. -/
theorem low_b (W : Ring x U V a b m i d f J c k) (C : Coords x U V a b m i d f J c k H s0 s1 G E K N v F' I)
    (L : SelectedLabel.Label a b m i d f J c k H s0 s1) (b1 : b ≤ 1) (no : ¬ ∃ w, Cen x 3 0 5 6 w) : m - a * f < 0 ∧ a * i < 1 := by
  obtain ⟨a0, b0, m0, k0, i0, di, -, -⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J0 : 0 < J := i0.trans W.iJ
  have F0 : F' ≤ 0 := nonpos_of_mul_nonpos_right (a := k) (by linarith [C.hF, L.Jc]) k0
  have rs : m / b ≤ s0 := (div_le_iff₀ b0).2 (by linarith [L.Ec])
  have r0 : 0 < m / b := div_pos m0 b0
  have mr : m ≤ m / b := (le_div_iff₀ b0).2 (mul_le_of_le_one_right m0.le b1)
  have IH : I < H := by
    have h : J * (I - H) = c * (s0 - 1) := by linear_combination C.hI - L.e1
    have : J * (I - H) < 0 := h ▸ mul_neg_of_pos_of_neg c0 (sub_neg.2 L.s0')
    exact sub_neg.1 (neg_of_mul_neg_right this J0.le)
  have Hr : H < 1 - m / b := by
    refine not_le.1 fun h => ?_
    have H0 : 0 < H := by linarith [L.s0']
    have := missing W C L.s10 L.mb L.s0' IH rs F0 H0 no (X := 1) (by linarith)
      (by linarith [mul_nonpos_of_nonneg_of_nonpos r0.le F0])
    linarith [L.s0']
  have vn : v < 0 := by
    refine not_le.1 fun h => ?_
    have vs : v < s1 := by
      refine lt_of_mul_lt_mul_left (a := i * b - d) ?_ (sub_pos.2 di).le
      have e : (i * b - d) * v = 1 - f - i * (a - m) := by linear_combination C.B6 - i * C.C6
      rw [e]; exact L.v1
    have h1 : i * (N - H) = d * (v - s0) := by linear_combination C.B6 - L.e2
    have h2 : i * (N - H) < 0 := h1 ▸ mul_neg_of_pos_of_neg d0 (by linarith [L.s01])
    have h3 := neg_of_mul_neg_right h2 i0.le
    have h4 := mul_nonneg b0.le h
    have := C.C6
    have := L.a1
    linarith
  have ai : a * i < 1 := by
    have h1 := mul_le_mul_of_nonneg_left L.fim (sub_pos.2 L.a1).le
    have h2 : (a - 1) * i < 1 - i := lt_of_mul_lt_mul_right (a := m) (by linarith [L.u]) m0.le
    linarith
  refine ⟨?_, ai⟩
  have e : (i * b - d) * v = 1 - f - i * (a - m) := by linear_combination C.B6 - i * C.C6
  have h1 : 1 - f - i * (a - m) < 0 := e ▸ mul_neg_of_pos_of_neg (sub_pos.2 di) vn
  have am : 0 < a - m := by
    have := mul_le_mul_of_nonneg_left (L.s01.trans L.s0').le b0.le
    linarith [L.wide]
  have h2 := mul_pos am (sub_pos.2 ai)
  have h3 := mul_lt_mul_of_pos_left (show 1 - i * (a - m) < f by linarith) a0
  linarith

/-- **`b J + c ≤ 1` and a low face `015`, without the outline `3 5 0 6`,** give the inequalities of `EdgeToTheOtherApex.isLocallyRupert_of_shape`. -/
theorem shape_of_low (W : Ring x U V a b m i d f J c k) (L : SelectedLabel.Label a b m i d f J c k H s0 s1) (bc : b * J + c ≤ 1)
    (low : (1 - i) * b ^ 2 * ((1 - J) * f - (1 - i) * k) < d * (a - 1) * (c * f + d * k)) (no : ¬ ∃ w, Cen x 3 0 5 6 w) :
    EdgeToTheOtherApex.Shape a b m i d f J c k H s0 s1 := by
  obtain ⟨G, E, K, N, v, F', I, C⟩ := coords W L.toNumbers
  obtain ⟨E0, KG, -, -⟩ := tip W C L.u
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have J0 : 0 < J := i0.trans W.iJ
  have j0 : 0 < 1 - i := sub_pos.2 (W.iJ.trans W.J1)
  have G0 := C.G0
  have b1 : b ≤ 1 := sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := J) (b := 1 - b) (by linarith [L.Jc]) J0)
  obtain ⟨km, far⟩ := of_missing W C L bc no
  have f0 : 0 < f := pos_of_mul_pos_right (lt_trans (mul_pos d0 m0) (sub_pos.1 L0)) b0.le
  have mb : m < b := by
    have := mul_lt_mul_of_pos_left L.s0' b0
    linarith [L.Ec]
  have am : a - 1 < m := by
    refine lt_of_mul_lt_mul_left (a := f) ?_ f0.le
    have := mul_le_mul_of_nonneg_left (show 1 - i ≤ f by linarith [L.bal]) m0.le
    linarith [L.u]
  -- `j s1 < i m / b`, from the low face
  have low' : (1 - i) * b * s1 < i * m := by
    have M0 : 0 < c * f + d * k := add_pos (mul_pos c0 f0) (mul_pos d0 k0)
    have eg : G * (c * f + d * k) = c * (1 - i) + d * (1 - J) := by linear_combination d * C.A0 + c * C.B0
    have h1 : (1 - i) * b ^ 2 * (s1 * G) < d * (a - 1) := by
      refine lt_of_mul_lt_mul_right ?_ M0.le
      have e : (1 - i) * b ^ 2 * (s1 * G) * (c * f + d * k) = (1 - i) * b ^ 2 * ((1 - J) * f - (1 - i) * k) := by
        rw [← L.es, ← eg]; ring
      linarith
    have h2 : a - 1 < m * G := by
      have h3 := mul_lt_mul_of_pos_left KG m0
      have h4 := mul_pos b0 E0
      linarith [C.C1]
    have h3 : (1 - i) * b ^ 2 * s1 < d * m := by
      refine lt_of_mul_lt_mul_right ?_ G0.le
      have := mul_lt_mul_of_pos_left h2 d0
      linarith
    have h4 := mul_lt_mul_of_pos_right di m0
    refine lt_of_mul_lt_mul_left (a := b) ?_ b0.le
    linarith
  -- `(1 + s1) G < 1`
  have RG : (1 + s1) * G < 1 := by
    have r0 : m / b * b = m := div_mul_cancel₀ _ b0.ne'
    have js : (1 - i) * s1 < i * (m / b) := by
      refine lt_of_mul_lt_mul_right ?_ b0.le
      have e : i * (m / b) * b = i * (m / b * b) := by ring
      rw [e, r0]; linarith
    have Hr : m / b < 1 - H := by
      have rs : m / b ≤ s0 := (div_le_iff₀ b0).2 (by linarith [L.Ec])
      have F0 : F' ≤ 0 := nonpos_of_mul_nonpos_right (a := k) (by linarith [C.hF, L.Jc]) k0
      have IH : I < H := by
        have h : J * (I - H) = c * (s0 - 1) := by linear_combination C.hI - L.e1
        have : J * (I - H) < 0 := h ▸ mul_neg_of_pos_of_neg c0 (sub_neg.2 L.s0')
        exact sub_neg.1 (neg_of_mul_neg_right this J0.le)
      have r0' : 0 < m / b := div_pos m0 b0
      refine not_le.1 fun h => ?_
      have H0 : 0 < H := by linarith [L.s0']
      have := missing W C L.s10 L.mb L.s0' IH rs F0 H0 no (X := 1) (by linarith)
        (by linarith [mul_nonpos_of_nonneg_of_nonpos r0'.le F0])
      linarith [L.s0']
    have h1 : (1 - i) * (1 + s1) < f - d * s1 := by
      have h2 := mul_lt_mul_of_pos_left Hr i0
      have h3 := mul_pos d0 (sub_pos.2 L.s01)
      linarith [L.e2]
    have h4 := mul_lt_mul_of_pos_right h1 G0
    have e : (f - d * s1) * G = 1 - i := by linear_combination C.B0
    refine lt_of_mul_lt_mul_left (a := 1 - i) ?_ j0.le
    linarith
  refine
    { a0 := a0, b0 := b0, m0 := m0, i0 := i0, d0 := d0, c0 := c0, k0 := k0, iJ := W.iJ, J1 := J1, e1 := L.e1, e2 := L.e2, es := L.es,
      s10 := L.s10, s01 := L.s01, s11 := L.s01.trans L.s0', R1 := ?_, mb := L.mb, v1 := L.v1, di := di, M1 := bc,
      F0 := by linarith [L.Jc], G0 := L.K, b1 := b1, mb' := mb, am := am, u0Q := ?_, K0 := km, side := ?_ }
  · have h := mul_lt_mul_of_pos_left C.G1 (show 0 < c * s1 + k from add_pos (mul_pos c0 L.s10) k0)
    linarith [C.A0]
  · have h1 : (a - m + b * s1) * G < 1 := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ G0.le) RG
      have := mul_le_mul_of_nonneg_right b1 L.s10.le
      linarith
    have h2 := mul_lt_mul_of_pos_left h1 (show 0 < c * s1 + k from add_pos (mul_pos c0 L.s10) k0)
    have e : (1 - J) * (a - m + b * s1) = (c * s1 + k) * ((a - m + b * s1) * G) := by
      linear_combination -(a - m + b * s1) * C.A0
    linarith
  · rcases le_or_gt (1 - c - k) (J * (b - m)) with h | h
    · exact .inl h
    have h1 : b - m ≤ I := by
      refine le_of_lt (lt_of_mul_lt_mul_left (a := J) ?_ J0.le)
      linarith [C.hI]
    obtain ⟨h2, h3⟩ := far h1
    refine .inr ⟨h, h3, ?_⟩
    have h4 := mul_lt_mul_of_pos_right h2 b0
    have e : (1 - c) * (m / b) * b = m * (1 - c) := by field_simp
    linarith

end MinimalityExtra.ApexEdgeRows
