module

public import Mathlib

/-!
The third case when `c * β ≥ 1` (and on the wider region where the
derived facts of `h_nonneg` hold).  No case split, no multipliers: each step is an identity plus
nonnegative terms.

Letters: `B = 1 + H`, `J = 1 + β`, `U = c J`, `k = H + U`, `V = Z + w`, `L = 1 + V`, `t = x + V`,
`A = x + t H`, `D = x + (t + 1) k`, `S = B + c β - c V`, `F = H + c β - c w`, `s = 1 + w`,
`N = Y + k`, `E = (A + Z) (N + c H) - c A (B + w)`, `e = t Y - p`,
`Qc = c [t B (J - Y) + t U (β - V) + B p] - S (Y - m)`.
-/

@[expose] public section

namespace MinimalityExtra.TricappedMiddleRange.CaseThreeLarge

/-- `E` written with nonnegative terms. -/
theorem E_eq (Y H β c Z w A k N F : ℝ) (ek : k = H + c * (1 + β)) (eN : N = Y + k)
    (eF : F = H + c * β - c * w) :
    (A + Z) * (N + c * H) - c * A * (1 + H + w) = A * (Y + F) + Z * (N + c * H) := by
  subst ek eN eF; ring

/-- `Qc` through `m + t U - Y`. -/
theorem Qc_eq (t B U V S p m Y H β c : ℝ) (eB : B = 1 + H) (eU : U = c * (1 + β))
    (eS : S = B + c * β - c * V) :
    c * (t * B * (1 + β - Y) + t * U * (β - V) + B * p) - S * (Y - m)
      = S * (m + t * U - Y) - c * B * (t * Y - p) := by
  subst eS eU eB; ring

/-- Lower bound on `Qc`. -/
theorem Qc_ge {Y p m β c t B U V S L Qc : ℝ} (hY : 0 ≤ Y) (hp : 0 ≤ p) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hB : 0 ≤ B) (hS : B ≤ S) (eU : U = c * (1 + β)) (eL : L = 1 + V)
    (hta : c * t * V * (1 - Y) ≤ t * (c * β) - Y)
    (eQ : Qc = S * (m + t * U - Y) - c * B * (t * Y - p)) :
    S * m + c * t * (L * S) * (1 - Y) ≤ Qc := by
  have e : Qc - (S * m + c * t * (L * S) * (1 - Y))
      = S * (t * (c * β) - Y - c * t * V * (1 - Y)) + c * t * (S - B) * Y + c * B * p := by
    rw [eQ, eU, eL]; ring
  have h1 : 0 ≤ S * (t * (c * β) - Y - c * t * V * (1 - Y)) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ c * t * (S - B) * Y :=
    mul_nonneg (mul_nonneg (mul_nonneg hc ht) (by linarith)) hY
  have h3 : 0 ≤ c * B * p := mul_nonneg (mul_nonneg hc hB) hp
  linarith

/-- The first payment. -/
theorem pay_one {Y c t A L S E F N k : ℝ} (hY : 0 ≤ Y) (hY1 : Y ≤ 1) (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hLS : k ≤ L * S) (htLS : A ≤ t * (L * S)) (htF : A ≤ t * F) (hk : 0 ≤ k) (hN : N = Y + k)
    (hE : A * (Y + F) ≤ E) :
    c * N * A ^ 2 * (1 - Y) ≤ E * (c * t * (L * S) * (1 - Y)) := by
  have hLS0 : 0 ≤ L * S := hk.trans hLS
  have h1 : N * A ≤ t * (L * S) * (Y + F) := by
    have a := mul_le_mul_of_nonneg_right htLS hY
    have b := mul_le_mul hLS htF hA hLS0
    have e : t * (L * S) * (Y + F) = t * (L * S) * Y + (L * S) * (t * F) := by ring
    rw [e, hN]; linarith
  have h2 : 0 ≤ t * (L * S) := hA.trans htLS
  have h3 : A * (N * A) ≤ E * (t * (L * S)) := by
    have a := mul_le_mul_of_nonneg_left h1 hA
    have b := mul_le_mul_of_nonneg_right hE h2
    have e : A * (t * (L * S) * (Y + F)) = A * (Y + F) * (t * (L * S)) := by ring
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hc (sub_nonneg.2 hY1))
  calc c * N * A ^ 2 * (1 - Y) = c * (1 - Y) * (A * (N * A)) := by ring
    _ ≤ c * (1 - Y) * (E * (t * (L * S))) := h4
    _ = E * (c * t * (L * S) * (1 - Y)) := by ring

/-- The second payment. -/
theorem pay_two {x Y H m c t A S E s : ℝ} (hY : 0 ≤ Y) (hH : 0 ≤ H) (hm : 0 ≤ m) (hc : 0 ≤ c)
    (hc1 : c ≤ 1) (ht : 0 ≤ t) (hct : c * t ≤ 1) (hx : Y ≤ x) (eA : A = x + t * H) (hS : 1 ≤ S)
    (hs : 0 ≤ s) (hst : s ≤ t + 1) (hE : A * (Y + H) ≤ E) :
    c ^ 2 * t * H * Y * s * m ≤ E * (S * m) := by
  have h1 : (t + 1) * H * Y ≤ A * (Y + H) := by
    have e : A * (Y + H) - (t + 1) * H * Y = x * Y + H * (x - Y) + t * H ^ 2 := by rw [eA]; ring
    have a : 0 ≤ x * Y := mul_nonneg (hY.trans hx) hY
    have b : 0 ≤ H * (x - Y) := mul_nonneg hH (by linarith)
    have d : 0 ≤ t * H ^ 2 := mul_nonneg ht (sq_nonneg H)
    linarith
  have h2 : c ^ 2 * t ≤ 1 := by
    have : c * (c * t) ≤ 1 * 1 := mul_le_mul hc1 hct (mul_nonneg hc ht) zero_le_one
    linarith
  have h3 : c ^ 2 * t * s ≤ t + 1 := by
    have : c ^ 2 * t * s ≤ 1 * (t + 1) := mul_le_mul h2 hst hs zero_le_one
    linarith
  have h4 : c ^ 2 * t * s * (H * Y) ≤ E := by
    have a := mul_le_mul_of_nonneg_right h3 (mul_nonneg hH hY)
    have e : (t + 1) * (H * Y) = (t + 1) * H * Y := by ring
    linarith
  have hE0 : 0 ≤ E := le_trans (mul_nonneg (mul_nonneg (by positivity) hs) (mul_nonneg hH hY)) h4
  have h5 : m ≤ S * m := le_mul_of_one_le_left hm hS
  calc c ^ 2 * t * H * Y * s * m = (c ^ 2 * t * s * (H * Y)) * m := by ring
    _ ≤ E * m := mul_le_mul_of_nonneg_right h4 hm
    _ ≤ E * (S * m) := mul_le_mul_of_nonneg_left h5 hE0

/-- The third payment (multiplied by `L`). -/
theorem pay_three {x Y H Z c t A L D N k U s : ℝ} (hY : 0 ≤ Y) (hH : 0 ≤ H) (hZ : 0 ≤ Z)
    (hc : 0 ≤ c) (ht : 0 ≤ t) (hct : c * t ≤ 1) (hx : Y ≤ x) (hU : 0 ≤ U) (hs : 0 ≤ s) (hsL : s ≤ L)
    (eA : A = x + t * H) (ek : k = H + U) (eN : N = Y + k) (eD : D = x + (t + 1) * k) :
    c ^ 2 * t * H * Y * s * (Z * D) ≤ c * N * A * Z * (Y + H) * L := by
  have x0 : 0 ≤ x := hY.trans hx
  have k0 : 0 ≤ k := by rw [ek]; linarith
  have N0 : 0 ≤ N := by rw [eN]; linarith
  have A0 : 0 ≤ A := by rw [eA]; positivity
  have D0 : 0 ≤ D := by rw [eD]; positivity
  have h1 : H * Y * D ≤ N * A * (Y + H) := by
    have e' : N * A * (Y + H) - H * Y * D
        = x * Y * (N - H) + N * H * (x - Y) + N * t * H ^ 2 + (t + 1) * H * Y ^ 2 := by
      rw [eA, eD, eN]; ring
    have a : 0 ≤ x * Y * (N - H) := mul_nonneg (mul_nonneg x0 hY) (by rw [eN, ek]; linarith)
    have b : 0 ≤ N * H * (x - Y) := mul_nonneg (mul_nonneg N0 hH) (by linarith)
    have d : 0 ≤ N * t * H ^ 2 := mul_nonneg (mul_nonneg N0 ht) (sq_nonneg H)
    have f : 0 ≤ (t + 1) * H * Y ^ 2 := mul_nonneg (mul_nonneg (by linarith) hH) (sq_nonneg Y)
    linarith
  have h2 : c * t * s ≤ L := by
    have : c * t * s ≤ 1 * L := mul_le_mul hct hsL hs zero_le_one
    linarith
  have h3 := mul_le_mul h1 h2 (mul_nonneg (mul_nonneg hc ht) hs)
    (mul_nonneg (mul_nonneg N0 A0) (by linarith : 0 ≤ Y + H))
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hc hZ)
  calc c ^ 2 * t * H * Y * s * (Z * D) = c * Z * (H * Y * D * (c * t * s)) := by ring
    _ ≤ c * Z * (N * A * (Y + H) * L) := h4
    _ = c * N * A * Z * (Y + H) * L := by ring

/-- The core inequality over the free letters, from the derived facts
`S ≥ B`, `t F ≥ A` and `t c β - Y ≥ c t V (1 - Y)`. -/
theorem h_nonneg {x Y p m H β c Z w B U k V L t A D S F s N E Qc : ℝ}
    (hY : 0 ≤ Y) (hY1 : Y ≤ 1) (hp : 0 ≤ p) (hm : 0 ≤ m) (hH : 0 ≤ H) (hβ : 0 ≤ β) (hc : 0 ≤ c)
    (hc1 : c ≤ 1) (hZ : 0 ≤ Z) (hw : 0 ≤ w)
    (ex : x = Y + p) (eB : B = 1 + H) (eU : U = c * (1 + β)) (ek : k = H + U) (eV : V = Z + w)
    (eL : L = 1 + V) (et : t = x + V) (eA : A = x + t * H) (eD : D = x + (t + 1) * k)
    (eS : S = B + c * β - c * V) (eF : F = H + c * β - c * w) (es : s = 1 + w) (eN : N = Y + k)
    (eE : E = (A + Z) * (N + c * H) - c * A * (B + w))
    (eQ : Qc = c * (t * B * (1 + β - Y) + t * U * (β - V) + B * p) - S * (Y - m))
    (hq : L * m = L * A - Z * D) (hct : c * t ≤ 1)
    (hS : B ≤ S) (htF : A ≤ t * F) (hta : c * t * V * (1 - Y) ≤ t * (c * β) - Y) :
    c ^ 2 * t * H ^ 2 * Y * Z ≤ E * Qc - c * N * A * (A * (1 - Y) - Z * (Y + H))
      - c ^ 2 * t * H * Y * (A * s - Z * H) := by
  have x0 : 0 ≤ x := by rw [ex]; linarith
  have hx : Y ≤ x := by rw [ex]; linarith
  have V0 : 0 ≤ V := by rw [eV]; linarith
  have t0 : 0 ≤ t := by rw [et]; linarith
  have A0 : 0 ≤ A := by rw [eA]; positivity
  have L0 : 0 < L := by rw [eL]; linarith
  have U0 : 0 ≤ U := by rw [eU]; positivity
  have k0 : 0 ≤ k := by rw [ek]; linarith
  have N0 : 0 ≤ N := by rw [eN]; linarith
  have B1 : 1 ≤ B := by rw [eB]; linarith
  have S1 : 1 ≤ S := B1.trans hS
  have hcw : c * w ≤ c * β := by
    have : c * w ≤ c * V := mul_le_mul_of_nonneg_left (by rw [eV]; linarith) hc
    rw [eS] at hS; linarith
  have hFH : H ≤ F := by rw [eF]; linarith
  have eE2 : E = A * (Y + F) + Z * (N + c * H) := by
    rw [eE, eB]; exact E_eq Y H β c Z w A k N F (by rw [ek, eU]) eN eF
  have hZt : 0 ≤ Z * (N + c * H) := mul_nonneg hZ (add_nonneg N0 (mul_nonneg hc hH))
  have hE1 : A * (Y + F) ≤ E := by rw [eE2]; linarith
  have hE2 : A * (Y + H) ≤ E :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) A0) hE1
  have E0 : 0 ≤ E := le_trans (mul_nonneg A0 (by linarith : 0 ≤ Y + H)) hE2
  have hLS : k ≤ L * S := by
    have e : L * S - k = (1 - c) + V * (S - c) := by rw [eL, ek, eU, eS, eB]; ring
    have : 0 ≤ V * (S - c) := mul_nonneg V0 (by linarith)
    linarith
  have htLS : A ≤ t * (L * S) := by
    have h1 : t * B ≤ t * (L * S) := by
      refine mul_le_mul_of_nonneg_left (hS.trans ?_) t0
      exact le_mul_of_one_le_left (by linarith) (by rw [eL]; linarith)
    have h2 : A + V = t * B := by rw [eA, eB, et]; ring
    linarith
  have hQ := Qc_ge (m := m) (Qc := Qc) hY hp hc t0 (by linarith : 0 ≤ B) hS eU eL hta
    (eQ.trans (Qc_eq t B U V S p m Y H β c eB eU eS))
  have P1 := pay_one hY hY1 hc A0 hLS htLS htF k0 eN hE1
  have P2 := pay_two (s := s) (m := m) hY hH hm hc hc1 t0 hct hx eA S1 (by rw [es]; linarith)
    (by rw [es, et, eV]; linarith) hE2
  have P3 := pay_three (L := L) (s := s) hY hH hZ hc t0 hct hx U0 (by rw [es]; linarith)
    (by rw [es, eL, eV]; linarith) eA ek eN eD
  have h1 := mul_le_mul_of_nonneg_left hQ E0
  have h2 : c ^ 2 * t * H * Y * s * m + c * N * A ^ 2 * (1 - Y) ≤ E * Qc := by
    rw [mul_add] at h1; linarith
  have h3 : c ^ 2 * t * H * Y * s * (A - m) ≤ c * N * A * Z * (Y + H) := by
    refine le_of_mul_le_mul_right ?_ L0
    have e : c ^ 2 * t * H * Y * s * (A - m) * L = c ^ 2 * t * H * Y * s * (Z * D) := by
      have : (A - m) * L = Z * D := by linear_combination (-1 : ℝ) * hq
      rw [mul_assoc, this]
    linarith
  linarith [h2, h3]

/-- The derived facts follow from `c β ≥ 1`. -/
theorem facts_of_large {Y β c V w t A x H : ℝ} (hY : 0 ≤ Y) (hc : 0 ≤ c) (ht : 0 ≤ t) (hct : c * t ≤ 1)
    (hw : 0 ≤ w) (hwV : w ≤ V) (hVt : V ≤ t) (hY1 : Y ≤ 1) (hxt : t = x + V)
    (hYx : Y ≤ x) (eA : A = x + t * H) (ha : 1 ≤ c * β) :
    c * V ≤ c * β ∧ A ≤ t * (H + c * β - c * w) ∧ c * t * V * (1 - Y) ≤ t * (c * β) - Y := by
  have V0 : 0 ≤ V := hw.trans hwV
  have cV : c * V ≤ 1 := (mul_le_mul_of_nonneg_left hVt hc).trans hct
  have h1 : t ≤ t * (c * β) := le_mul_of_one_le_right ht ha
  refine ⟨cV.trans ha, ?_, ?_⟩
  · have e : t * (H + c * β - c * w) - A = t * (c * β) - x - c * t * w := by rw [eA]; ring
    have : c * t * w ≤ 1 * w := mul_le_mul_of_nonneg_right hct hw
    linarith
  · have h2 : c * t * V ≤ 1 * V := mul_le_mul_of_nonneg_right hct V0
    have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hY1)
    have h4 : V * (1 - Y) ≤ t - Y := by
      have : 0 ≤ V * Y := mul_nonneg V0 hY
      linarith
    linarith

/-- The wider condition: `c β ≥ c V`, `t c β ≥ x + c t w` and `t c β ≥ u + c t V (1 - u)` with
`u = min x 1`. -/
theorem facts_of_wide {Y β c V w t A x H u : ℝ} (hY : 0 ≤ Y) (ht : 0 ≤ t) (eA : A = x + t * H)
    (eu : u = min x 1) (hY1 : Y ≤ 1) (hYx : Y ≤ x) (h1 : c * V ≤ c * β)
    (h2 : x + c * t * w ≤ t * (c * β)) (h3 : u + c * t * V * (1 - u) ≤ t * (c * β)) :
    c * V ≤ c * β ∧ A ≤ t * (H + c * β - c * w) ∧ c * t * V * (1 - Y) ≤ t * (c * β) - Y := by
  refine ⟨h1, ?_, ?_⟩
  · have e : t * (H + c * β - c * w) - A = t * (c * β) - x - c * t * w := by rw [eA]; ring
    linarith
  · have hu : Y ≤ u := by rw [eu]; exact le_min hYx hY1
    have h0 : c * t * V ≤ t * (c * β) := by
      have := mul_le_mul_of_nonneg_left h1 ht
      linarith
    -- linear in `Y`, so it is enough to know it at `0` and at `u`
    rcases le_total (c * t * V) 1 with h | h
    · have : 0 ≤ (u - Y) * (1 - c * t * V) := mul_nonneg (by linarith) (by linarith)
      linarith
    · have : 0 ≤ Y * (c * t * V - 1) := mul_nonneg hY (by linarith)
      linarith

/-- Case S3 from the derived facts. -/
theorem S3_of_facts {Y p H β c Z w V d E B U k x t A I L D N N₀ R q δ M₀ F f j₀ σ H₀ Ea : ℝ}
    (hY : 0 < Y) (hY1 : Y ≤ 1) (hp : 0 ≤ p) (hH : 0 ≤ H) (hβ : 0 ≤ β) (hc : 0 < c) (hc1 : c ≤ 1)
    (hZ : 0 ≤ Z) (hw : 0 ≤ w)
    (eV : V = Z + w) (ed : d = 1 - c) (eE : E = 1 - Y) (eB : B = 1 + H) (eU : U = c * (1 + β)) (ek : k = H + U) (ex : x = Y + p) (et : t = x + V) (eA : A = x + t * H)
    (eI : I = p + t * H) (eL : L = 1 + V) (eD : D = x + (t + 1) * k)
    (eN : N = Y + k) (eN₀ : N₀ = d * Y + k) (eR : R = (k * V + d * (x * E + H * p)) / N₀)
    (eq : q = N * R - t * H * Y) (eδ : δ = Z * D / L - I) (eM₀ : M₀ = Y - δ)
    (eF : F = q + A * (Y + H + c * R) + H * c * R) (ef : f = A * E + L * c * R - q)
    (ej₀ : j₀ = B + c * β) (eσ : σ = j₀ / c - V)
    (eH₀ : H₀ = t * B * (1 + β - Y) + t * U * (β - V) + B * p - q)
    (eEa : Ea = (A + Z) * (N + c * H) - c * A * (B + w))
    (hM₀ : 0 ≤ M₀) (h3 : M₀ + t * U ≤ 1 + β)
    (hS : c * V ≤ c * β) (htF : A ≤ t * (H + c * β - c * w))
    (hta : c * t * V * (1 - Y) ≤ t * (c * β) - Y) :
    0 < Ea ∧ N * (A * f - Z * F) ≤ Ea * (H₀ - σ * δ) := by
  have V0 : 0 ≤ V := by rw [eV]; positivity
  have d0 : 0 ≤ d := by rw [ed]; linarith
  have U0 : 0 < U := by rw [eU]; positivity
  have k0 : 0 < k := by rw [ek]; positivity
  have x0 : 0 < x := by rw [ex]; positivity
  have t0 : 0 < t := by rw [et]; positivity
  have A0 : 0 < A := by rw [eA]; positivity
  have L0 : 0 < L := by rw [eL]; positivity
  have N0 : 0 < N₀ := by rw [eN₀]; have := mul_nonneg d0 hY.le; linarith
  have hct : c * t ≤ 1 := by
    have h : 0 ≤ (1 + β) * (1 - c * t) := by
      have h' : t * U = (1 + β) * (c * t) := by rw [eU]; ring
      rw [h'] at h3; linarith
    have := nonneg_of_mul_nonneg_right h (by positivity)
    linarith
  have hcw : c * w ≤ c * β :=
    (mul_le_mul_of_nonneg_left (by rw [eV]; linarith : w ≤ V) hc.le).trans hS
  have hEa : 0 < Ea := by
    have h : Ea = A * (Y + (H + c * β - c * w)) + Z * (N + c * H) := by
      rw [eEa, eN, ek, eU, eB]; ring
    have a : 0 < A * (Y + (H + c * β - c * w)) := mul_pos A0 (by linarith)
    have b : 0 ≤ Z * (N + c * H) := by
      have : 0 ≤ N := by rw [eN]; linarith
      exact mul_nonneg hZ (add_nonneg this (mul_nonneg hc.le hH))
    linarith
  refine ⟨hEa, ?_⟩
  have Lδ : L * δ = Z * D - L * I := by rw [eδ]; field_simp
  have hR : N₀ * R = k * V + d * (x * E + H * p) := by rw [eR]; field_simp
  have hcσ : c * σ = B + c * β - c * V := by rw [eσ, ej₀]; field_simp
  have hq : L * M₀ = L * A - Z * D := by
    rw [eM₀, mul_sub, Lδ, eI, eA, ex]; ring
  have hδ : δ = Y - M₀ := by rw [eM₀]; ring
  have key := h_nonneg (x := x) (Y := Y) (p := p) (m := M₀) (H := H) (β := β) (c := c) (Z := Z)
    (w := w) (s := 1 + w) (E := Ea) (Qc := c * (t * B * (1 + β - Y) + t * U * (β - V) + B * p)
      - (B + c * β - c * V) * (Y - M₀))
    hY.le hY1 hp hM₀ hH hβ hc.le hc1 hZ hw ex eB eU ek eV eL et eA eD rfl rfl rfl eN eEa rfl hq hct
    (by linarith) htF hta
  have h1 : c * (t * B * (1 + β - Y) + t * U * (β - V) + B * p) - (B + c * β - c * V) * (Y - M₀)
      = c * (q + H₀ - σ * δ) := by rw [← hcσ, eH₀, hδ]; ring
  rw [h1] at key
  have h2 : Ea * q + N * (A * f - Z * F)
      = N * A * (A * (1 - Y) - Z * (Y + H)) + c * t * H * Y * (A * (1 + w) - Z * H) := by
    rw [eF, ef, eq, eEa, eL, eE, eV, eB]
    rw [eE] at hR
    rw [eN₀, ed] at hR
    rw [eN]
    linear_combination (-(A + Z) * (0 : ℝ)) * hR
  have h4 : c * (Ea * (H₀ - σ * δ) - N * (A * f - Z * F))
      = Ea * (c * (q + H₀ - σ * δ)) - c * N * A * (A * (1 - Y) - Z * (Y + H))
        - c ^ 2 * t * H * Y * (A * (1 + w) - Z * H) := by
    linear_combination (-c) * h2
  have h5 : 0 ≤ c ^ 2 * t * H ^ 2 * Y * Z :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg c) t0.le) (sq_nonneg H)) hY.le) hZ
  have h6 : 0 ≤ c * (Ea * (H₀ - σ * δ) - N * (A * f - Z * F)) := by
    rw [h4]; exact h5.trans key
  have := nonneg_of_mul_nonneg_right h6 hc
  linarith

/-- Case S3 for `c β ≥ 1`. -/
theorem S3_large {Y p H β c Z w V d E B U k x t A I L D N N₀ R q δ M₀ F f j₀ σ H₀ Ea : ℝ}
    (hY : 0 < Y) (hY1 : Y ≤ 1) (hp : 0 ≤ p) (hH : 0 ≤ H) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hZ : 0 ≤ Z) (hw : 0 ≤ w)
    (eV : V = Z + w) (ed : d = 1 - c) (eE : E = 1 - Y) (eB : B = 1 + H) (eU : U = c * (1 + β)) (ek : k = H + U) (ex : x = Y + p) (et : t = x + V) (eA : A = x + t * H)
    (eI : I = p + t * H) (eL : L = 1 + V) (eD : D = x + (t + 1) * k)
    (eN : N = Y + k) (eN₀ : N₀ = d * Y + k) (eR : R = (k * V + d * (x * E + H * p)) / N₀)
    (eq : q = N * R - t * H * Y) (eδ : δ = Z * D / L - I) (eM₀ : M₀ = Y - δ)
    (eF : F = q + A * (Y + H + c * R) + H * c * R) (ef : f = A * E + L * c * R - q)
    (ej₀ : j₀ = B + c * β) (eσ : σ = j₀ / c - V)
    (eH₀ : H₀ = t * B * (1 + β - Y) + t * U * (β - V) + B * p - q)
    (eEa : Ea = (A + Z) * (N + c * H) - c * A * (B + w))
    (hM₀ : 0 ≤ M₀) (h3 : M₀ + t * U ≤ 1 + β) (ha : 1 ≤ c * β) :
    0 < Ea ∧ N * (A * f - Z * F) ≤ Ea * (H₀ - σ * δ) := by
  have c0 : 0 < c := by
    rcases hc.lt_or_eq with h | h
    · exact h
    · rw [← h] at ha; linarith
  have β0 : 0 ≤ β := by
    have : 0 < c * β := by linarith
    exact (pos_of_mul_pos_right this hc).le
  have V0 : 0 ≤ V := by rw [eV]; positivity
  have x0 : 0 ≤ x := by rw [ex]; linarith
  have t0 : 0 ≤ t := by rw [et]; positivity
  have U0 : 0 ≤ U := by rw [eU]; positivity
  have hct : c * t ≤ 1 := by
    have h : 0 ≤ (1 + β) * (1 - c * t) := by
      have h' : t * U = (1 + β) * (c * t) := by rw [eU]; ring
      rw [h'] at h3; linarith
    have := nonneg_of_mul_nonneg_right h (by positivity)
    linarith
  obtain ⟨hS, htF, hta⟩ := facts_of_large (Y := Y) (w := w) (V := V) (A := A) (x := x) (H := H)
    hY.le hc t0 hct hw (by rw [eV]; linarith) (by rw [et]; linarith) hY1 et (by rw [ex]; linarith) eA ha
  exact S3_of_facts hY hY1 hp hH β0 c0 hc1 hZ hw eV ed eE eB eU ek ex et eA eI eL eD eN eN₀ eR eq
    eδ eM₀ eF ef ej₀ eσ eH₀ eEa hM₀ h3 hS htF hta

/-- Case S3 under the wider condition (`c β < 1` is allowed). -/
theorem S3_wide {Y p H β c Z w V d E B U k x t A I L D N N₀ R q δ M₀ F f j₀ σ H₀ Ea : ℝ}
    (hY : 0 < Y) (hY1 : Y ≤ 1) (hp : 0 ≤ p) (hH : 0 ≤ H) (hβ : 0 ≤ β) (hc : 0 < c) (hc1 : c ≤ 1)
    (hZ : 0 ≤ Z) (hw : 0 ≤ w)
    (eV : V = Z + w) (ed : d = 1 - c) (eE : E = 1 - Y) (eB : B = 1 + H) (eU : U = c * (1 + β)) (ek : k = H + U) (ex : x = Y + p) (et : t = x + V) (eA : A = x + t * H)
    (eI : I = p + t * H) (eL : L = 1 + V) (eD : D = x + (t + 1) * k)
    (eN : N = Y + k) (eN₀ : N₀ = d * Y + k) (eR : R = (k * V + d * (x * E + H * p)) / N₀)
    (eq : q = N * R - t * H * Y) (eδ : δ = Z * D / L - I) (eM₀ : M₀ = Y - δ)
    (eF : F = q + A * (Y + H + c * R) + H * c * R) (ef : f = A * E + L * c * R - q)
    (ej₀ : j₀ = B + c * β) (eσ : σ = j₀ / c - V)
    (eH₀ : H₀ = t * B * (1 + β - Y) + t * U * (β - V) + B * p - q)
    (eEa : Ea = (A + Z) * (N + c * H) - c * A * (B + w))
    (hM₀ : 0 ≤ M₀) (h3 : M₀ + t * U ≤ 1 + β) (h1 : c * V ≤ c * β) (h2 : x + c * t * w ≤ t * (c * β))
    (h4 : min x 1 + c * t * V * (1 - min x 1) ≤ t * (c * β)) :
    0 < Ea ∧ N * (A * f - Z * F) ≤ Ea * (H₀ - σ * δ) := by
  have t0 : 0 ≤ t := by rw [et, ex, eV]; linarith
  obtain ⟨hS, htF, hta⟩ := facts_of_wide (Y := Y) (w := w) (V := V) (A := A) (x := x) (H := H)
    hY.le t0 eA rfl hY1 (by rw [ex]; linarith) h1 h2 h4
  exact S3_of_facts hY hY1 hp hH hβ hc hc1 hZ hw eV ed eE eB eU ek ex et eA eI eL eD eN eN₀ eR eq
    eδ eM₀ eF ef ej₀ eσ eH₀ eEa hM₀ h3 hS htF hta

/-- The hypotheses of `S3_large` are jointly satisfiable
(`Y = 1/2`, `p = 0`, `H = 1/10`, `β = c = 1`, `Z = w = 0`, so `t = 1/2`, `M₀ = A = 11/20`). -/
example : ∃ Y p H β c Z w t U M₀ : ℝ, 0 < Y ∧ Y ≤ 1 ∧ 0 ≤ p ∧ 0 ≤ H ∧ 0 ≤ c ∧ c ≤ 1 ∧ 0 ≤ Z
    ∧ 0 ≤ w ∧ t = Y + p + (Z + w) ∧ U = c * (1 + β)
    ∧ M₀ = Y - (Z * (Y + p + (t + 1) * (H + U)) / (1 + (Z + w)) - (p + t * H))
    ∧ 0 ≤ M₀ ∧ M₀ + t * U ≤ 1 + β ∧ 1 ≤ c * β :=
  ⟨1/2, 0, 1/10, 1, 1, 0, 0, 1/2, 2, 11/20, by norm_num⟩

end MinimalityExtra.TricappedMiddleRange.CaseThreeLarge
