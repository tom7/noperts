module

public import Mathlib.Tactic

/-!
# A bipyramid over a pentagon, two tests from the short edge: the computation

`gram_contradiction`: the rows of a solid that is not locally Rupert contradict each test. Only the products of the vectors `p`, `e`, `g` occur.
-/

@[expose] public section

namespace MinimalityExtra

namespace ShortEdge

/-- **The computation.** `pp`, `pe`, `ee` are the products of `p` and `e`, and `u`, `S` those of `p` and `e` with `g`, which has length one. -/
theorem gram_contradiction {a b m i d f R s1 h pp pe ee u S ρ : ℝ} (i1 : i < 1) (d0 : 0 < d) (b1 : 1 ≤ b) (m0 : 0 < m) (s10 : 0 < s1)
    (R1 : 1 < R) (n0 : b * s1 < m) (an : m - b * s1 < a - 1) (K : d * (a - 1) < b * (1 - i)) (hR : (1 - i) * R = f - d * s1)
    (hρ : ρ * (b * (1 - i)) = d) (h0 : 0 < h) (h1 : h ≤ 1) (hh : h = 1 ∨ h * R = b * s1)
    (u0 : 0 ≤ u) (au : (a - 1) * u ≤ m - b * S) (sS : s1 ≤ S) (ang : pe ≤ S * u) (cs : S * S < ee) (pp0 : 0 < pp)
    (r2 : ρ * -(b * pe - b * s1 * u - b * b * ee + b * (b * s1) * S + m * (b * S) - m * (b * s1)) ≤
      -(R * u - pp - b * R * S + b * pe + m * R - m * u))
    (r3 : 0 ≤ -(h * ((1 - i) * pp + d * pe - f * u)) + b * ((1 - i) * pe + d * ee - f * S))
    (r4 : 0 ≤ -(h * pp) + b * pe)
    (unimodal : 0 < pe → pe < S → i * pe - d * ee + f * S < pe → pe - b * ee + m * S < a * pe → ee ≤ pe)
    (test : (m - b * s1) * (1 - i + d) ≤ (a - 1) * f ∨
      (d * (m - b * s1) * (1 - i + d) < b ^ 2 * s1 * (1 - i) ^ 2 ∧
        (u - b * S + m) * (R + m - b * s1) + -(R * u - pp - b * R * S + b * pe + m * R - m * u) +
          -(b * pe - b * s1 * u - b * b * ee + b * (b * s1) * S + m * (b * S) - m * (b * s1)) ≤ a * (u - b * S + m))) : False := by
  have b0 : 0 < b := one_pos.trans_le b1
  have j0 : 0 < 1 - i := sub_pos.2 i1
  have ρ0 : 0 < ρ := pos_of_mul_pos_left (hρ.symm ▸ d0) (mul_pos b0 j0).le
  obtain ⟨B, hB⟩ : ∃ B, B = b * s1 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = b * S - B := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = R - u := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = R + m - B := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = u - b * S + m := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = -(R * u - pp - b * R * S + b * pe + m * R - m * u) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = -(b * pe - B * u - b * b * ee + b * B * S + m * (b * S) - m * B) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = b * R * S - R * B - b * pe + B * u := ⟨_, rfl⟩
  simp only [← hB] at r2 test n0 an
  rw [← hY, ← hZ] at r2
  rw [← hY, ← hZ, ← ht, ← hM] at test
  have B0 : 0 < B := hB ▸ mul_pos b0 s10
  have S0 : 0 < S := s10.trans_le sS
  have D0 : 0 ≤ D := by
    have := mul_le_mul_of_nonneg_left sS b0.le
    linarith
  have a1 : 0 < a - 1 := (sub_pos.2 n0).trans an
  have auD : (a - 1) * u ≤ m - B - D := by linarith
  have u1 : u < 1 := by
    refine lt_of_mul_lt_mul_left (a := a - 1) ?_ a1.le
    linarith
  have X0 : 0 < X := by linarith
  have M0 : 0 < M := by linarith
  have ρa : ρ * (a - 1) < 1 := by
    have h : ρ * (a - 1) * (b * (1 - i)) < 1 * (b * (1 - i)) := by
      have e : ρ * (a - 1) * (b * (1 - i)) = d * (a - 1) := by linear_combination (a - 1) * hρ
      linarith
    exact lt_of_mul_lt_mul_right h (mul_pos b0 j0).le
  have ρD : ρ * D < X := by
    have h1 : D < (a - 1) * X := by
      have := mul_lt_mul_of_pos_left R1 a1
      rw [hX]; linarith
    have h2 := mul_lt_mul_of_pos_left h1 ρ0
    have h3 := mul_lt_mul_of_pos_right ρa X0
    linarith
  have EX : X * D ≤ E := by
    have h := mul_le_mul_of_nonneg_left ang b0.le
    have e : E - X * D = b * (S * u - pe) := by rw [hE, hX, hD]; ring
    have := mul_le_mul_of_nonneg_left ang b0.le
    linarith
  -- the row `⟪w, p - B⟫` in the letters `X`, `D`, `Y`, `Z`
  have low : (1 - i) * (m * (X - ρ * D) + Y - ρ * Z) ≤ (1 - h) * ((1 - i) * pp + d * pe - f * u) := by
    have e : (1 - h) * ((1 - i) * pp + d * pe - f * u) - (1 - i) * (m * (X - ρ * D) + Y - ρ * Z) =
        -(h * ((1 - i) * pp + d * pe - f * u)) + b * ((1 - i) * pe + d * ee - f * S) := by
      have hf : f = (1 - i) * R + d * s1 := by linear_combination -hR
      have hd : d = ρ * (b * (1 - i)) := hρ.symm
      rw [hX, hD, hY, hZ, hB, hf, hd]; ring
    linarith
  have pos : 0 < (1 - i) * (m * (X - ρ * D) + Y - ρ * Z) :=
    mul_pos j0 (by linarith [mul_pos m0 (sub_pos.2 ρD)])
  have h1' : h < 1 := by
    refine h1.lt_of_ne fun e => ?_
    rw [e, sub_self, zero_mul] at low
    exact lt_irrefl _ (pos.trans_le low)
  have hR' : h * R = B := hB ▸ hh.resolve_left h1'.ne
  -- `e` is closer to `p` than to the origin
  have ppB : 0 < (1 - i) * pp + d * pe - f * u := pos_of_mul_pos_right (pos.trans_le low) (sub_pos.2 h1').le
  have pe0 : 0 < pe := by
    have h2 := mul_pos h0 pp0
    exact pos_of_mul_pos_right (a := b) (by linarith) b0.le
  have eg : pe < S := by
    have := mul_lt_mul_of_pos_left u1 S0
    linarith
  have eB : i * pe - d * ee + f * S < pe := by
    have h2 := mul_pos h0 ppB
    have h3 : 0 < b * ((1 - i) * pe + d * ee - f * S) := by linarith
    have := pos_of_mul_pos_right h3 b0.le
    linarith
  have eC : pe - b * ee + m * S < a * pe := by
    -- `B = (i - d / b) p + (a d / b) C + (f - d m / b) g`
    have h2 : b * (i * pe - d * ee + f * S) < b * pe := mul_lt_mul_of_pos_left eB b0
    have h3 : 0 ≤ (b * f - d * m) * (S - pe) := by
      have h4 : d * m ≤ b * f := by
        have hf : f = (1 - i) * R + d * s1 := by linear_combination -hR
        have e : b * f - d * m = b * (1 - i) * R - d * (m - B) := by rw [hf, hB]; ring
        have h5 := mul_lt_mul_of_pos_left an d0
        have h6 := mul_le_mul_of_nonneg_left R1.le (mul_pos b0 j0).le
        linarith
      exact mul_nonneg (by linarith) (sub_pos.2 eg).le
    have h4 : 0 < (b * f - d * m - (b * (1 - i) - d * (a - 1))) * pe := by
      refine mul_pos ?_ pe0
      have hf : f = (1 - i) * R + d * s1 := by linear_combination -hR
      have e : b * f - d * m - (b * (1 - i) - d * (a - 1)) = b * (1 - i) * (R - 1) + d * (a - 1 - (m - B)) := by rw [hf, hB]; ring
      rw [e]
      exact add_pos (mul_pos (mul_pos b0 j0) (sub_pos.2 R1)) (mul_pos d0 (sub_pos.2 an))
    have h5 : d * (pe - b * ee + m * S) < d * (a * pe) := by linarith
    exact lt_of_mul_lt_mul_left h5 d0.le
  have eE : ee ≤ pe := unimodal pe0 eg eB eC
  have Su : S < u := lt_of_mul_lt_mul_left (cs.trans_le (eE.trans ang)) S0.le
  obtain ⟨z, hz⟩ : ∃ z, z = b * S := ⟨_, rfl⟩
  have z0 : 0 < z := hz ▸ mul_pos b0 S0
  have zu : 0 < b * u - z := by
    have := mul_lt_mul_of_pos_left Su b0
    linarith
  -- the row along `34`
  have tz : t * D + Z ≤ z * (b * u - z) := by
    have e : z * (b * u - z) - (t * D + Z) = b * b * (pe - ee) + (b - 1) * (E - X * D) := by
      rw [hz, ht, hD, hZ, hE, hX]; ring
    have h2 := mul_nonneg (mul_pos b0 b0).le (sub_nonneg.2 eE)
    have h3 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 EX)
    linarith
  -- the row at `e - (h / b) p`
  have ten : h * (M * X + Y) + (1 - h) * (1 + ρ) * E ≤ ρ * (Z + M * D) := by
    have e : (1 - i) * (ρ * (Z + M * D) - (h * (M * X + Y) + (1 - h) * (1 + ρ) * E)) =
        -(h * ((1 - i) * pp + d * pe - f * u)) + b * ((1 - i) * pe + d * ee - f * S) := by
      have hf : f = (1 - i) * R + d * s1 := by linear_combination -hR
      have hd : d = ρ * (b * (1 - i)) := hρ.symm
      have hs : s1 = h * R / b := by rw [hR', hB]; field_simp
      have hBh : B = h * R := hR'.symm
      rw [hZ, hM, hD, hY, hE, hX, hBh, hf, hd, hs]; field_simp; ring
    have h2 : 0 ≤ (1 - i) * (ρ * (Z + M * D) - (h * (M * X + Y) + (1 - h) * (1 + ρ) * E)) := e ▸ r3
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h2 j0)
  have h10 : 0 ≤ 1 - h := (sub_pos.2 h1').le
  have XD : 0 ≤ X * D := mul_nonneg X0.le D0
  have E0 : 0 ≤ E := XD.trans EX
  -- `X < ρ (b u - B)`
  have fifteen : X < ρ * (b * u - B) := by
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = h / (1 - h) := ⟨_, rfl⟩
    have eκ : κ * (1 - h) = h := by rw [hκ, div_mul_cancel₀ _ (sub_pos.2 h1').ne']
    have κ0 : 0 < κ := hκ ▸ div_pos h0 (sub_pos.2 h1')
    obtain ⟨A, hA⟩ : ∃ A, A = D + κ * M := ⟨_, rfl⟩
    have zA : z < A := by
      have e : (A - z) * (1 - h) = h * m := by
        rw [hA, hz, hD]; linear_combination M * eκ + hR' + h * hM
      have h2 : 0 < (A - z) * (1 - h) := e ▸ mul_pos h0 m0
      exact sub_pos.1 (pos_of_mul_pos_left h2 h10)
    have A0 : 0 < A := z0.trans zA
    have key : X * A ≤ ρ * (t * D + Z + D * A) := by
      have h2 : X * A * (1 - h) ≤ ρ * (t * D + Z + D * A) * (1 - h) := by
        have e1 : X * A * (1 - h) = X * D * (1 - h) + h * M * X := by rw [hA]; linear_combination X * M * eκ
        have e2 : ρ * (t * D + Z + D * A) * (1 - h) = ρ * (Z * (1 - h) + M * D - X * D * (1 - h)) := by
          have hMt : M = X + t + D := by rw [hM, hX, ht, hD]; ring
          rw [hA, hMt]; linear_combination ρ * D * (X + t + D) * eκ
        have h3 := mul_le_mul_of_nonneg_left EX (mul_nonneg h10 (add_pos one_pos ρ0).le)
        have h4 := mul_le_mul_of_nonneg_left r2 h0.le
        rw [e1, e2]; linarith
      exact le_of_mul_le_mul_right h2 (sub_pos.2 h1')
    have h2 : z * (b * u - z) < A * (b * u - z) := mul_lt_mul_of_pos_right zA zu
    have h3 : ρ * (t * D + Z + D * A) < ρ * (A * (b * u - z) + D * A) := mul_lt_mul_of_pos_left (by linarith) ρ0
    have h4 : X * A < ρ * (b * u - B) * A := by
      have e : ρ * (A * (b * u - z) + D * A) = ρ * (b * u - B) * A := by rw [hD, hz]; ring
      exact key.trans_lt (e ▸ h3)
    exact lt_of_mul_lt_mul_right h4 A0.le
  have x15 : f < u * (1 - i + d) := by
    have h2 := mul_lt_mul_of_pos_left fifteen j0
    have e : (1 - i) * (ρ * (b * u - B)) = d * u - d * s1 := by rw [hB]; linear_combination (u - s1) * hρ
    have hX' : (1 - i) * X = (1 - i) * R - (1 - i) * u := by rw [hX]; ring
    linarith
  have jd : 0 < 1 - i + d := add_pos j0 d0
  rcases test with testA | ⟨testB, part2⟩
  · have h2 := mul_lt_mul_of_pos_left x15 a1
    have h3 := mul_le_mul_of_nonneg_right (show (a - 1) * u ≤ m - B by linarith) jd.le
    linarith
  · have u0' : 0 < u := by
      have hf : f = (1 - i) * R + d * s1 := by linear_combination -hR
      have f0 : 0 < f := hf ▸ add_pos (mul_pos j0 (one_pos.trans R1)) (mul_pos d0 s10)
      exact pos_of_mul_pos_left (f0.trans x15) jd.le
    obtain ⟨n, hn⟩ : ∃ n, n = m - B := ⟨_, rfl⟩
    have n0' : 0 < n := by linarith
    have Dn : D ≤ n := by linarith [mul_nonneg a1.le u0]
    -- `D + max 0 (a - R - n - 1) ≤ n X / u`
    have nX : D * u ≤ n * X := by
      have h2 := mul_le_mul_of_nonneg_right (show D ≤ n - (a - 1) * u by linarith) u0
      have h3 := mul_le_mul_of_nonneg_right (show n ≤ a - 1 by linarith) (mul_self_nonneg u)
      have h4 := mul_nonneg n0'.le (mul_self_nonneg (1 - u))
      have h5 := mul_le_mul_of_nonneg_left R1.le n0'.le
      rw [hX]; linarith
    have nXT : (D + (a - M)) * u ≤ n * X := by
      have h2 : (n - D) * (n + D + (a - 1 - n) - (R - 1)) ≤ n * R * (a - 1) := by
        have h3 := mul_le_mul_of_nonneg_right Dn (sub_pos.2 R1).le
        have h4 := mul_nonneg (mul_pos n0' n0').le (sub_pos.2 R1).le
        have h5 := mul_nonneg (mul_nonneg n0'.le (sub_pos.2 (hn ▸ an)).le) (sub_pos.2 R1).le
        have h6 := mul_nonneg D0 (sub_pos.2 (hn ▸ an)).le
        have h7 := mul_nonneg D0 D0
        linarith
      have h8 : (a - 1) * u ≤ n - D := by linarith
      have e : D + (a - M) = n + D + (a - 1 - n) - (R - 1) - n := by rw [hM, hn]; ring
      rcases le_or_gt (n + D + (a - 1 - n) - (R - 1)) 0 with k | k
      · have := mul_nonpos_of_nonpos_of_nonneg (show D + (a - M) ≤ 0 by linarith) u0
        exact this.trans (mul_nonneg n0'.le X0.le)
      · have h9 : (a - 1) * u * (n + D + (a - 1 - n) - (R - 1)) ≤ n * R * (a - 1) :=
          (mul_le_mul_of_nonneg_right h8 k.le).trans h2
        have h10 : u * (n + D + (a - 1 - n) - (R - 1)) ≤ n * R := by
          refine le_of_mul_le_mul_left (a := a - 1) ?_ a1
          linarith
        rw [e, hX]; linarith
    have tM : t ≤ M := by linarith
    have t0 : 0 ≤ t := by linarith [mul_nonneg a1.le u0]
    have Zb : (1 + ρ) * Z ≤ (a - M) * t := by linarith
    have main : (1 - h) * Z * u + M * D * u ≤ M * (n * X) := by
      have h2 := mul_le_mul_of_nonneg_left nX M0.le
      have h3 := mul_le_mul_of_nonneg_left nXT M0.le
      rcases le_or_gt Z 0 with k | k
      · have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h10 k) u0
        linarith
      · have h4 : Z ≤ (a - M) * t := by
          have := mul_pos ρ0 k
          linarith
        have aM : 0 ≤ a - M := by
          by_contra! h
          linarith [mul_nonpos_of_nonpos_of_nonneg h.le t0]
        have h5 : (1 - h) * Z ≤ (a - M) * M := by
          have h6 := mul_le_mul_of_nonneg_right (show 1 - h ≤ 1 by linarith) k.le
          have h7 := mul_le_mul_of_nonneg_left tM aM
          linarith
        have h8 := mul_le_mul_of_nonneg_right h5 u0
        linarith
    have hu : h * u ≤ ρ * n := by
      have h2 : h * (M * X) ≤ ρ * ((1 - h) * Z + M * D) := by
        have h3 := mul_le_mul_of_nonneg_left r2 h0.le
        have h4 := mul_nonneg (mul_nonneg h10 (add_pos one_pos ρ0).le) E0
        linarith
      have h3 := mul_le_mul_of_nonneg_right h2 u0
      have h4 := mul_le_mul_of_nonneg_left main ρ0.le
      have h5 : h * u * (M * X) ≤ ρ * n * (M * X) := by linarith
      exact le_of_mul_le_mul_right h5 (mul_pos M0 X0)
    have Bu : B * u ≤ ρ * n * R := by
      have h2 := mul_le_mul_of_nonneg_right hu (one_pos.trans R1).le
      rw [← hR']; linarith
    have Ru : R < u * (1 + ρ * b) := by
      have h2 := mul_pos ρ0 B0
      linarith
    have last : B < ρ * n * (1 + ρ * b) := by
      have h2 := mul_lt_mul_of_pos_left Ru B0
      have h3 := mul_le_mul_of_nonneg_right Bu (show 0 ≤ 1 + ρ * b by linarith [mul_pos ρ0 b0])
      have h4 : B * R < ρ * n * (1 + ρ * b) * R := by linarith
      exact lt_of_mul_lt_mul_right h4 (one_pos.trans R1).le
    have h2 := mul_lt_mul_of_pos_left last (mul_pos b0 (pow_pos j0 2))
    have e : b * (1 - i) ^ 2 * (ρ * n * (1 + ρ * b)) = d * n * (1 - i + d) := by
      have hd : d = ρ * (b * (1 - i)) := hρ.symm
      rw [hd]; ring
    rw [e, hn, hB] at h2
    rw [hB] at testB
    linarith

end ShortEdge

end MinimalityExtra
