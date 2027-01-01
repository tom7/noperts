module

public import MinimalityExtra.TricappedInequalities.CapFive.Rows
public import MinimalityExtra.TricappedInequalities.CapFive.RealNumbers

/-!
# One cap above another: the inequality

`Shape.goal_pos`: for seven numbers `p, q, r, s, D, e, Y` of a solid and heights `z, F, X, E` with the rows `c1`, `A`, `ten`, `E'`, `ML`, the goal is
positive. No upper bound of `Y` is used. The proof: if it is not, then the five numbers `q, r, t / r, s D / b, e` satisfy one of the two systems.
-/

@[expose] public section

namespace MinimalityExtra.TricappedCapFive

variable {p q r s D e t a w b k P B J G : ℝ}

theorem Shape.two_q (S : Shape p q r s D e t a w b k P B J G) {ta : ℝ} (hta : t = r * ta) (ta0 : 0 ≤ ta) (D' : 0 ≤ q + D - 1 - ta) : 1 ≤ 2 * q := by
  have D0 := S.D0
  have q0 := S.q0
  have h1 : s * D ≤ b := by linarith [S.sD, mul_pos (sub_pos.2 S.p1) S.b0]
  have h2 : b * D ≤ q * q := by
    have h3 := mul_le_mul_of_nonneg_left S.ek S.k0.le
    have h4 := mul_le_mul S.kq.le S.kq.le S.k0.le q0.le
    linarith [S.W0]
  have t0 := S.t0
  have h5 : s * D ≤ q := by
    by_contra h
    have h6 := mul_lt_mul'' (not_le.1 h) (not_le.1 h) q0.le q0.le
    have h7 := mul_le_mul_of_nonneg_right h1 D0.le
    have h8 := mul_nonneg (mul_nonneg (mul_pos S.s0 D0).le D0.le) t0.le
    have e1 : s * D * (s * D) = s * D * D - s * D * D * t := by rw [S.ht]; ring
    linarith
  have h9 := mul_pos t0 (sub_pos.2 S.D1)
  have h10 := mul_nonneg (show 0 ≤ 1 - r by linarith [S.r1]) ta0
  have e1 : s * D = D - t * D := by rw [S.ht]; ring
  linarith

theorem swap_cost {A B C m : ℝ} (h : 0 ≤ A * B + C - m) : 0 ≤ C + B * A - m := by linarith

/-- **The inequality.** -/
theorem Shape.goal_pos (S : Shape p q r s D e t a w b k P B J G) {rho Y z F X E : ℝ}
    (hrho : rho = max (a / s) (a * P / (a + s * D + p * e))) (bY : b < Y) (DY : D < Y) (z0 : 0 ≤ z) (c1 : 0 ≤ s * X - E) (A : 0 ≤ X - b * F)
    (ten : 0 ≤ (a - rho * s) * X + (1 + rho) * E - (k - rho) * (b + z)) (E' : 0 ≤ (G - B * r) * z + B * J * F - J * X + r * E - e * G)
    (ML : 0 ≤ s * D + s * (1 - (1 - D / Y) * w) * z - s * (D - b * (1 - (1 - D / Y)) - a * r) * F - (p - s * (1 - D / Y)) * X -
      (1 - D / Y) * E) :
    0 < (P + B) * (E + (Y - b) * z) + a * B * (X + (Y - b) * F) - (k * e - b * D) * (Y + z) := by
  by_contra hgoal
  have p0 := S.p0
  have q0 := S.q0
  have s0 := S.s0
  have r0 := S.r0
  have t0 := S.t0
  have b0 := S.b0
  have D0 := S.D0
  have B0 := S.B0
  have J0 := S.J0
  have G0 := S.G0
  have e0 := S.e0
  have M0 : 0 < a + s * D + p * e := by linarith [S.a0, mul_pos s0 D0, mul_pos p0 e0]
  have hrs : a ≤ rho * s := by rw [← div_le_iff₀ s0, hrho]; exact le_max_left _ _
  have rho0 : 0 ≤ rho := by rw [hrho]; exact (div_pos S.a0 s0).le.trans (le_max_left _ _)
  have br : Shape.Branch s D e a p P rho := by
    rcases le_total (a * P / (a + s * D + p * e)) (a / s) with h | h
    · exact .one (by rw [hrho, max_eq_left h]; field_simp)
    · refine .two (by rw [hrho, max_eq_right h]; field_simp) ?_
      rw [div_le_div_iff₀ s0 M0] at h
      exact le_of_mul_le_mul_left (by linarith) S.a0
  obtain ⟨x, hx⟩ : ∃ x, p * x = k - rho := ⟨(k - rho) / p, by field_simp⟩
  obtain ⟨d, hd⟩ : ∃ d, b * d = s * D := ⟨s * D / b, by field_simp⟩
  obtain ⟨ta, hta⟩ : ∃ ta, t = r * ta := ⟨t / r, by field_simp⟩
  obtain ⟨f0, hf⟩ : ∃ f0, J * f0 = e * G + q * b * x := ⟨(e * G + q * b * x) / J, by field_simp⟩
  have ta0 : 0 ≤ ta := nonneg_of_mul r0 (by rw [← hta]; exact t0.le)
  have c0 : 0 < ta + s := by linarith
  have hbc : b = r * (ta + s) := by rw [S.hb, hta]; ring
  have hsb : b * (s / (ta + s)) = s * r := by rw [hbc]; field_simp
  have sb0 : 0 ≤ s / (ta + s) := (div_pos s0 c0).le
  obtain ⟨th, v, ph, Xb, f⟩ := S.failure hx rho0 hrs hd hsb hf bY DY z0 c1 A ten E' ML (not_lt.1 hgoal)
  obtain ⟨x0, V0⟩ := S.first_pos hx br
  obtain ⟨f00, T0, hth, hv⟩ := f.T0 S x0 V0
  have xq := S.x_le hx rho0
  have pxx : p * x ≤ x := by linarith [mul_pos (sub_pos.2 S.p1) x0]
  have d0 : 0 ≤ d := nonneg_of_mul b0 (by rw [hd]; exact (mul_pos s0 D0).le)
  have d1 : d ≤ 1 := by
    have : 0 ≤ b * (1 - d) := by linarith [S.sD, mul_pos (sub_pos.2 S.p1) b0]
    linarith [nonneg_of_mul b0 this]
  have ph0 : 0 ≤ ph := nonneg_of_mul B0 (f00.trans (f.f0_le S))
  have D' : 0 ≤ q + D - 1 - ta := nonneg_of_mul r0 (by linarith [S.lev])
  have hD : D = d * b / s := by rw [mul_comm d, hd]; field_simp
  have hbd : d * b = s * D := by rw [mul_comm d, hd]
  have eq : e ≤ q := S.ek.trans S.kq.le
  have q2 := S.two_q hta ta0 D'
  have ta1 : ta ≤ 1 := by linarith [S.q1, S.D1]
  have t2 : 0 ≤ 1 - 2 * t := by linarith [S.ts, S.ht, mul_pos (show 0 < 1 - q by linarith [S.q1]) s0]
  have se : 0 ≤ s - e := by linarith [S.es]
  have GJ := S.GJ S.tq
  have T'e : ∀ T : ℝ, T / (T + (b + r * B)) = T / ((b + r * B) + T) := fun T => by rw [add_comm]
  -- the numbers that depend on the lower bound `X` of `p x`
  have main : ∀ X U : ℝ, X = q - t * U → 0 ≤ X → X ≤ q → X ≤ p * x → ∀ ft psi T V v' mu th' K Fq Z : ℝ, ft = (e * G + q * (b * X)) / J →
      psi = min e ft → T = q * e - b * D - t * psi → V = X * (B + (d * b + q * s)) - t * psi → v' = T / V →
      mu = d * (1 - v') - t * (s / (ta + s)) → th' = T / (T + (b + r * B)) → K = q * (G - b * U) / J → Fq = q + t * K →
      Z = b * (G - q * X) / (J * B) →
      0 ≤ T ∧ (0 < V → ((0 < mu → 0 ≤ th' * (r * (s - min s d)) + (d - X) - mu * (ft / B)) ∧
        (0 < mu → 0 ≤ th' * (r * (s - min s d)) + (d - X) - mu * ((e * G - q * (b * (w * th'))) / (e * J + b * (r * s)))) ∧
        (0 < mu → 0 ≤ th' * (r * (s - min s d)) + (d - X) - mu * ((D * G + q * (q * X)) / (J * (q + D)))) ∧
        (0 < mu → 0 ≤ r * (s - min s d) + (d - X) - mu * ((D * G + q * (q * X)) / (J * (q + D)))) ∧
        0 ≤ th' * (r * (s - min s d)) + (d - X) - min mu 0 * (q + w * th') ∧
        0 ≤ r * (s - min s d) + (d - X) - min mu 0 * (q + w))) ∧
      (0 ≤ 0 - (ta + s + psi - U * (q + b) + d * K - s / (ta + s) * Fq) ∨ 0 ≤ d * Z - q ∨ 0 ≤ d * Fq - V ∨ 0 ≤ 0 - mu) := by
    intro X U hXU X0 Xq hX ft psi T V v' mu th' K Fq Z hft hpsi hT hV hv' hmu hth' hK hFq hZ
    have Xx := hX.trans pxx
    have ft1 : ft ≤ f0 := by rw [hft]; exact S.ft_le hf Xx
    have TT : k * e - b * D - a * f0 ≤ T := by
      rw [hT, hpsi]; exact S.T0_le (min_le_left _ _) ((min_le_right _ _).trans ft1)
    have VV : V ≤ ((s * P + p * B) * x - (k * e - b * D)) + T := by rw [hV, hT, hbd]; exact S.V_le x0 hX
    have g1 := f.f1_le S ft1
    have g2 := f.f2_le S Xx xq
    have T0' := T0.trans_le TT
    have g3 : (e * G - q * (b * (w * th'))) / (e * J + b * (r * s)) ≤ ph := by
      refine f.f3_le S ?_
      rw [hth']
      exact th_le (by linarith [mul_pos r0 B0]) T0 hth TT f.th1
    rw [hv'] at hmu
    have rw' := fun Vp => f.rows S T0 hth hv ph0 d0 sb0 hX TT VV Vp hmu hth'
    have ft0 : 0 ≤ ft := by rw [hft]; positivity
    refine ⟨T0'.le, fun Vp => ?_, ?_⟩
    · obtain ⟨-, h2, h3, h4, h5⟩ := rw' Vp
      exact ⟨h2 _ g1, h2 _ g3, h2 _ g2, h3 _ g2, h4, h5⟩
    · refine corner S hta rfl d1 d0 sb0 D' eq X0 Xq hXU (by rw [hft]; field_simp) hT T0' (fun Vp => div_mul_cancel₀ T Vp.ne')
        (by rw [hK]; field_simp) hFq (by rw [hZ]; field_simp) hmu f.th0 ?_ (by rw [hpsi]; exact le_min e0.le ft0) rfl
        (fun Vp => (rw' Vp).1 _ g1)
      linarith [mul_nonneg (sub_nonneg.2 TT) (sub_pos.2 f.th1).le]
  rcases le_total (q * s) (e + t) with cs | cs
  · have X0 : 0 ≤ q - t / s := by rw [sub_nonneg, div_le_iff₀ s0]; exact S.ts.le
    obtain ⟨m1, m2, m3⟩ := main (q - t / s) (1 / s) (by ring) X0 (by linarith [div_pos t0 s0]) (S.low_A hx br cs)
      _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    refine no_solutionA hta (by
        linarith [S.ht]) rfl hbc rfl hD S.hw rfl S.hJ S.hG rfl rfl rfl rfl rfl rfl rfl (S.hB.trans (add_comm _ _)) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl q2 S.q1.le r0.le S.r1.le ta0 ta1 d0 d1 e0.le (by linarith [S.q1])
      D' (by linarith [S.D1]) t2 (by linarith) se m1 (by linarith) ?_ m3
    rcases le_or_gt (((q - t / s) * (B + (d * b + q * s))) - t * min e ((e * G + q * (b * (q - t / s))) / J)) 0 with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (m2 h)
  · have den : e + (t + d * b) = e + (t + s * D) := by rw [hbd]
    have den0 : 0 < e + (t + d * b) := by rw [den]; linarith [mul_pos s0 D0]
    have hX := S.low_B hx br cs
    have hX2 := S.low_X2.trans hX
    rw [← den] at hX
    have X0 : 0 ≤ q - t * (q + D) / (e + (t + d * b)) := by
      rw [sub_nonneg, div_le_iff₀ den0, den]
      linarith [mul_pos (sub_pos.2 S.ts) D0, mul_pos q0 e0]
    have H0 : 0 < q + D := by linarith
    obtain ⟨m1, m2, m3⟩ := main (q - t * (q + D) / (e + (t + d * b))) ((q + D) / (e + (t + d * b))) (by ring) X0
      (by linarith [div_pos (mul_pos t0 H0) den0]) hX _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have c2 : t * (e * G) / J = t * (e * G / J) := by ring
    have TT : k * e - b * D - a * f0 ≤ q * e - b * D - t * (e * G) / J := by
      rw [c2]
      refine S.T0_le ?_ ?_
      · rw [div_le_iff₀ J0]; exact mul_le_mul_of_nonneg_left GJ e0.le
      · rw [div_le_iff₀ J0]; linarith [mul_pos (mul_pos q0 b0) x0]
    have VV := S.V_le (c := t * (e * G) / J) x0 hX2
    rw [← hbd, mul_comm _ (B + (d * b + q * s))] at VV
    have g4 := f.f2_le S (hX2.trans pxx) xq
    have grp := fun Vp => f.rows S T0 hth hv ph0 d0 sb0 hX2 TT VV Vp rfl (T'e _).symm
    refine no_solutionB hta (by
        linarith [S.ht]) rfl hbc rfl hD S.hw rfl S.hJ S.hG rfl rfl rfl rfl rfl rfl rfl rfl (S.hB.trans (add_comm _ _)) rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl q2 S.q1.le r0.le S.r1.le ta0 ta1 d0 d1 e0.le
      (by linarith [S.q1]) D' (by linarith [S.D1]) t2 (by linarith) se m1 (by linarith) (T0.le.trans TT) ?_ m3
    rcases le_or_gt ((B + (d * b + q * s)) * (q - r * (q + D) / ((r + s) + b / q)) - t * (e * G) / J) 0 with h2 | h2
    · exact Or.inl (by linarith)
    obtain ⟨-, k1, k2, k3, k4⟩ := grp h2
    have k1' := k1 _ g4
    have k2' := k2 _ g4
    have all := And.intro k2' (And.intro (fun h => swap_cost (k1' h)) (And.intro (swap_cost k3) k4))
    rcases le_or_gt ((q - t * (q + D) / (e + (t + d * b))) * (B + (d * b + q * s)) -
      t * min e ((e * G + q * (b * (q - t * (q + D) / (e + (t + d * b))))) / J)) 0 with h | h
    · exact Or.inr (Or.inl ⟨by linarith, all⟩)
    · obtain ⟨n1, n2, n3, n4, n5, n6⟩ := m2 h
      exact Or.inr (Or.inr ⟨n1, n2, n3, n4, n5, n6, all⟩)

end MinimalityExtra.TricappedCapFive
