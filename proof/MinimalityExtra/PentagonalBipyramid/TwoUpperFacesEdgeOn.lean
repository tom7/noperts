module

public import MinimalityExtra.PentagonalBipyramid.TwoOutlines
public import MinimalityExtra.PentagonalBipyramid.Statements4

/-!
# A bipyramid over a pentagon: a view along two faces at one apex

Proof of `BipyramidViewAlongTwoFacesAtApexLocally`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

/-- The inequalities of the statement hold for the shape `J = 1/2`, `c = 3/4`, `k = 1/4`, `i = 1/4`, `d = 2`, `f = 7/4`, `a = 25`, `b = 20`, `m = 9`. -/
example : ∃ R H s0 s1 G N u v F I h eta : ℝ,
    (s1 * (3 / 4 * (1 - 1 / 4) + 2 * (1 - 1 / 2)) = (1 - 1 / 2) * (7 / 4) - (1 - 1 / 4) * (1 / 4) ∧ R * (1 - 1 / 2) = 3 / 4 * s1 + 1 / 4 ∧
      1 / 2 * H + 3 / 4 * s0 + 1 / 4 = 1 ∧ 1 / 4 * H - 2 * s0 + 7 / 4 = 1 ∧ G * (20 * (7 / 4) - 2 * 9) = 20 * (1 - 1 / 4) - 2 * (25 - 1) ∧
      u * 20 = 9 * G + 1 - 25 ∧ N * (1 / 4 * 20 - 2) = 20 * (1 - 7 / 4) + 2 * (9 - 25) ∧ v * 20 = N + 9 - 25 ∧
      F * (1 / 4) = 1 - 1 / 2 - 3 / 4 ∧ I * (1 / 2) = 1 - 3 / 4 - 1 / 4 ∧ 1 - u * h + G * eta = 0 ∧ 1 - h + F * eta = 0) ∧
    (0 < h ∧ 0 < eta ∧ 0 < R - s1 * h + eta ∧ 0 < H - s0 * h + eta ∧ 0 < I - h + eta ∧ N - v * h + eta < 0 ∧
      H < 20 * s0 ∧ 20 * s0 ≤ H + 9 ∧ (20 * s0 < H + 9 ∨ H < 0) ∧ 1 - H ≤ 2 * (1 - s0) ∧ 20 * s1 < R + (20 * s0 - H) ∧
      1 - 20 + F * (20 * s0 - H) < 0 ∧ I - 20 + (20 * s0 - H) < 0) := by
  refine ⟨29 / 25, 15 / 19, 9 / 19, 11 / 25, -33 / 17, -47 / 3, -141 / 68, -19 / 12, -1, 0, 64 / 273, 209 / 273, ?_⟩
  norm_num

open RingAndQuadrilateral OutlinePairsOfABipyramid SweepThroughAFace in
open Minimality.TricappedViews (off) in
theorem bipyramidViewAlongTwoFacesAtApexLocally : BipyramidViewAlongTwoFacesAtApexLocally := by
  intro x a b m i d f J c k R H s0 s1 G N u v F I h eta Lt hBCP hEAP h0 eta0 pABP pABQ pEAQ nBCQ t0 S0 S0s low bs1 X Y A
  obtain ⟨U, V, W⟩ := Lt.ring
  obtain ⟨a0', a1', a2', a3', a4', b0', b1', b2', b3', b4', hm, hA, hB, c0, d0, iJ, J1⟩ := W
  obtain ⟨-, -, -, -, -, -, -, -, es, hR, e1, e2, hG, hu, hN, hv, hF, hI⟩ := id Lt
  have W : StoppedWall.Ring x U V a b m i d f J c k := ⟨a0', a1', a2', a3', a4', b0', b1', b2', b3', b4', hm, hA, hB, c0, d0, iJ, J1⟩
  obtain ⟨a0, b0, m0, k0, i0, di, L0, D0⟩ := W.pos
  have J0 : 0 < J := i0.trans iJ
  have U0 := f0 W es hR
  have U1 := f1 W hG hu
  have U2 := f2 W
  have U3 := f3 W
  have U4 := f4 W hF
  have V0 := g0 W e1 e2
  have V1 := g1 W hN hv
  have V2 := g2 W
  have V3 := g3 W
  have V4 := g4 W hI
  -- what convexity says
  have below : ∀ {n : ℝ³} {Q : ℝ → ℝ → ℝ → ℝ} {p q : Fin 7}, Form x n Q → ⟪n, x p - x q⟫ < 0 →
      Q (cp a i J p - cp a i J q) (ce a b d c p - ce a b d c q) (cg a m f k p - cg a m f k q) < 0 := by
    intro n Q p q hf l
    obtain ⟨τ, τ0, hf⟩ := hf
    have e : x p - x q = view x (cp a i J p - cp a i J q) (ce a b d c p - ce a b d c q) (cg a m f k p - cg a m f k q) := by
      rw [← sub_sub_sub_cancel_right (x p) (x q) (x 3), from_three W p, from_three W q]; unfold view; module
    rw [e, hf] at l
    exact neg_of_mul_neg_right l τ0.le
  have H1 : H < 1 := by
    have := below V0 (off W.b0 5 6 (by decide) (by decide))
    simp [cp, ce, cg] at this
    linarith
  have s01 : s0 < 1 := by
    have := below V0 (off W.b0 4 6 (by decide) (by decide))
    simp [cp, ce, cg] at this
    linarith
  have F1 : F < 1 := by
    have := below U4 (off W.a4 6 5 (by decide) (by decide))
    simp [cp, ce, cg] at this
    linarith
  have i1 : i < 1 := iJ.trans J1
  set t := b * s0 - H with ht
  have t0' : 0 < t := by linarith
  have h1 : h = 1 + F * eta := by linear_combination -hEAP
  -- `BCP`, `EAP` are independent
  have Δ : G - u * F ≠ 0 := by
    intro e
    have u1 : u = 1 := by
      have : eta * (G - u * F) = u - 1 := by rw [h1] at hBCP; linear_combination hBCP
      rw [e, mul_zero] at this
      linarith
    have G1 : G = F := by rw [u1, one_mul] at e; linarith
    have l := below U4 (off W.a4 1 5 (by decide) (by decide))
    obtain ⟨τ, τ0, hf⟩ := U1
    have z : ⟪U 1, x 1 - x 5⟫ = 0 := Minimality.TricappedViews.on W.a1 1 5 (by decide) (by decide)
    have e' : x 1 - x 5 = view x (cp a i J 1 - cp a i J 5) (ce a b d c 1 - ce a b d c 5) (cg a m f k 1 - cg a m f k 5) := by
      rw [← sub_sub_sub_cancel_right (x 1) (x 5) (x 3), from_three W 1, from_three W 5]; unfold view; module
    rw [e', hf, u1, G1] at z
    simp [cp, ce, cg] at z l
    rcases z with z | z <;> linarith
  obtain ⟨zg, hzg⟩ : ∃ zg, zg * (G - u * F) = -1 - u := ⟨_, div_mul_cancel₀ _ Δ⟩
  set ze := 1 - F * zg with hze
  -- a view with the outline `0 5 3 6` next to `p - b e + t g`
  obtain ⟨δ, δ0, hCDP⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < m - t + ε * (m / b - s0 - δ) := by
    rcases S0s with S | S
    · exact ⟨1, one_pos, near (by fun_prop) (by simp; linarith)⟩
    · have δ0 : 0 < -H / (2 * b) := div_pos (neg_pos.2 S) (mul_pos two_pos b0)
      refine ⟨_, δ0, eventually_nhdsWithin_of_forall fun ε (ε0 : 0 < ε) => ?_⟩
      have e : m / b - s0 - -H / (2 * b) = (m - b * s0 + H / 2) / b := by field_simp; ring
      have p : 0 < m / b - s0 - -H / (2 * b) := e ▸ div_pos (by linarith) b0
      have := mul_pos ε0 p
      linarith
  have inj : Function.Injective ![(0 : Fin 7), 5, 3, 6] := by decide
  have inj' : Function.Injective ![(1 : Fin 7), 5, 4, 6] := by decide
  -- the turns of `1 5 4 6` at `p - b e + t g`
  have P0 : 0 < 1 - s0 := by linarith
  have Q0 : 0 < 1 - H := by linarith
  have D' : 0 < i * b - d := by linarith
  have db : d < b := by linarith [mul_lt_mul_of_pos_right i1 b0]
  have PEQ : 0 < b * (1 - s0) - (1 - H) := by linarith [mul_pos (sub_pos.2 db) P0]
  have BPE : 0 < f * (b - 1) - (1 + d - i) * t := by
    have e : f * (b - 1) - (1 + d - i) * t = b * (1 - s0) - (i * b - d) * (1 - s0) + (i * b - d - 1) * (1 - H) := by
      have hf : f = 1 - i * H + d * s0 := by linear_combination e2
      rw [ht, hf]; ring
    rw [e]
    rcases le_or_gt 1 (i * b - d) with hD | hD
    · have := mul_nonneg (sub_nonneg.2 hD) Q0.le
      have := mul_pos (show 0 < b - (i * b - d) by linarith [mul_lt_mul_of_pos_right i1 b0]) P0
      linarith
    · have := mul_le_mul_of_nonneg_left low (show 0 ≤ 1 - (i * b - d) by linarith)
      have := mul_pos (show 0 < b * (1 - i) + d * (i * b - d) by
        exact add_pos (mul_pos b0 (sub_pos.2 i1)) (mul_pos d0 D')) P0
      linarith
  have neg : ∀ j, turns a b m i d f J c k ![1, 5, 4, 6] j 1 (-b) t < 0 := by
    intro j
    fin_cases j
    · have e : turns a b m i d f J c k ![1, 5, 4, 6] 0 1 (-b) t = -(f * (b - 1) - (1 + d - i) * t) := by
        simp [turns, turnOf, cp, ce, cg]; ring
      exact lt_of_eq_of_lt e (neg_neg_of_pos BPE)
    · have e : turns a b m i d f J c k ![1, 5, 4, 6] 1 1 (-b) t = -(b * (1 - s0) - (1 - H)) := by
        simp [turns, turnOf, cp, ce, cg]; rw [ht]; ring
      exact lt_of_eq_of_lt e (neg_neg_of_pos PEQ)
    · have e : turns a b m i d f J c k ![1, 5, 4, 6] 2 1 (-b) t = -((i * b - d) * (1 - s0)) := by
        have hf : f = 1 - i * H + d * s0 := by linear_combination e2
        simp [turns, turnOf, cp, ce, cg]; rw [ht, hf]; ring
      exact lt_of_eq_of_lt e (neg_neg_of_pos (mul_pos D' P0))
    · have e : turns a b m i d f J c k ![1, 5, 4, 6] 3 1 (-b) t = -((i * b - d) * (1 - H)) := by
        have hf : f = 1 - i * H + d * s0 := by linear_combination e2
        simp [turns, turnOf, cp, ce, cg]; rw [ht, hf]; ring
      exact lt_of_eq_of_lt e (neg_neg_of_pos (mul_pos D' Q0))
  have nn : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, turns a b m i d f J c k ![1, 5, 4, 6] j 1 (-b - ε) (t + ε * (s0 + δ)) < 0 := by
    refine eventually_all.2 fun j => nearNeg (turns_cont (by fun_prop) (by fun_prop) (by fun_prop)) ?_
    simpa using neg j
  obtain ⟨ε, ⟨⟨⟨⟨⟨hC, hT⟩, hP⟩, hE⟩, hQ⟩, vg0⟩, ε0⟩ :=
    ((((((hCDP.and nn).and (near (g := fun ε => R - s1 * (b + ε) + (t + ε * (s0 + δ))) (by fun_prop) (by simp; linarith))).and
      (nearNeg (g := fun ε => 1 - (b + ε) + F * (t + ε * (s0 + δ))) (by fun_prop) (by simpa using X))).and
      (nearNeg (g := fun ε => I - (b + ε) + (t + ε * (s0 + δ))) (by fun_prop) (by simp; linarith))).and
      (near (g := fun ε => t + ε * (s0 + δ)) (by fun_prop) (by simpa using t0'))).and
      (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioi (0 : ℝ) from self_mem_nhdsWithin)).exists
  replace ε0 : 0 < ε := ε0
  have v0 : 0 < ⟪U 0, view x 1 (-b - ε) (t + ε * (s0 + δ))⟫ := form_pos U0 (by linarith)
  have v4 : ⟪U 4, view x 1 (-b - ε) (t + ε * (s0 + δ))⟫ < 0 := form_neg U4 (by linarith)
  have v2 : 0 < ⟪U 2, view x 1 (-b - ε) (t + ε * (s0 + δ))⟫ := form_pos U2 (by
    have : 0 * (1 : ℝ) + -(m / b) * (-b - ε) + -1 * (t + ε * (s0 + δ)) = m - t + ε * (m / b - s0 - δ) := by field_simp; ring
    linarith)
  have v3 : ⟪U 3, view x 1 (-b - ε) (t + ε * (s0 + δ))⟫ < 0 := form_neg U3 (by linarith)
  have w2 : 0 < ⟪V 2, view x 1 (-b - ε) (t + ε * (s0 + δ))⟫ := form_pos V2 (by
    have : -1 * (1 : ℝ) + -(1 / b) * (-b - ε) + 0 * (t + ε * (s0 + δ)) = ε / b := by field_simp; ring
    exact this ▸ div_pos ε0 b0)
  have w3 : ⟪V 3, view x 1 (-b - ε) (t + ε * (s0 + δ))⟫ < 0 := form_neg V3 (by linarith)
  have w0 : 0 < ⟪V 0, view x 1 (-b - ε) (t + ε * (s0 + δ))⟫ := form_pos V0 (by
    have : H * 1 + s0 * (-b - ε) + 1 * (t + ε * (s0 + δ)) = ε * δ := by rw [ht]; ring
    exact this ▸ mul_pos ε0 δ0)
  have w4 : ⟪V 4, view x 1 (-b - ε) (t + ε * (s0 + δ))⟫ < 0 := form_neg V4 (by linarith)
  have O : HasOutline x (view x 1 (-b - ε) (t + ε * (s0 + δ))) ![0, 5, 3, 6] := by
    refine ⟨fun h => by rw [h, inner_zero_right] at v0; exact lt_irrefl _ v0, fun j => ?_⟩
    fin_cases j
    · exact side W.a0 W.a4 v0 v4
    · exact side W.a2 W.a3 v2 v3
    · exact side W.b2 W.b3 w2 w3
    · exact side W.b0 W.b4 w0 w4
  have vneg : ∀ j, turns a b m i d f J c k ![0, 5, 3, 6] j 1 (-b - ε) (t + ε * (s0 + δ)) < 0 := by
    intro j
    have h1 : 0 < -1 * turns a b m i d f J c k ![0, 5, 3, 6] 1 1 (-b - ε) (t + ε * (s0 + δ)) := by
      have e : turns a b m i d f J c k ![0, 5, 3, 6] 1 1 (-b - ε) (t + ε * (s0 + δ)) = -b - ε := by
        simp [turns, turnOf, cp, ce, cg]; ring
      rw [e]; linarith
    linarith [turns_sign W inj O 1 h1 j]
  have uneg : ∀ j, turns a b m i d f J c k ![0, 5, 3, 6] j 1 (-h) eta < 0 := by
    intro j
    fin_cases j
    · have e : turns a b m i d f J c k ![0, 5, 3, 6] 0 1 (-h) eta = -(k * h + c * eta) := by
        simp [turns, turnOf, cp, ce, cg]
      exact lt_of_eq_of_lt e (neg_neg_of_pos (add_pos (mul_pos k0 h0) (mul_pos c0 eta0)))
    · have e : turns a b m i d f J c k ![0, 5, 3, 6] 1 1 (-h) eta = -h := by simp [turns, turnOf, cp, ce, cg]
      exact lt_of_eq_of_lt e (neg_neg_of_pos h0)
    · have e : turns a b m i d f J c k ![0, 5, 3, 6] 2 1 (-h) eta = -(J * h + c) := by
        simp [turns, turnOf, cp, ce, cg]; ring
      exact lt_of_eq_of_lt e (neg_neg_of_pos (add_pos (mul_pos J0 h0) c0))
    · have e : turns a b m i d f J c k ![0, 5, 3, 6] 3 1 (-h) eta = -(c * eta * (1 - F) + k * (1 - F) * h) := by
        have hJ : J = 1 - c - F * k := by linear_combination hF
        simp [turns, turnOf, cp, ce, cg]; rw [h1, hJ]; ring
      exact lt_of_eq_of_lt e (neg_neg_of_pos (add_pos (mul_pos (mul_pos c0 eta0) (sub_pos.2 F1)) (mul_pos (mul_pos k0 (sub_pos.2 F1)) h0)))
  -- views with the outline `1 5 4 6` next to `p - h e + eta g`
  have PEQ' : 0 < 1 - h + eta := by
    have : 1 - h + eta = (1 - F) * eta := by rw [h1]; ring
    exact this ▸ mul_pos (sub_pos.2 F1) eta0
  have lim : ∀ᶠ τ in 𝓝[>] (0 : ℝ), HasOutline x (view x (1 + τ * 0) (-h + τ * ze) (eta + τ * zg)) ![1, 5, 4, 6] ∧
      ∀ j, turns a b m i d f J c k ![1, 5, 4, 6] j 1 (-b - ε) (t + ε * (s0 + δ)) *
        turns a b m i d f J c k ![1, 5, 4, 6] j (1 + τ * 0) (-h + τ * ze) (eta + τ * zg) ≤ 0 := by
    filter_upwards [near (g := fun τ => R + s1 * (-h + τ * ze) + (eta + τ * zg)) (by fun_prop) (by simp; linarith),
      near (g := fun τ => H + s0 * (-h + τ * ze) + (eta + τ * zg)) (by fun_prop) (by simp; linarith),
      near (g := fun τ => I + (-h + τ * ze) + (eta + τ * zg)) (by fun_prop) (by simp; linarith),
      nearNeg (g := fun τ => N + v * (-h + τ * ze) + (eta + τ * zg)) (by fun_prop) (by simp; linarith),
      near (g := fun τ => eta + τ * zg) (by fun_prop) (by simpa using eta0),
      near (g := fun τ => 1 + (-h + τ * ze) + (eta + τ * zg)) (by fun_prop) (by simp; linarith),
      (show ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Set.Ioi (0 : ℝ) from self_mem_nhdsWithin)] with τ q0 qH qI qN qg qP (τ0 : 0 < τ)
    have p0 : 0 < ⟪U 0, view x (1 + τ * 0) (-h + τ * ze) (eta + τ * zg)⟫ := form_pos U0 (by linarith)
    have p1 : ⟪U 1, view x (1 + τ * 0) (-h + τ * ze) (eta + τ * zg)⟫ < 0 := form_neg U1 (by
      have : 1 * (1 + τ * 0) + u * (-h + τ * ze) + G * (eta + τ * zg) = -τ := by
        rw [hze]; linear_combination hBCP + τ * hzg
      linarith)
    have p4 : 0 < ⟪U 4, view x (1 + τ * 0) (-h + τ * ze) (eta + τ * zg)⟫ := form_pos U4 (by
      have : 1 * (1 + τ * 0) + 1 * (-h + τ * ze) + F * (eta + τ * zg) = τ := by
        rw [hze]; linear_combination hEAP
      linarith)
    have p3 : ⟪U 3, view x (1 + τ * 0) (-h + τ * ze) (eta + τ * zg)⟫ < 0 := form_neg U3 (by linarith)
    have q4 : 0 < ⟪V 4, view x (1 + τ * 0) (-h + τ * ze) (eta + τ * zg)⟫ := form_pos V4 (by linarith)
    have q3 : ⟪V 3, view x (1 + τ * 0) (-h + τ * ze) (eta + τ * zg)⟫ < 0 := form_neg V3 (by linarith)
    have q00 : 0 < ⟪V 0, view x (1 + τ * 0) (-h + τ * ze) (eta + τ * zg)⟫ := form_pos V0 (by linarith)
    have q1 : ⟪V 1, view x (1 + τ * 0) (-h + τ * ze) (eta + τ * zg)⟫ < 0 := form_neg V1 (by linarith)
    have O' : HasOutline x (view x (1 + τ * 0) (-h + τ * ze) (eta + τ * zg)) ![1, 5, 4, 6] := by
      refine ⟨fun h => by rw [h, inner_zero_right] at p0; exact lt_irrefl _ p0, fun j => ?_⟩
      fin_cases j
      · exact side W.a0 W.a1 p0 p1
      · exact side W.a4 W.a3 p4 p3
      · exact side W.b4 W.b3 q4 q3
      · exact side W.b0 W.b1 q00 q1
    refine ⟨O', fun j => ?_⟩
    have h1 : 0 < 1 * turns a b m i d f J c k ![1, 5, 4, 6] 1 (1 + τ * 0) (-h + τ * ze) (eta + τ * zg) := by
      have e : turns a b m i d f J c k ![1, 5, 4, 6] 1 (1 + τ * 0) (-h + τ * ze) (eta + τ * zg) = 1 + (-h + τ * ze) + (eta + τ * zg) := by
        simp [turns, turnOf, cp, ce, cg]; ring
      rw [e, one_mul]; exact qP
    have := turns_sign W inj' O' 1 h1 j
    exact mul_nonpos_of_nonpos_of_nonneg (hT j).le (by linarith)
  exact pair W inj inj' O (view_ne U0 (vp := 1) (ve := -h) (vg := eta) (show R * 1 + s1 * -h + 1 * eta ≠ 0 by linarith)) (fun j => (mul_pos_of_neg_of_neg (vneg j) (uneg j)).le) lim A

end MinimalityExtra
