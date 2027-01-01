module

public import MinimalityExtra.BipyramidSweep
public import MinimalityExtra.TricappedSideTurn
public import MinimalityExtra.AnglesOfABipyramid
public import MinimalityExtra.BipyramidShortEdgeCount
public import MinimalityExtra.PentagonalBipyramid.Statements2

/-!
# A bipyramid over a pentagon: two tests from the short edge

The pentagon is `0 1 2 3 4`, the apices are `5` and `6`. `p`, `e`, `g` are the vectors from `3` to `5`, `4`, `6`.

- `BipyramidShortEdgeCount`: the computation with the lengths and angles of `p`, `e`, `g`.
- `rows_side`: two rows of the outline `1 5 3 6` next to the view `e - (h / b) p`.
- `not_tilted`: the view along the edge `34` shows that `e` is not longer than its projection on `p`.
- `shortEdge_isLocallyRupert`: the theorem for one solid.
- `bipyramidWithShortEdgeTestLocally`: the theorem for every linear image.
- `shortEx_isLocallyRupert`: a solid that satisfies all hypotheses.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace ShortEdge

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring Label heights row_apices ringFaces outline_of)
open SweepThroughAFace (Shape Core Values view inner_view view_pos view_neg ne_zero_of_pos injective small limit rise quad_front continuous_view)
open PlaneThroughTwoEdges (Bip Tilt)
open AnglesOfABipyramid (bip_of edge_51 edge_52 edge_16)
open Minimality.SideWall (Edge cycle4 cycle5)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k s1 R H s0 G N : ℝ}

/-- Two rows of the outline `1 5 3 6`, at a view next to `b (e - s1 g) + ε (R g - p)`. -/
theorem rows_side (W : Core x U V a b m i d f J c k s1 R) (n0 : b * s1 < m) (Vl : Values x U V a b m i d f J c k s1 R H s0 G N) (R1 : 1 < R) (hL : ¬ IsLocallyRupert
    (univ.image x))
    {ε δ : ℝ} (ε0 : 0 < ε) (δ0 : 0 < δ) (h1 : -ε + (m * G + 1 - a) / b * b + G * (ε * R + δ - b * s1) < 0) (h3 : ε * R + δ < b * s1)
    (h6 : N * (-ε) + (N + m - a) / b * b + (ε * R + δ - b * s1) < 0) (h7 : ε < 1) (hi : d / b * ε < i) :
    0 ≤ ⟪view x (-ε) b (ε * R + δ - b * s1), x 5 - x 1⟫ ∧ 0 ≤ ⟪view x (-ε) b (ε * R + δ - b * s1), x 5 - x 3⟫ := by
  have Wr := W.toRing
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := Wr.pos
  have i1 : i < 1 := W.iJ.trans W.J1
  have d0 := W.d0
  have bb : b ≠ 0 := b0.ne'
  obtain ⟨w, hw⟩ : ∃ w, w = view x (-ε) b (ε * R + δ - b * s1) := ⟨_, rfl⟩
  have p0 : 0 < ⟪U 0, w⟫ := hw ▸ view_pos Vl.u0 (by linarith)
  have p1 : ⟪U 1, w⟫ < 0 := hw ▸ view_neg Vl.u1 h1
  have p2 : ⟪U 2, w⟫ < 0 := by
    rw [hw]; refine view_neg Vl.u2 ?_
    rw [neg_mul, div_mul_cancel₀ _ bb]
    have := add_pos (mul_pos ε0 (one_pos.trans R1)) δ0
    linarith
  have p3 : 0 < ⟪U 3, w⟫ := hw ▸ view_pos Vl.u3 (by linarith)
  have p5 : 0 < ⟪V 0, w⟫ := by
    rw [hw]; refine view_pos Vl.v0 ?_
    have HR : H < R := by
      have h : 0 < J * (R - H) := by
        rw [Vl.HR]
        have := mul_pos W.c0 (sub_pos.2 Vl.ss)
        linarith
      exact sub_pos.1 (pos_of_mul_pos_right h (i0.trans W.iJ).le)
    have h1 := mul_pos b0 (sub_pos.2 Vl.ss)
    have h2 := mul_pos ε0 (sub_pos.2 HR)
    linarith
  have p6 : ⟪V 1, w⟫ < 0 := hw ▸ view_neg Vl.v1 h6
  have p7 : ⟪V 2, w⟫ < 0 := by
    rw [hw]; refine view_neg Vl.v2 ?_
    rw [div_self bb]; linarith
  have p8 : 0 < ⟪V 3, w⟫ := hw ▸ view_pos Vl.v3 (by linarith)
  have ho : HasOutline x w ![1, 5, 3, 6] := by
    refine outline_of Wr (ne_zero_of_pos p0) _ ![0, 3, 8, 5] ![1, 2, 7, 6] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [p0, p3, p8, p5]
    · fin_cases j
      exacts [p1, p2, p7, p6]
  -- the crossing of `56` over `13`
  obtain ⟨D, hD⟩ : ∃ D, D = i + (1 - i) * R + d / b * (ε * (R - 1) + δ) := ⟨_, rfl⟩
  have D1 : 1 ≤ D := by
    have h1 := mul_le_mul_of_nonneg_left R1.le (sub_nonneg.2 i1.le)
    have h2 := mul_nonneg (div_pos d0 b0).le (add_pos (mul_pos ε0 (sub_pos.2 R1)) δ0).le
    linarith
  have D0 : 0 < D := one_pos.trans_le D1
  obtain ⟨u, hu⟩ : ∃ u, u = D⁻¹ := ⟨_, rfl⟩
  have u0 : 0 < u := hu ▸ inv_pos.2 D0
  have u1 : u ≤ 1 := hu ▸ inv_le_one_of_one_le₀ D1
  have uD : u * D = 1 := by rw [hu, inv_mul_cancel₀ D0.ne']
  have l0 : 0 ≤ u * (i - d / b * ε) := mul_nonneg u0.le (sub_pos.2 hi).le
  have l1 : u * (i - d / b * ε) ≤ 1 := by
    have h1 : i - d / b * ε ≤ 1 := by linarith [mul_pos (div_pos d0 b0) ε0]
    exact (mul_le_mul_of_nonneg_left h1 u0.le).trans (by rwa [mul_one])
  have cross : (u * (i - d / b * ε)) • x (![1, 5, 3, 6] 1) + (1 - u * (i - d / b * ε)) • x (![1, 5, 3, 6] 3) - (u • x (![1, 5, 3, 6] 0) + (1 - u) • x (![1,
      5, 3, 6] 2)) =
      (u * (d / b)) • w := by
    change (u * (i - d / b * ε)) • x 5 + (1 - u * (i - d / b * ε)) • x 6 - (u • x 1 + (1 - u) • x 3) = (u * (d / b)) • w
    have e1 : x 1 = x 3 + (x 1 - x 3) := by abel
    have e5 : x 5 = x 3 + (x 5 - x 3) := by abel
    have e6 : x 6 = x 3 + (x 6 - x 3) := by abel
    have key : u * (i + f - d * s1 + d / b * (ε * (R - 1) + δ)) = 1 := by
      have e : i + f - d * s1 = i + (1 - i) * R := by linear_combination -W.hR
      rw [e, ← hD, uD]
    rw [e1, e5, e6, W.hB, hw, view]
    generalize x 5 - x 3 = p
    generalize x 4 - x 3 = e
    generalize x 6 - x 3 = g
    match_scalars
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp at key ⊢; linear_combination -key)
  have h := quad_front (injective Wr) (by decide) ho hL l0 l1 u0.le u1 (mul_pos u0 (div_pos d0 b0)) cross
  change max ⟪x 1, w⟫ ⟪x 3, w⟫ ≤ min ⟪x 5, w⟫ ⟪x 6, w⟫ at h
  obtain ⟨h1, h3⟩ := max_le_iff.1 h
  rw [← hw]
  exact ⟨rise (le_min_iff.1 h1).1, rise (le_min_iff.1 h3).1⟩

/-- **The view along the edge `34`.** If `e` is longer than its projection on `p`, then the view along `e`, tilted to show neither face at this edge, is
unimodal. The first five hypotheses are about the heights along `e`. -/
theorem not_tilted (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) {e : ℝ³} (he : e = x 4 - x 3)
    (hBP : ⟪x 1 - x 3, e⟫ < ⟪x 5 - x 3, e⟫) (hCP : ⟪x 2 - x 3, e⟫ < ⟪x 5 - x 3, e⟫) (hPQ : ⟪x 5 - x 3, e⟫ < ⟪x 6 - x 3, e⟫)
    (hPE : ⟪x 5 - x 3, e⟫ < ⟪x 4 - x 3, e⟫) (U0 : 0 < ⟪U 0, e⟫) (U2 : ⟪U 2, e⟫ < 0) (U4 : 0 < ⟪U 4, e⟫) (V0 : 0 < ⟪V 0, e⟫)
    (V2 : ⟪V 2, e⟫ < 0) (V4 : 0 < ⟪V 4, e⟫) : False := by
  obtain ⟨σ, hσ⟩ : ∃ s, Bip x s 5 6 U V := bip_of W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4
  have hx := hσ.hx
  have s0 := hσ.s0
  have U3e : ⟪U 3, e⟫ = 0 := by rw [he]; exact on W.a3 4 3
  have V3e : ⟪V 3, e⟫ = 0 := by rw [he]; exact on W.b3 4 3
  have U3g : ⟪U 3, x 6 - x 3⟫ < 0 := off W.a3 6 3
  have U3p : ⟪U 3, x 5 - x 3⟫ = 0 := on W.a3 5 3
  have V3p : ⟪V 3, x 5 - x 3⟫ < 0 := off W.b3 5 3
  have V3g : ⟪V 3, x 6 - x 3⟫ = 0 := on W.b3 6 3
  obtain ⟨z, T⟩ := hσ.tilt (-e) (-((x 5 - x 3) + (x 6 - x 3)))
  have neg : ∀ n : ℝ³, ⟪n, e⟫ < 0 → 0 < ⟪n, -e⟫ := fun n h => by rw [inner_neg_right]; exact neg_pos.2 h
  have pos : ∀ n : ℝ³, 0 < ⟪n, e⟫ → ⟪n, -e⟫ < 0 := fun n h => by rw [inner_neg_right]; exact neg_neg_of_pos h
  have u0 : ⟪U 0, z⟫ < 0 := T.An 0 (.inl (pos _ U0))
  have u2 : 0 < ⟪U 2, z⟫ := T.Ap 2 (.inl (neg _ U2))
  have u4 : ⟪U 4, z⟫ < 0 := T.An 4 (.inl (pos _ U4))
  have v0 : ⟪V 0, z⟫ < 0 := T.An 0 |> fun _ => T.Bn 0 (.inl (pos _ V0))
  have v2 : 0 < ⟪V 2, z⟫ := T.Bp 2 (.inl (neg _ V2))
  have v4 : ⟪V 4, z⟫ < 0 := T.Bn 4 (.inl (pos _ V4))
  have u3 : 0 < ⟪U 3, z⟫ := by
    refine T.Ap 3 (.inr ⟨by rw [inner_neg_right, U3e, neg_zero], ?_⟩)
    rw [inner_neg_right, inner_add_right, U3p]; linarith
  have v3 : 0 < ⟪V 3, z⟫ := by
    refine T.Bp 3 (.inr ⟨by rw [inner_neg_right, V3e, neg_zero], ?_⟩)
    rw [inner_neg_right, inner_add_right, V3g]; linarith
  have z0 : z ≠ 0 := by
    rintro rfl
    rw [inner_zero_right] at u2
    exact lt_irrefl _ u2
  have lt : ∀ i j : Fin 7, ⟪x i - x 3, e⟫ < ⟪x j - x 3, e⟫ → ⟪x j, z⟫ < ⟪x i, z⟫ := fun i j h => by
    refine T.xp i j (.inl ?_)
    rw [← sub_sub_sub_cancel_right (x i) (x j) (x 3), inner_sub_left, inner_neg_right, inner_neg_right]; linarith
  have z15 := lt 1 5 hBP
  have z25 := lt 2 5 hCP
  have z56 := lt 5 6 hPQ
  have z54 := lt 5 4 hPE
  have z61 := z56.trans z15
  have z62 := z56.trans z25
  have e45 := hσ.edge_p.2.2.2 u3 u4
  have e64 := hσ.edge_q.2.2.2 v3 v4
  rcases lt_or_gt_of_ne (T.A0 1) with u1 | u1 <;> rcases lt_or_gt_of_ne (T.B0 1) with v1 | v1
  · -- `2 6 4 5`
    have e52 := edge_52 hσ u2 u1
    have e26 : Edge x σ z 2 6 := hσ.s2q.rot.edge hx 1 hσ.b2 hσ.b1 v2 v1
    exact hL (cycle4 hx s0 z0 e26 e64 e45 e52 (.inl z62) (.inr z54) (.inr z25))
  · -- `5 2 1 6 4`
    have e52 := edge_52 hσ u2 u1
    have e21 := hσ.edge_ring.1 v1 u1
    have e16 := edge_16 hσ v1 v0
    rcases lt_or_gt_of_ne (T.x0 1 2 (by decide)) with h | h
    · exact hL (cycle5 hx s0 z0 e21 e16 e64 e45 e52 (.inl h) (.inl z61) (.inr z54) (.inr z25))
    · exact hL (cycle5 hx s0 z0 e16 e64 e45 e52 e21 (.inl z61) (.inr z54) (.inr z25) (.inr h))
  · -- `5 1 2 6 4`
    have e51 := edge_51 hσ u1 u0
    have e12 : Edge x σ z 1 2 := hσ.s1p.edge hx 6 hσ.a1 hσ.b1 u1 v1
    have e26 : Edge x σ z 2 6 := hσ.s2q.rot.edge hx 1 hσ.b2 hσ.b1 v2 v1
    rcases lt_or_gt_of_ne (T.x0 1 2 (by decide)) with h | h
    · exact hL (cycle5 hx s0 z0 e26 e64 e45 e51 e12 (.inl z62) (.inr z54) (.inr z15) (.inr h))
    · exact hL (cycle5 hx s0 z0 e12 e26 e64 e45 e51 (.inl h) (.inl z62) (.inr z54) (.inr z15))
  · -- `5 1 6 4`
    have e51 := edge_51 hσ u1 u0
    have e16 := edge_16 hσ v1 v0
    exact hL (cycle4 hx s0 z0 e16 e64 e45 e51 (.inl z61) (.inr z54) (.inr z15))

/-- The theorem for one solid. -/
theorem shortEdge_isLocallyRupert (W : Shape x U V a b m i d f J c k s1 R) (b1 : 1 < b) (ma : m ≤ a ∨ b * s1 < R) (fd : (1 - i) * (1 - c - k) < J * (f - d))
    (test : (m - b * s1) * (1 - i + d) ≤ (a - 1) * f ∨
      (d * (m - b * s1) * (1 - i + d) < b ^ 2 * s1 * (1 - i) ^ 2 ∧ ∃ H s0 : ℝ, J * H + c * s0 + k = 1 ∧ i * H - d * s0 + f = 1 ∧ b * s0 < H + m)) :
    IsLocallyRupert (univ.image x) := by
  by_contra hL
  have Wr := W.toRing
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := Wr.pos
  obtain ⟨R1, an, H, s0, G, N, Vl⟩ := W.values
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have J0 : 0 < J := i0.trans W.iJ
  have i1 : i < 1 := W.iJ.trans J1
  have j0 : 0 < 1 - i := sub_pos.2 i1
  have s10 := W.s10
  have n0 := W.n0
  have bb : b ≠ 0 := b0.ne'
  have s1l : s1 < 1 := Vl.ss.trans Vl.s01
  have R0 : 0 < R := one_pos.trans R1
  have eR : (1 - J) * R - k = c * s1 := by
    have h : (1 - i) * ((1 - J) * R - k - c * s1) = 0 := by linear_combination (1 - J) * W.hR - W.es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left j0.ne')
  -- the face `016`
  have h6 : ∀ vp ve vg : ℝ, x 0 - x 3 = view x J c k → x 1 - x 3 = view x i (-d) f → J * H + c * s0 + k = 1 ∧ i * H - d * s0 + f = 1 := by
    intro _ _ _ eA eB
    obtain ⟨t, t0, h⟩ := Vl.v0
    have e6 : x 6 - x 3 = view x 0 0 1 := by rw [view]; module
    have on0 : ∀ j : Fin 7, j ∈ ({0, 1, 6} : Finset (Fin 7)) → ⟪V 0, x j - x 3⟫ = ⟪V 0, x 6 - x 3⟫ := fun j hj => by
      have := on W.b0 j 6 hj
      rwa [← sub_sub_sub_cancel_right (x j) (x 6) (x 3), inner_sub_right, sub_eq_zero] at this
    have A := on0 0 (by decide)
    have B := on0 1 (by decide)
    rw [eA, e6, h, h] at A
    rw [eB, e6, h, h] at B
    have A' := mul_left_cancel₀ t0.ne' A
    have B' := mul_left_cancel₀ t0.ne' B
    exact ⟨by linear_combination A', by linear_combination B'⟩
  obtain ⟨e1, e2⟩ := h6 0 0 0 (by rw [view]; exact W.hA) (by rw [view, neg_smul, ← sub_eq_add_neg]; exact W.hB)
  have La : 0 < (1 - J) * f - (1 - i) * k := W.es ▸ mul_pos s10 (add_pos (mul_pos c0 j0) (mul_pos d0 (sub_pos.2 J1)))
  have v1 : 1 - f - i * (a - m) < (i * b - d) * s1 := by
    have e : (i * b - d) * s1 - (1 - f - i * (a - m)) = (1 - i) * (R - 1) + i * (a - 1 - (m - b * s1)) := by linear_combination -W.hR
    have h := add_pos (mul_pos j0 (sub_pos.2 R1)) (mul_pos i0 (sub_pos.2 an))
    linarith
  have Lb : Label a b m i d f J c k H s0 s1 := ⟨e1, e2, W.es, La, n0, v1, b1.le, W.Jc, sub_pos.2 W.K⟩
  have row := row_apices Wr La W.km W.Jc b1.le fd hL
  -- the letters
  obtain ⟨p, hp⟩ : ∃ z, z = x 5 - x 3 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ z, z = x 4 - x 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ z, z = x 6 - x 3 := ⟨_, rfl⟩
  have vw : ∀ vp ve vg : ℝ, view x vp ve vg = vp • p + ve • e + vg • g := fun _ _ _ => by rw [view, hp, he, hg]
  have eB : x 1 - x 3 = i • p - d • e + f • g := by rw [hp, he, hg]; exact W.hB
  have eC : x 2 - x 3 = a⁻¹ • (p - b • e + m • g) := by
    rw [eq_inv_smul_iff₀ a0.ne', hp, he, hg]
    conv_rhs => rw [W.hm]
    module
  have g0 : g ≠ 0 := fun h => Δ (by rw [← hg, h]; simp [det3])
  have G0 : 0 < ⟪g, g⟫ := real_inner_self_pos.2 g0
  obtain ⟨u, hu⟩ : ∃ z, z = ⟪p, g⟫ / ⟪g, g⟫ := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ z, z = ⟪e, g⟫ / ⟪g, g⟫ := ⟨_, rfl⟩
  obtain ⟨pp, hpp⟩ : ∃ z, z = ⟪p, p⟫ / ⟪g, g⟫ := ⟨_, rfl⟩
  obtain ⟨pe, hpe⟩ : ∃ z, z = ⟪p, e⟫ / ⟪g, g⟫ := ⟨_, rfl⟩
  obtain ⟨ee, hee⟩ : ∃ z, z = ⟪e, e⟫ / ⟪g, g⟫ := ⟨_, rfl⟩
  have pg : ⟪p, g⟫ = u * ⟪g, g⟫ := by rw [hu, div_mul_cancel₀ _ G0.ne']
  have eg : ⟪e, g⟫ = S * ⟪g, g⟫ := by rw [hS, div_mul_cancel₀ _ G0.ne']
  have PP : ⟪p, p⟫ = pp * ⟪g, g⟫ := by rw [hpp, div_mul_cancel₀ _ G0.ne']
  have PE : ⟪p, e⟫ = pe * ⟪g, g⟫ := by rw [hpe, div_mul_cancel₀ _ G0.ne']
  have EE : ⟪e, e⟫ = ee * ⟪g, g⟫ := by rw [hee, div_mul_cancel₀ _ G0.ne']
  have scale : ∀ t : ℝ, 0 ≤ ⟪g, g⟫ * t → 0 ≤ t := fun t h => nonneg_of_mul_nonneg_right h G0
  -- the heights along `36`
  obtain ⟨Zc, hZc⟩ : ∃ z, z = a⁻¹ * (u - b * S + m) := ⟨_, rfl⟩
  have CG : ⟪x 2 - x 3, g⟫ = Zc * ⟪g, g⟫ := by
    rw [eC, hZc]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, pg, eg]; ring
  obtain ⟨⟨u0, uZ, Z0, sS, -, ang⟩, part2⟩ := heights Wr Lb hL (X := u) (Z := Zc) (S := S) (by rw [← hp, ← hg]; exact pg) (by rw [← hg]; exact CG)
    (by rw [← he, ← hg]; exact eg)
  have aZ : a * Zc = u - b * S + m := by rw [hZc, mul_inv_cancel_left₀ a0.ne']
  have au : (a - 1) * u ≤ m - b * S := by
    have := mul_le_mul_of_nonneg_left uZ a0.le
    linarith
  have ang' : pe ≤ S * u := by
    rw [← he, ← hp, ← hg, real_inner_comm p e, PE, pg] at ang
    exact le_of_mul_le_mul_right (by linarith) G0
  have cs : S * S < ee := by
    have ne : e - S • g ≠ 0 := by
      intro h
      apply Δ
      rw [← hp, ← he, ← hg, sub_eq_zero.1 h]
      simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
    have h := real_inner_self_pos.2 ne
    have e' : ⟪e - S • g, e - S • g⟫ = (ee - S * S) * ⟪g, g⟫ := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm e g, eg, EE]; ring
    rw [e'] at h
    exact sub_pos.1 (pos_of_mul_pos_left h G0.le)
  have pp0 : 0 < pp := by
    have p0 : p ≠ 0 := fun h => Δ (by rw [← hp, h]; simp [det3])
    have h := real_inner_self_pos.2 p0
    rw [PP] at h
    exact pos_of_mul_pos_left h G0.le
  -- the row at the apices
  obtain ⟨ρ, hρ⟩ : ∃ z, z = d / (b * (1 - i)) := ⟨_, rfl⟩
  have eρ : ρ * (b * (1 - i)) = d := by rw [hρ, div_mul_cancel₀ _ (mul_pos b0 j0).ne']
  have r2 : ρ * -(b * pe - b * s1 * u - b * b * ee + b * (b * s1) * S + m * (b * S) - m * (b * s1)) ≤
      -(R * u - pp - b * R * S + b * pe + m * R - m * u) := by
    have e1 : x 1 - x 5 = (x 1 - x 3) - p := by rw [hp, sub_sub_sub_cancel_right]
    have e2 : x 3 - x 2 = -(x 2 - x 3) := by abel
    rw [e1, e2, eB, eC] at row
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm p e, real_inner_comm p g, real_inner_comm e g, pg, eg, PP, PE, EE] at row
    refine sub_nonneg.1 (scale _ ?_)
    have hrow : 0 ≤ a⁻¹ * (⟪g, g⟫ * ((1 - i) * -(R * u - pp - b * R * S + b * pe + m * R - m * u) -
        d / b * -(b * pe - b * s1 * u - b * b * ee + b * (b * s1) * S + m * (b * S) - m * (b * s1)))) := by
      refine row.trans_eq ?_
      have hf : f = (1 - i) * R + d * s1 := by linear_combination -W.hR
      rw [hf]; field_simp; ring
    have h := nonneg_of_mul_nonneg_right hrow (inv_pos.2 a0)
    have hd : d / b = ρ * (1 - i) := by rw [← eρ]; field_simp
    rw [hd] at h
    refine nonneg_of_mul_nonneg_right (a := 1 - i) ?_ j0
    linarith
  -- the rows next to `e - (h / b) p`
  obtain ⟨h, hh⟩ : ∃ z, z = min (b * s1 / R) 1 := ⟨_, rfl⟩
  have h0 : 0 < h := hh ▸ lt_min (div_pos (mul_pos b0 s10) R0) one_pos
  have h1 : h ≤ 1 := hh ▸ min_le_right _ _
  have hR' : h * R ≤ b * s1 := by
    have := min_le_left (b * s1 / R) 1
    rw [← hh, le_div_iff₀ R0] at this; exact this
  have hcase : h = 1 ∨ h * R = b * s1 := by
    rcases le_total (b * s1 / R) 1 with k | k
    · right; rw [hh, min_eq_left k, div_mul_cancel₀ _ R0.ne']
    · left; rw [hh, min_eq_right k]
  have ma' : h = 1 → m ≤ a := fun k => ma.resolve_right fun l => by
    have h2 : b * s1 / R < 1 := (div_lt_one R0).2 l
    rw [hh, min_eq_left h2.le] at k
    exact h2.ne k
  have G1 := Vl.G1
  have G0' := Vl.G0
  have hGR : G * R < 1 := by
    have eR2 : R * (c * (1 - i) + d * (1 - J)) = c * f + d * k := by linear_combination c * W.hR + d * eR
    obtain ⟨t, t0, hv⟩ := Vl.u1
    have z1 : ⟪U 1, x 1 - x 5⟫ = 0 := on W.a1 1 5
    have z0 : ⟪U 1, x 0 - x 5⟫ < 0 := off W.a1 0 5
    have e : (c * (1 - i) + d * (1 - J)) • view x (-1) 0 R = d • (x 0 - x 5) + c • (x 1 - x 5) := by
      have e0 : x 0 - x 5 = (x 0 - x 3) - p := by rw [hp, sub_sub_sub_cancel_right]
      have e1 : x 1 - x 5 = (x 1 - x 3) - p := by rw [hp, sub_sub_sub_cancel_right]
      rw [e0, e1, eB, show x 0 - x 3 = J • p + c • e + k • g by rw [hp, he, hg]; exact W.hA, vw]
      match_scalars
      · ring
      · ring
      · linear_combination eR2
    have h := congrArg (fun z => ⟪U 1, z⟫) e
    simp only [real_inner_smul_right, inner_add_right, z1, mul_zero, add_zero, hv] at h
    have D0 : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 j0) (mul_pos d0 (sub_pos.2 J1))
    have h2 := h ▸ mul_neg_of_pos_of_neg d0 z0
    have h3 := neg_of_mul_neg_right h2 D0.le
    have h4 := neg_of_mul_neg_right h3 t0.le
    linarith
  have bu : m * G + 1 - a - h < 0 := by
    have hn := mul_lt_mul_of_pos_left G1 (sub_pos.2 n0)
    rcases hcase with k | k
    · have := mul_lt_mul_of_pos_left G1 m0
      linarith [ma' k]
    · have h2 := mul_le_mul_of_nonneg_left hGR.le h0.le
      have h3 : b * s1 * G ≤ h := by rw [← k]; linarith
      linarith
  have v6 : N * (1 - h) + m - a ≤ 0 := by
    have N1 := Vl.N1
    rcases hcase with k' | k'
    · rw [k']; linarith [ma' k']
    · have T : h * (R - 1) < a - 1 - (m - b * s1) := by
        have h2 : c * h < b * (1 - J) := by
          have h3 : c * h * R < b * (1 - J) * R := by
            have e : b * (1 - J) * R - c * h * R = b * k := by linear_combination b * eR - c * k'
            have := mul_pos b0 k0
            linarith
          exact lt_of_mul_lt_mul_right h3 R0.le
        have h3 := mul_le_mul_of_nonneg_right h2.le (sub_pos.2 R1).le
        have h4 : c * (h * (R - 1)) < c * (a - 1 - (m - b * s1)) := by linarith [W.last]
        exact lt_of_mul_lt_mul_left h4 c0.le
      have h2 := mul_le_mul_of_nonneg_left N1.le (sub_nonneg.2 h1)
      linarith
  have two : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), 0 ≤ ⟪view x (-(h - ξ)) b (-ξ), x 5 - x 1⟫ ∧ 0 ≤ ⟪view x (-(h - ξ)) b (-ξ), x 5 - x 3⟫ := by
    have A1 : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), 0 < h - ξ := small (by fun_prop) (by simpa using h0)
    have A2 : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), 0 < -(-(h - ξ) + (m * G + 1 - a) + G * -ξ) := by
      refine small (by fun_prop) ?_
      norm_num; linarith
    filter_upwards [A1, A2, self_mem_nhdsWithin] with ξ a1 a2 (ξ0 : 0 < ξ)
    have vg : (h - ξ) * R + (b * s1 - h * R + ξ * (R - 1)) - b * s1 = -ξ := by ring
    have E1 : (m * G + 1 - a) / b * b = m * G + 1 - a := div_mul_cancel₀ _ bb
    have E6 : (N + m - a) / b * b = N + m - a := div_mul_cancel₀ _ bb
    have key := rows_side W.core W.n0 Vl R1 hL (ε := h - ξ) (δ := b * s1 - h * R + ξ * (R - 1)) a1
      (add_pos_of_nonneg_of_pos (sub_nonneg.2 hR') (mul_pos ξ0 (sub_pos.2 R1))) (by rw [vg, E1]; linarith) (by linarith)
      (by
        rw [vg, E6]
        have := mul_pos ξ0 (sub_pos.2 Vl.N1)
        linarith)
      (by linarith)
      (by
        have h2 : d / b < i := (div_lt_iff₀ b0).2 di
        have h3 := mul_le_mul_of_nonneg_left (show h - ξ ≤ 1 by linarith) (div_pos d0 b0).le
        linarith)
    rwa [vg] at key
  have cont : Continuous fun ξ => view x (-(h - ξ)) b (-ξ) := continuous_view (by fun_prop) (by fun_prop) (by fun_prop)
  have l1 := limit cont (two.mono fun _ h => h.1)
  have l2 := limit cont (two.mono fun _ h => h.2)
  rw [sub_zero, neg_zero] at l1 l2
  have r3 : 0 ≤ -(h * ((1 - i) * pp + d * pe - f * u)) + b * ((1 - i) * pe + d * ee - f * S) := by
    have e1 : x 5 - x 1 = p - (x 1 - x 3) := by rw [hp, sub_sub_sub_cancel_right]
    rw [vw, e1, eB] at l1
    simp only [inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm p e, pg, eg, PP, PE, EE, zero_smul, add_zero] at l1
    refine scale _ (l1.trans_eq ?_)
    ring
  have r4 : 0 ≤ -(h * pp) + b * pe := by
    rw [vw, ← hp] at l2
    simp only [inner_add_left, real_inner_smul_left, real_inner_comm p e, PP, PE, zero_smul, add_zero] at l2
    refine scale _ (l2.trans_eq ?_)
    ring
  -- the view along `34`
  have unimodal : 0 < pe → pe < S → i * pe - d * ee + f * S < pe → pe - b * ee + m * S < a * pe → ee ≤ pe := by
    intro pe0 peS hB hC
    by_contra! hE
    have S0 : 0 < S := s10.trans_le sS
    have hBe : ⟪x 1 - x 3, e⟫ = (i * pe - d * ee + f * S) * ⟪g, g⟫ := by
      rw [eB]
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_comm e g, eg, PE, EE]; ring
    have hCe : ⟪x 2 - x 3, e⟫ = a⁻¹ * (pe - b * ee + m * S) * ⟪g, g⟫ := by
      rw [eC]
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_comm e g, eg, PE, EE]; ring
    have hPe : ⟪x 5 - x 3, e⟫ = pe * ⟪g, g⟫ := by rw [← hp]; exact PE
    have hQe : ⟪x 6 - x 3, e⟫ = S * ⟪g, g⟫ := by rw [← hg, real_inner_comm]; exact eg
    have hEe : ⟪x 4 - x 3, e⟫ = ee * ⟪g, g⟫ := by rw [← he]; exact EE
    have e3 : x 4 - x 3 = view x 0 1 0 := by rw [vw, he]; module
    have ev : e = view x 0 1 0 := he.trans e3
    have pos : ∀ {n : ℝ³} {q : ℝ → ℝ → ℝ → ℝ}, (∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪n, view x vp ve vg⟫ = t * q vp ve vg) → 0 < q 0 1 0 → 0 < ⟪n, e⟫ :=
      fun hn h => ev ▸ view_pos hn h
    have neg : ∀ {n : ℝ³} {q : ℝ → ℝ → ℝ → ℝ}, (∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪n, view x vp ve vg⟫ = t * q vp ve vg) → q 0 1 0 < 0 → ⟪n, e⟫ < 0 :=
      fun hn h => ev ▸ view_neg hn h
    have mb : 0 < m / b := div_pos m0 b0
    have bi : 0 < 1 / b := one_div_pos.2 b0
    refine not_tilted Wr hL he ?_ ?_ ?_ ?_ (pos Vl.u0 (by linarith)) (neg Vl.u2 (by linarith)) (pos Vl.u4 (by norm_num))
      (pos Vl.v0 (by linarith [sS.trans' s10.le, Vl.ss])) (neg Vl.v2 (by linarith)) (pos Vl.v4 (by norm_num))
    · rw [hBe, hPe]; exact mul_lt_mul_of_pos_right hB G0
    · rw [hCe, hPe]
      refine mul_lt_mul_of_pos_right ?_ G0
      rw [inv_mul_lt_iff₀ a0]; exact hC
    · rw [hPe, hQe]; exact mul_lt_mul_of_pos_right peS G0
    · rw [hPe, hEe]; exact mul_lt_mul_of_pos_right hE G0
  refine gram_contradiction (R := R) (h := h) i1 d0 b1.le m0 s10 R1 n0 an W.K W.hR eρ h0 h1 hcase u0 au sS ang' cs pp0 r2 r3 r4 unimodal ?_
  rcases test with tA | ⟨tB, H', s0', f1, f2, f3⟩
  · exact .inl tA
  · refine .inr ⟨tB, ?_⟩
    have es0 : s0' = s0 := by
      have h : (s0' - s0) * (J * d + c * i) = 0 := by linear_combination i * f1 - i * e1 - J * f2 + J * e2
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (add_pos (mul_pos J0 d0) (mul_pos c0 i0)).ne')
    have eH : H' = H := by
      have h : J * (H' - H) = 0 := by rw [es0] at f1; linear_combination f1 - e1
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left J0.ne')
    rw [es0, eH] at f3
    have h2 : 1 - c - k + J * m < J * b := by
      have h3 := mul_lt_mul_of_pos_left b1 J0
      linarith [W.km, W.Jc]
    have h4 : b * (J + c + k - 1) < c * (a - 1 + b - m) := by
      have e : c * (a - 1 + b - m) - b * (J + c + k - 1) = c * (a - 1 - (m - b * s1)) - b * (1 - J) * (R - 1) := by
        linear_combination b * eR
      linarith [W.last]
    have h5 := (part2 h2 h4 f3.le (by linarith [W.Jc])).1
    rw [← hg, eC] at h5
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm p e, real_inner_comm p g, real_inner_comm e g, pg, eg, PP, PE, EE] at h5
    have h6 : 0 ≤ a⁻¹ * a⁻¹ * (⟪g, g⟫ * (a * (u - b * S + m) - ((u - b * S + m) * (R + m - b * s1) +
        -(R * u - pp - b * R * S + b * pe + m * R - m * u) +
        -(b * pe - b * s1 * u - b * b * ee + b * (b * s1) * S + m * (b * S) - m * (b * s1))))) := by
      refine h5.trans_eq ?_
      field_simp; ring
    have h7 := scale _ (nonneg_of_mul_nonneg_right h6 (mul_pos (inv_pos.2 a0) (inv_pos.2 a0)))
    linarith

end ShortEdge

open ShortEdge in
theorem bipyramidWithShortEdgeTestLocally : BipyramidWithShortEdgeTestLocally := by
  intro x U V a b m i d f J c k s1 R a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB d0 iJ J1 es s10 n0 bb Jc km K hR last fd ma test A
  have c0 : 0 < c := by linarith
  have Wr : StoppedWall.Ring x U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  have W : SweepThroughAFace.Shape (fun j => A (x j)) (fun j => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U j))
      (fun j => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V j)) a b m i d f J c k s1 R := by
    have eR : (1 - J) * R - k = c * s1 := by
      have h : (1 - i) * ((1 - J) * R - k - c * s1) = 0 := by linear_combination (1 - J) * hR - es
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (sub_pos.2 (iJ.trans J1)).ne')
    exact
      { toRing := Wr.map A, es := es, s10 := s10, n0 := n0, bge := bb.le, Jc := Jc, km := km, K := K, hR := hR
        last := by
          have e : c * (a - 1 - (m - b * s1)) - b * (1 - J) * (R - 1) = c * (a - 1 + b - m) - b * (J + c + k - 1) := by
            linear_combination (-b) * eR
          linarith }
  exact shortEdge_isLocallyRupert W bb ma fd test

namespace ShortEdge

/-! ### An example -/

/-- The solid with `p`, `e`, `g` the unit vectors and `J = 2/5`, `c = 1`, `k = 249/500`, `i = 1/5`, `d = 2/25`, `f = 521/625`, `a = 4`, `b = 4`,
`m = 49/50`. -/
noncomputable def shortX : Fin 7 → ℝ³ :=
  ![!₂[2/5, 1, 249/500], !₂[1/5, -2/25, 521/625], !₂[1/4, -1, 49/200], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]

noncomputable def shortU : Fin 5 → ℝ³ := ![!₂[103/100, 3/25, 1], !₂[1, -29/55, 10/11], !₂[0, -49/200, -1], !₂[0, 0, -1], !₂[1, 1, -200/249]]

noncomputable def shortV : Fin 5 → ℝ³ :=
  ![!₂[1291/1450, 423/2900, 1], !₂[53/90, -547/900, 1], !₂[-1, -1/4, 0], !₂[-1, 0, 0], !₂[-249/200, 1, 1]]

theorem short_normal {t : Finset (Fin 7)} {n : ℝ³} {v : ℝ} (h : ∀ j, (j ∈ t → ⟪n, shortX j⟫ = v) ∧ (j ∉ t → ⟪n, shortX j⟫ < v)) : IsOuterNormal shortX t n :=
  fun i hi j => by
    rw [(h i).1 hi]; exact h j

/-- The solid `shortX` satisfies the first test, with `s1 = 3/25` and `R = 103/100`. -/
theorem shortEx_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun j => A (shortX j)) := by
  refine bipyramidWithShortEdgeTestLocally shortX shortU shortV 4 4 (49/50) (1/5) (2/25) (521/625) (2/5) 1 (249/500) (3/25) (103/100)
    ?u0 ?u1 ?u2 ?u3 ?u4 ?v0 ?v1 ?v2 ?v3 ?v4 ?hm ?hA ?hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (Or.inl (by norm_num)) A
  case u0 =>
    refine short_normal (v := 103/100) fun j => ?_
    fin_cases j <;> norm_num [shortX, shortU, PiLp.inner_apply, Fin.sum_univ_three]
  case u1 =>
    refine short_normal (v := 1) fun j => ?_
    fin_cases j <;> norm_num [shortX, shortU, PiLp.inner_apply, Fin.sum_univ_three]
  case u2 =>
    refine short_normal (v := 0) fun j => ?_
    fin_cases j <;> norm_num [shortX, shortU, PiLp.inner_apply, Fin.sum_univ_three]
  case u3 =>
    refine short_normal (v := 0) fun j => ?_
    fin_cases j <;> norm_num [shortX, shortU, PiLp.inner_apply, Fin.sum_univ_three]
  case u4 =>
    refine short_normal (v := 1) fun j => ?_
    fin_cases j <;> norm_num [shortX, shortU, PiLp.inner_apply, Fin.sum_univ_three]
  case v0 =>
    refine short_normal (v := 1) fun j => ?_
    fin_cases j <;> norm_num [shortX, shortV, PiLp.inner_apply, Fin.sum_univ_three]
  case v1 =>
    refine short_normal (v := 1) fun j => ?_
    fin_cases j <;> norm_num [shortX, shortV, PiLp.inner_apply, Fin.sum_univ_three]
  case v2 =>
    refine short_normal (v := 0) fun j => ?_
    fin_cases j <;> norm_num [shortX, shortV, PiLp.inner_apply, Fin.sum_univ_three]
  case v3 =>
    refine short_normal (v := 0) fun j => ?_
    fin_cases j <;> norm_num [shortX, shortV, PiLp.inner_apply, Fin.sum_univ_three]
  case v4 =>
    refine short_normal (v := 1) fun j => ?_
    fin_cases j <;> norm_num [shortX, shortV, PiLp.inner_apply, Fin.sum_univ_three]
  case hm =>
    ext l
    fin_cases l <;> norm_num [shortX]
  case hA =>
    ext l
    fin_cases l <;> norm_num [shortX]
  case hB =>
    ext l
    fin_cases l <;> norm_num [shortX]

end ShortEdge

end MinimalityExtra
