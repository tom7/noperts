module

public import MinimalityExtra.TricappedMasterRows

@[expose] public section

/-!
# The views past the walls of the pentagonal view on an edge, for a tetrahedron with three caps

The letters are those of `TricappedMasterRows`. A view has the coefficients `(-1, j, k)` on the edges from the hub to the corners. The pentagonal view
on the edge from `-v - z e` towards `m` needs `j + k - 1`, `k` and `j` in ranges where all faces have fixed signs. Here the views may be on the other side of
two of these walls, and also past the end `z` of the edge.

* `pastOutline`: the six outlines, in one lemma.
* `insertedVertex`: the cap `4` between the corners `1` and `2` in the outline is never a second peak.
* `pastEdge`: `x* = V / J < z` and the second product positive suffice. No other wall is needed.
* `thirdAutomatic`: the third product is positive on all of `[0, z]`.
* `depthAtTheEnd`, `pastEnd`: the view past the end `z`.
* `necessaryPair`: two inequalities that hold if the solid is not locally Rupert.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval
open Minimality.HubW Minimality.HubInFront Minimality.NextToAHubEdge Minimality.ViewsAlongAHubFace Minimality.FourViews

namespace Minimality.TricappedRows

variable {x : Fin 7 → ℝ³} {L : Letters} {Q A B S β T : ℝ}

/-! ### The cap between the corners 1 and 2 -/

theorem insertedBelow (S0 : Shape L) {a b f : ℝ} (a0 : a < 0) (b0 : b < 0) (f0 : 0 ≤ f) : (a + L.k * b - L.t * f) / L.om < max a b := by
  have T' := S0.ratios
  have n0 : max a b < 0 := max_lt a0 b0
  have k0 : 0 < L.k := T'.t0.trans T'.tk
  have om : L.om < 1 + L.k := by
    have h : L.tau < L.t := by
      unfold Letters.tau
      exact div_lt_self T'.t0 S0.d3
    rw [om_tau S0]; unfold Letters.K; linarith
  rw [div_lt_iff₀ S0.pos.om]
  have h1 := mul_le_mul_of_nonneg_left (le_max_right a b) k0.le
  have h2 := mul_nonneg T'.t0.le f0
  have h3 := mul_lt_mul_of_neg_left om n0
  linarith [le_max_left a b]

/-- If `M` is at the level of the hub, `2` is behind the hub and `1` is behind `3`, then the cap `4` is below `1` or below `2`. -/
theorem insertedLetters (S0 : Shape L) {a b f : ℝ} (e : a = L.s * b - L.s * L.r * f) (b0 : b < 0) (af : a < f) :
    (a + L.k * b - L.t * f) / L.om < max a b := by
  have T' := S0.ratios
  have s0 := T'.s0
  have s1 : L.s < 1 := T'.sp.trans T'.p1
  have r0 : 0 < L.r := T'.h0.trans T'.hr
  have k0 : 0 < L.k := T'.t0.trans T'.tk
  rcases le_or_gt 0 f with f0 | f0
  · refine insertedBelow S0 ?_ b0 f0
    have h1 := mul_neg_of_pos_of_neg s0 b0
    have h2 := mul_nonneg (mul_nonneg s0.le r0.le) f0
    linarith
  · have a0 : a < 0 := af.trans f0
    have bf : b < f := by
      have h1 : a < L.s * (1 - L.r) * f := by
        have h := mul_lt_mul_of_neg_right (show L.s * (1 - L.r) < 1 by
          have := mul_pos s0 r0
          linarith) f0
        linarith
      have h2 : L.s * b < L.s * f := by linarith
      exact lt_of_mul_lt_mul_left h2 s0.le
    refine lt_of_lt_of_le ?_ (le_max_left a b)
    rw [div_lt_iff₀ S0.pos.om, om_tau S0]
    have tau : L.tau < L.t := by
      unfold Letters.tau
      exact div_lt_self T'.t0 S0.d3
    have ch : L.η < L.c := by
      have h := mul_nonneg (sub_nonneg.2 s1.le) (sub_nonneg.2 T'.r1.le)
      unfold Letters.c
      linarith [T'.hr]
    have kh : L.k * L.η = L.t := T'.hk
    have h1 := mul_lt_mul_of_pos_left bf (mul_pos k0 (sub_pos.2 s1))
    have h2 := mul_neg_of_pos_of_neg (mul_pos k0 (sub_pos.2 ch)) f0
    have h3 := mul_neg_of_pos_of_neg (sub_pos.2 tau) a0
    have e1 : L.k * a = L.k * (L.s * b - L.s * L.r * f) := by rw [e]
    have e2 : L.k * L.η * f = L.t * f := by rw [kh]
    have goal : a + L.k * b - L.t * f - a * (L.K + L.tau) =
        L.k * (1 - L.s) * b - L.k * (1 - L.s) * f + L.k * (L.c - L.η) * f + (L.t - L.tau) * a := by
      unfold Letters.K Letters.c
      linear_combination (-1 : ℝ) * e1 + e2
    linarith

/- The hypotheses can be met for every shape of the case. -/
example (L : Letters) (S0 : Shape L) : (-L.s + L.k * (-1) - L.t * 0) / L.om < max (-L.s) (-1) :=
  insertedLetters S0 (by ring) (by norm_num) (neg_neg_of_pos S0.ratios.s0)

/-- The same for a view. -/
theorem insertedVertex (S0 : Shape L) {v : ℝ × ℝ × ℝ} (hM : L.dot L.uM v = 0) (hm : L.dot (0, 1, 0) v < 0) (hw : L.dot (1, 0, 0) v < L.dot vw v) :
    L.dot L.uW v / L.om < max (L.dot (1, 0, 0) v) (L.dot (0, 1, 0) v) := by
  have eM : L.dot L.uM v = L.dot (1, 0, 0) v - L.s * L.dot (0, 1, 0) v + L.s * L.r * L.dot vw v := by
    simp only [Letters.dot, Letters.uM, vw]; ring
  have eW : L.dot L.uW v = L.dot (1, 0, 0) v + L.k * L.dot (0, 1, 0) v - L.t * L.dot vw v := by
    simp only [Letters.dot, Letters.uW, vw]; ring
  rw [eW]
  exact insertedLetters S0 (by linarith) hm hw

/-! ### The outlines -/

/-- The six outlines past the walls. The view is `(-1, j, k)`. In the first case the cap `6` is in the outline, in the second case it is hidden. -/
theorem pastOutline (M : Model x L) (S0 : Shape L) {j k : ℝ} (j0 : 0 < j) (jp : j < L.p) (tk : L.t < k) (kq : k < L.q) (n0 : 0 < j + k - 1)
    (hm : L.dot (0, 1, 0) (-1, j, k) < 0)
    (top : (j < L.s ∧ 0 < L.dot L.uM (-1, j, k) ∧
        ((L.d2 * (j + k - 1) < j ∧ L.dot (1, 0, 0) (-1, j, k) < L.dot vw (-1, j, k)) ∨ j < L.d2 * (j + k - 1))) ∨
      (L.s < j ∧ L.d2 * (j + k - 1) < j ∧ 0 < L.dot vw (-1, j, k)))
    (bot : L.d3 * (j + k - 1) < k ∨ (k < L.d3 * (j + k - 1) ∧
      L.dot L.uW (-1, j, k) / L.om < max (L.dot (1, 0, 0) (-1, j, k)) (L.dot (0, 1, 0) (-1, j, k)))) :
    IsLocallyRupert (univ.image x) := by
  have P := S0.pos
  have T' := S0.ratios
  have k0 : 0 < k := T'.t0.trans tk
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame M.solid
  obtain ⟨a1, a2, a3⟩ := numbers F.T M.k1
  obtain ⟨a4, a5, a6⟩ := numbers F.T.rot.swap M.k2
  obtain ⟨a7, a8, a9⟩ := numbers F.T.rot M.k3
  obtain ⟨u, hu⟩ : ∃ u, u = U x (-1) j k := ⟨_, rfl⟩
  have z1 : -⟪e, u⟫ = 1 := by
    rw [hu]; simp only [U, inner_add_right, real_inner_smul_right, F.e1, F.e2, F.e3]; ring
  have z2 : -⟪f, u⟫ = -j := by
    rw [hu]; simp only [U, inner_add_right, real_inner_smul_right, F.f1, F.f2, F.f3]; ring
  have z3 : -⟪g, u⟫ = -k := by
    rw [hu]; simp only [U, inner_add_right, real_inner_smul_right, F.g1, F.g2, F.g3]; ring
  have u0 : u ≠ 0 := by
    intro h
    rw [h, inner_zero_right, neg_zero] at z1
    exact zero_ne_one z1
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := F.signs
  obtain ⟨m1, h1⟩ := M.solid {1, 2, 3} (by decide)
  obtain ⟨m2, h2⟩ := M.solid {0, 3, 5} (by decide)
  obtain ⟨m3, h3⟩ := M.solid {0, 2, 5} (by decide)
  obtain ⟨m4, h4⟩ := M.solid {0, 3, 6} (by decide)
  obtain ⟨m5, h5⟩ := M.solid {0, 1, 6} (by decide)
  obtain ⟨m6, h6⟩ := M.solid {0, 2, 4} (by decide)
  obtain ⟨m7, h7⟩ := M.solid {0, 1, 4} (by decide)
  obtain ⟨m9, h9⟩ := M.solid {1, 3, 6} (by decide)
  obtain ⟨m10, h10⟩ := M.solid {1, 2, 4} (by decide)
  obtain ⟨GA1, GA1p, c1⟩ := s1 _ h1
  obtain ⟨GA2, GA2p, c2⟩ := s2 _ h2
  obtain ⟨GA3, GA3p, c3⟩ := s3 _ h3
  obtain ⟨GA4, GA4p, c4⟩ := s4 _ h4
  obtain ⟨GA5, GA5p, c5⟩ := s5 _ h5
  obtain ⟨GA6, GA6p, c6⟩ := s6 _ h6
  obtain ⟨GA7, GA7p, c7⟩ := s7 _ h7
  obtain ⟨GA9, GA9p, c9⟩ := s9 _ h9
  obtain ⟨GA10, GA10p, c10⟩ := s10 _ h10
  have p1 : 0 < ⟪m1, u⟫ := by
    rw [c1, z1, z2, z3]
    exact neg_pos.2 (mul_neg_of_pos_of_neg GA1p (by linarith))
  have p2 : 0 < ⟪m2, u⟫ := by
    rw [c2, z1, z2, ← a1, ← a2]
    have h := (lt_div_iff₀ P.d1).1 jp
    exact mul_pos GA2p (by linarith)
  have p3 : 0 < ⟪m3, u⟫ := by
    rw [c3, z1, z3, ← a1, ← a3]
    have h := (lt_div_iff₀ P.d1).1 kq
    exact mul_pos GA3p (by linarith)
  have e4 : ⟪m4, u⟫ = GA4 * (L.b21 * (L.s - j)) := by
    rw [c4, z1, z2, ← a4, ← a5]
    have : L.b21 * L.s = L.d2 := mul_div_cancel₀ _ P.b21.ne'
    linear_combination (-GA4) * this
  have p5 : ⟪m5, u⟫ < 0 := by
    rw [c5, z2, z3, ← a4, ← a6]
    have h1 := mul_pos P.d2 k0
    have h2 := mul_pos S0.b230 j0
    exact mul_neg_of_pos_of_neg GA5p (by linarith)
  have p6 : ⟪m6, u⟫ < 0 := by
    rw [c6, z1, z3, ← a7, ← a8]
    have h := (div_lt_iff₀ P.b31).1 tk
    exact mul_neg_of_pos_of_neg GA6p (by linarith)
  have p7 : ⟪m7, u⟫ < 0 := by
    rw [c7, z2, z3, ← a7, ← a9]
    have h1 := mul_pos P.d3 j0
    have h2 := mul_pos P.b32 k0
    exact mul_neg_of_pos_of_neg GA7p (by linarith)
  have e9 : ⟪m9, u⟫ = GA9 * (L.d2 * (j + k - 1) - j) := by
    rw [c9]
    unfold E2
    rw [z1, z2, z3, ← a4]; ring
  have e10 : ⟪m10, u⟫ = GA10 * (L.d3 * (j + k - 1) - k) := by
    rw [c10, z1, z2, z3, ← a7]; ring
  have H2 : Side x u 2 0 := side h3 h6 p3 p6 2 0
  have lt : ∀ i l, L.h (-1) j k i < L.h (-1) j k l → ⟪x i, u⟫ < ⟪x l, u⟫ := fun i l h => by
    rw [hu, real_inner_comm, real_inner_comm (U x _ _ _) (x l)]; exact (M.lt_iff _ _ _ _ _).2 h
  have h0 : L.h (-1) j k 0 = 0 := rfl
  have v2 : ⟪x 2, u⟫ < ⟪x 0, u⟫ := lt 2 0 (by rw [h_two, h0]; exact hm)
  rcases top with ⟨js, hM, t2⟩ | ⟨sj, t2, hw⟩
  · have p4 : 0 < ⟪m4, u⟫ := by
      rw [e4]; exact mul_pos GA4p (mul_pos P.b21 (sub_pos.2 js))
    have H1 : Side x u 0 6 := side h4 h5 p4 p5 0 6
    have v0 : ⟪x 0, u⟫ < ⟪x 6, u⟫ := lt 0 6 (by rw [h_six P, h0]; exact div_pos hM P.mu)
    rcases t2 with ⟨t2, lw⟩ | t2
    · have p9 : ⟪m9, u⟫ < 0 := by
        rw [e9]; exact mul_neg_of_pos_of_neg GA9p (sub_neg.2 t2)
      have H3 : Side x u 6 3 := side h4 h9 p4 p9 6 3
      have H4 : Side x u 3 1 := side h1 h9 p1 p9 3 1
      have v1 : ⟪x 1, u⟫ < ⟪x 3, u⟫ := lt 1 3 (by rw [h_one, h_three]; exact lw)
      rcases bot with t3 | ⟨t3, hW⟩
      · have p10 : ⟪m10, u⟫ < 0 := by
          rw [e10]; exact mul_neg_of_pos_of_neg GA10p (sub_neg.2 t3)
        have H5 : Side x u 1 2 := side h1 h10 p1 p10 1 2
        have O : HasOutline x u ![0, 6, 3, 1, 2] := ⟨u0, fun i => by fin_cases i; exacts [H1, H3, H4, H5, H2]⟩
        refine LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) (by decide) O 1 fun l l1 l2 => ?_
        fin_cases l
        exacts [Or.inr v0, absurd rfl l1, absurd rfl l2, Or.inl v1, Or.inr v2]
      · have p10 : 0 < ⟪m10, u⟫ := by
          rw [e10]; exact mul_pos GA10p (sub_pos.2 t3)
        have H5 : Side x u 1 4 := side h10 h7 p10 p7 1 4
        have H6 : Side x u 4 2 := side h10 h6 p10 p6 4 2
        have v4 : ⟪x 4, u⟫ < ⟪x 1, u⟫ ∨ ⟪x 4, u⟫ < ⟪x 2, u⟫ := by
          rcases lt_max_iff.1 hW with h | h
          · exact Or.inl (lt 4 1 (by rw [h_four P, h_one]; exact h))
          · exact Or.inr (lt 4 2 (by rw [h_four P, h_two]; exact h))
        have O : HasOutline x u ![0, 6, 3, 1, 4, 2] := ⟨u0, fun i => by fin_cases i; exacts [H1, H3, H4, H5, H6, H2]⟩
        refine LeverPentagon.locallyRupert_of_outline (k := 5) (by norm_num) (by decide) O 1 fun l l1 l2 => ?_
        fin_cases l
        exacts [Or.inr v0, absurd rfl l1, absurd rfl l2, Or.inl v1, v4, Or.inr v2]
    · have p9 : 0 < ⟪m9, u⟫ := by
        rw [e9]; exact mul_pos GA9p (sub_pos.2 t2)
      have H3 : Side x u 6 1 := side h9 h5 p9 p5 6 1
      rcases bot with t3 | ⟨t3, hW⟩
      · have p10 : ⟪m10, u⟫ < 0 := by
          rw [e10]; exact mul_neg_of_pos_of_neg GA10p (sub_neg.2 t3)
        have H5 : Side x u 1 2 := side h1 h10 p1 p10 1 2
        have O : HasOutline x u ![0, 6, 1, 2] := ⟨u0, fun i => by fin_cases i; exacts [H1, H3, H5, H2]⟩
        refine LeverPentagon.locallyRupert_of_outline (k := 3) (by norm_num) (by decide) O 1 fun l l1 l2 => ?_
        fin_cases l
        exacts [Or.inr v0, absurd rfl l1, absurd rfl l2, Or.inr v2]
      · have p10 : 0 < ⟪m10, u⟫ := by
          rw [e10]; exact mul_pos GA10p (sub_pos.2 t3)
        have H5 : Side x u 1 4 := side h10 h7 p10 p7 1 4
        have H6 : Side x u 4 2 := side h10 h6 p10 p6 4 2
        have v4 : ⟪x 4, u⟫ < ⟪x 1, u⟫ ∨ ⟪x 4, u⟫ < ⟪x 2, u⟫ := by
          rcases lt_max_iff.1 hW with h | h
          · exact Or.inl (lt 4 1 (by rw [h_four P, h_one]; exact h))
          · exact Or.inr (lt 4 2 (by rw [h_four P, h_two]; exact h))
        have O : HasOutline x u ![0, 6, 1, 4, 2] := ⟨u0, fun i => by fin_cases i; exacts [H1, H3, H5, H6, H2]⟩
        refine LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) (by decide) O 1 fun l l1 l2 => ?_
        fin_cases l
        exacts [Or.inr v0, absurd rfl l1, absurd rfl l2, v4, Or.inr v2]
  · have p4 : ⟪m4, u⟫ < 0 := by
      rw [e4]; exact mul_neg_of_pos_of_neg GA4p (mul_neg_of_pos_of_neg P.b21 (sub_neg.2 sj))
    have p9 : ⟪m9, u⟫ < 0 := by
      rw [e9]; exact mul_neg_of_pos_of_neg GA9p (sub_neg.2 t2)
    have H1 : Side x u 0 3 := side h2 h4 p2 p4 0 3
    have H3 : Side x u 3 1 := side h1 h9 p1 p9 3 1
    have v0 : ⟪x 0, u⟫ < ⟪x 3, u⟫ := lt 0 3 (by rw [h_three, h0]; exact hw)
    rcases bot with t3 | ⟨t3, hW⟩
    · have p10 : ⟪m10, u⟫ < 0 := by
        rw [e10]; exact mul_neg_of_pos_of_neg GA10p (sub_neg.2 t3)
      have H5 : Side x u 1 2 := side h1 h10 p1 p10 1 2
      have O : HasOutline x u ![0, 3, 1, 2] := ⟨u0, fun i => by fin_cases i; exacts [H1, H3, H5, H2]⟩
      refine LeverPentagon.locallyRupert_of_outline (k := 3) (by norm_num) (by decide) O 1 fun l l1 l2 => ?_
      fin_cases l
      exacts [Or.inr v0, absurd rfl l1, absurd rfl l2, Or.inr v2]
    · have p10 : 0 < ⟪m10, u⟫ := by
        rw [e10]; exact mul_pos GA10p (sub_pos.2 t3)
      have H5 : Side x u 1 4 := side h10 h7 p10 p7 1 4
      have H6 : Side x u 4 2 := side h10 h6 p10 p6 4 2
      have v4 : ⟪x 4, u⟫ < ⟪x 1, u⟫ ∨ ⟪x 4, u⟫ < ⟪x 2, u⟫ := by
        rcases lt_max_iff.1 hW with h | h
        · exact Or.inl (lt 4 1 (by rw [h_four P, h_one]; exact h))
        · exact Or.inr (lt 4 2 (by rw [h_four P, h_two]; exact h))
      have O : HasOutline x u ![0, 3, 1, 4, 2] := ⟨u0, fun i => by fin_cases i; exacts [H1, H3, H5, H6, H2]⟩
      refine LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) (by decide) O 1 fun l l1 l2 => ?_
      fin_cases l
      exacts [Or.inr v0, absurd rfl l1, absurd rfl l2, v4, Or.inr v2]

/-! ### The products in the letters -/

/-- The view `(-1, 1 - q + y, q)` is `-v - z e + y m`. -/
theorem view_mv (L : Letters) (y : ℝ) : ((-1 : ℝ), 1 - L.q + y, L.q) = mv L (-1) (y - L.zet) y := by
  unfold mv Letters.zet; refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring

theorem view_M (F : Flat L Q (A - S ^ 2) (B - S * β) (T - β ^ 2) (L.s - S) β) (y : ℝ) : L.dot L.uM (-1, 1 - L.q + y, L.q)
    = Q * (y * (B + L.c * T - (S + L.c * β)) - (A + L.c * B - L.zet * (S + L.c * β))) := by
  rw [view_mv, mv_uM, dot_mv F]; ring

theorem view_m (F : Flat L Q (A - S ^ 2) (B - S * β) (T - β ^ 2) (L.s - S) β) (y : ℝ) : L.dot (0, 1, 0) (-1, 1 - L.q + y, L.q)
    = -(Q * (B - S + L.zet * (1 - β) - y * (1 - 2 * β + T))) := by
  rw [view_mv, mv_m, dot_mv F]; ring

theorem view_wl (F : Flat L Q (A - S ^ 2) (B - S * β) (T - β ^ 2) (L.s - S) β) (y : ℝ) :
    L.dot vw (-1, 1 - L.q + y, L.q) - L.dot (1, 0, 0) (-1, 1 - L.q + y, L.q)
      = Q * (A + L.zet * L.s - (L.zet + L.s) * S - y * (B - S + L.s * (1 - β))) := by
  rw [view_mv, mv_w, mv_l, dot_mv F, dot_mv F]; ring

theorem view_w (F : Flat L Q (A - S ^ 2) (B - S * β) (T - β ^ 2) (L.s - S) β) :
    L.dot vw (-1, 1 - L.q + L.zet, L.q) = Q * (L.zet * T - B) := by
  rw [view_mv, mv_w, dot_mv F]; ring

/-! ### The third product -/

/-- The corner `3` is behind the corner `1` on the whole edge. -/
theorem thirdAutomatic (S0 : Shape L) (F : Flat L Q (A - S ^ 2) (B - S * β) (T - β ^ 2) (L.s - S) β) (H : MasterRows L A B S β T)
    {y : ℝ} (y0 : 0 ≤ y) (yz : y ≤ L.zet) : 0 < A + L.zet * L.s - (L.zet + L.s) * S - y * (B - S + L.s * (1 - β)) := by
  have T' := S0.ratios
  have s0 := T'.s0
  have s1 : L.s < 1 := T'.sp.trans T'.p1
  have d0 : 0 < L.gap := sub_pos.2 T'.sp
  have z0 : 0 < L.zet := T'.EU.1
  have zS : 0 < L.zet - S := by
    unfold Letters.zet
    linarith [H.S1, T'.tq]
  have sS : 0 < L.s - S := by linarith [H.Sβ, H.β0]
  have N0 : 0 < A + L.zet * L.s - (L.zet + L.s) * S := by
    have e : A + L.zet * L.s - (L.zet + L.s) * S = (A - S ^ 2) + (L.s - S) * (L.zet - S) := by ring
    rw [e]; exact add_pos F.A0 (mul_pos sS zS)
  have Nz : 0 < A + L.zet * L.s - (L.zet + L.s) * S - L.zet * (B - S + L.s * (1 - β)) := by
    have eE : L.E = L.zet + L.gap := by unfold Letters.E Letters.zet Letters.gap; ring
    have e : A + L.zet * L.s - (L.zet + L.s) * S - L.zet * (B - S + L.s * (1 - β))
        = (A + L.gap * S - L.E * B) + L.gap * B + L.gap * (L.s - S - L.s * β) + L.s * (L.E * β - S - L.gap) := by
      rw [eE]; ring
    have h1 := (boundX S0 H).1
    have h2 := mul_nonneg d0.le H.B0
    have h3 : 0 < L.s - S - L.s * β := by
      have := mul_nonneg H.β0.le (sub_nonneg.2 s1.le)
      linarith [H.Sβ]
    have h4 := mul_pos d0 h3
    have h5 := mul_nonneg s0.le H.j0
    rw [e]; linarith
  have key : L.zet * (A + L.zet * L.s - (L.zet + L.s) * S - y * (B - S + L.s * (1 - β)))
      = (L.zet - y) * (A + L.zet * L.s - (L.zet + L.s) * S)
        + y * (A + L.zet * L.s - (L.zet + L.s) * S - L.zet * (B - S + L.s * (1 - β))) := by ring
  refine pos_of_mul_pos_right (a := L.zet) ?_ z0.le
  rw [key]
  rcases y0.eq_or_lt with h | h
  · rw [← h, zero_mul, add_zero, sub_zero]; exact mul_pos z0 N0
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 yz) N0.le) (mul_pos h Nz)

/-! ### Past the walls on the edge -/

/-- With `J > 0`, `x* = V / J < z` and the second product positive at `x*`, the solid is locally Rupert. -/
theorem pastEdge (M : Model x L) (S0 : Shape L) (F : Flat L Q (A - S ^ 2) (B - S * β) (T - β ^ 2) (L.s - S) β) (H : MasterRows L A B S β T)
    (J0 : 0 < B + L.c * T - (S + L.c * β)) {y : ℝ} (ey : y = (A + L.c * B - L.zet * (S + L.c * β)) / (B + L.c * T - (S + L.c * β)))
    (yz : y < L.zet) (l2 : 0 < B - S + L.zet * (1 - β) - y * (1 - 2 * β + T)) : IsLocallyRupert (univ.image x) := by
  have P := S0.pos
  have T' := S0.ratios
  have Q0 := F.Q0
  have q1 := T'.q1
  have tq := T'.tq
  have s1 : L.s < 1 := T'.sp.trans T'.p1
  have G0 := (boundG S0 H).1
  have y0 : 0 ≤ y := by rw [ey]; exact div_nonneg H.V0 J0.le
  have eV : y * (B + L.c * T - (S + L.c * β)) = A + L.c * B - L.zet * (S + L.c * β) := by rw [ey, div_mul_cancel₀ _ J0.ne']
  -- the second wall is crossed only where the two sides are equal
  have tie : (L.d2 - 1) * y ≤ 1 - L.q := by
    have h1 := mul_le_mul_of_nonneg_left H.V1 (sub_nonneg.2 S0.d2)
    have h2 := mul_le_mul_of_nonneg_left (boundJ S0 H).1 (sub_nonneg.2 q1.le)
    refine le_of_mul_le_mul_right ?_ J0
    rw [mul_assoc, eV]; linarith
  have ys : 1 - L.q + y < L.s := by
    have : L.zet = L.s + L.q - 1 := rfl
    linarith
  -- the view at the limit
  have M0 : L.dot L.uM (-1, 1 - L.q + y, L.q) = 0 := by rw [view_M F, eV]; ring
  have m0 : L.dot (0, 1, 0) (-1, 1 - L.q + y, L.q) < 0 := by rw [view_m F]; exact neg_neg_of_pos (mul_pos Q0 l2)
  have w0 : L.dot (1, 0, 0) (-1, 1 - L.q + y, L.q) < L.dot vw (-1, 1 - L.q + y, L.q) := by
    have h := mul_pos Q0 (thirdAutomatic S0 F H y0 yz.le)
    rw [← view_wl F] at h; linarith
  have W0 := insertedVertex S0 M0 m0 w0
  -- the perturbed view
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ × ℝ × ℝ, v = fun ε => (-1, 1 - L.q + y + ε, L.q - ε ^ 2) := ⟨_, rfl⟩
  have v0 : v 0 = (-1, 1 - L.q + y, L.q) := by
    rw [hv]; refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have cv : ∀ f : ℝ × ℝ × ℝ, Continuous fun ε => L.dot f (v ε) := fun f => by
    rw [hv]; unfold Letters.dot; fun_prop
  have eM : ∀ ε, L.dot L.uM (v ε)
      = Q * (ε * ((B + L.c * T - (S + L.c * β)) - ε * ((S + L.c * β) + (B + L.c * T - (S + L.c * β))))) := by
    intro ε
    have e : L.dot L.uM (v ε) = L.dot L.uM (-1, 1 - L.q + y, L.q) + ε * L.dot L.uM (0, 1, 0) - ε ^ 2 * L.dot L.uM vw := by
      rw [hv]; simp only [Letters.dot, vw]; ring
    rw [e, M0, mv_uM, mv_m, mv_w, dot_mv F, dot_mv F]; ring
  have E1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 - ε := eventually_right (g := fun ε => 1 - ε) (by fun_prop) (by norm_num)
  have E2' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < L.s - (1 - L.q + y) - ε :=
    eventually_right (g := fun ε => L.s - (1 - L.q + y) - ε) (by fun_prop) (by simpa using ys)
  have E3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < L.q - L.t - ε ^ 2 :=
    eventually_right (g := fun ε => L.q - L.t - ε ^ 2) (by fun_prop) (by simpa using tq)
  have E4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -L.dot (0, 1, 0) (v ε) :=
    eventually_right (g := fun ε => -L.dot (0, 1, 0) (v ε)) (cv _).neg (by rw [v0]; exact neg_pos.2 m0)
  have E5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < L.dot vw (v ε) - L.dot (1, 0, 0) (v ε) :=
    eventually_right (g := fun ε => L.dot vw (v ε) - L.dot (1, 0, 0) (v ε)) ((cv _).sub (cv _)) (by rw [v0]; exact sub_pos.2 w0)
  have E6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < max (L.dot (1, 0, 0) (v ε)) (L.dot (0, 1, 0) (v ε)) - L.dot L.uW (v ε) / L.om :=
    eventually_right (g := fun ε => max (L.dot (1, 0, 0) (v ε)) (L.dot (0, 1, 0) (v ε)) - L.dot L.uW (v ε) / L.om)
      (((cv _).max (cv _)).sub ((cv _).div_const _)) (by rw [v0]; exact sub_pos.2 W0)
  have E7 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (B + L.c * T - (S + L.c * β)) - ε * ((S + L.c * β) + (B + L.c * T - (S + L.c * β))) :=
    eventually_right (g := fun ε => (B + L.c * T - (S + L.c * β)) - ε * ((S + L.c * β) + (B + L.c * T - (S + L.c * β))))
      (by fun_prop) (by simpa using J0)
  have Et2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L.d2 * ((1 - L.q + y + ε) + (L.q - ε ^ 2) - 1) < 1 - L.q + y + ε ∨
      1 - L.q + y + ε < L.d2 * ((1 - L.q + y + ε) + (L.q - ε ^ 2) - 1) := by
    rcases tie.lt_or_eq with h | h
    · have E : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (1 - L.q + y + ε) - L.d2 * ((1 - L.q + y + ε) + (L.q - ε ^ 2) - 1) :=
        eventually_right (g := fun ε => (1 - L.q + y + ε) - L.d2 * ((1 - L.q + y + ε) + (L.q - ε ^ 2) - 1)) (by fun_prop)
          (by ring_nf; nlinarith only [h])
      exact E.mono fun ε k => Or.inl (sub_pos.1 k)
    · have d21 : 0 < L.d2 - 1 := by
        refine (sub_nonneg.2 S0.d2).lt_of_ne fun e => ?_
        rw [← e, zero_mul] at h
        linarith
      have E : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (L.d2 - 1) - L.d2 * ε :=
        eventually_right (g := fun ε => (L.d2 - 1) - L.d2 * ε) (by fun_prop) (by simpa using d21)
      refine (E.and self_mem_nhdsWithin).mono fun ε ⟨k, e0⟩ => Or.inr ?_
      have := mul_pos (show 0 < ε from e0) k
      have e : L.d2 * ((1 - L.q + y + ε) + (L.q - ε ^ 2) - 1) - (1 - L.q + y + ε) = ε * ((L.d2 - 1) - L.d2 * ε) := by
        linear_combination h
      linarith
  have Et3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L.d3 * ((1 - L.q + y + ε) + (L.q - ε ^ 2) - 1) < L.q - ε ^ 2 ∨
      L.q - ε ^ 2 < L.d3 * ((1 - L.q + y + ε) + (L.q - ε ^ 2) - 1) := by
    rcases lt_or_ge (L.d3 * y) L.q with h | h
    · have E : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (L.q - ε ^ 2) - L.d3 * ((1 - L.q + y + ε) + (L.q - ε ^ 2) - 1) :=
        eventually_right (g := fun ε => (L.q - ε ^ 2) - L.d3 * ((1 - L.q + y + ε) + (L.q - ε ^ 2) - 1)) (by fun_prop)
          (by ring_nf; nlinarith only [h])
      exact E.mono fun ε k => Or.inl (sub_pos.1 k)
    · have E : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < L.d3 - (L.d3 - 1) * ε :=
        eventually_right (g := fun ε => L.d3 - (L.d3 - 1) * ε) (by fun_prop) (by simpa using P.d3)
      refine (E.and self_mem_nhdsWithin).mono fun ε ⟨k, e0⟩ => Or.inr ?_
      have := mul_pos (show 0 < ε from e0) k
      have e : L.d3 * ((1 - L.q + y + ε) + (L.q - ε ^ 2) - 1) - (L.q - ε ^ 2) = (L.d3 * y - L.q) + ε * (L.d3 - (L.d3 - 1) * ε) := by
        ring
      linarith
  obtain ⟨ε, ⟨k1, k2, k3, k4, k5, k6, k7, t2, t3⟩, ε0⟩ :=
    ((E1.and (E2'.and (E3.and (E4.and (E5.and (E6.and (E7.and (Et2.and Et3)))))))).and self_mem_nhdsWithin).exists
  replace ε0 : 0 < ε := ε0
  have e2 : ε ^ 2 < ε := by
    have := mul_lt_mul_of_pos_left (show ε < 1 by linarith) ε0
    rw [sq]; linarith
  have ev : v ε = (-1, 1 - L.q + y + ε, L.q - ε ^ 2) := by rw [hv]
  rw [ev] at k4 k5 k6
  have MM : 0 < L.dot L.uM (-1, 1 - L.q + y + ε, L.q - ε ^ 2) := by
    rw [← ev, eM]; exact mul_pos Q0 (mul_pos ε0 k7)
  have sp := T'.sp
  refine pastOutline M S0 (j := 1 - L.q + y + ε) (k := L.q - ε ^ 2) (by linarith) (by linarith) (by linarith)
    (by linarith [pow_pos ε0 2]) (by linarith) (neg_pos.1 k4) (Or.inl ⟨by linarith, MM, ?_⟩) ?_
  · exact t2.imp_left fun h => ⟨h, sub_pos.1 k5⟩
  · exact t3.imp_right fun h => ⟨h, sub_pos.1 k6⟩

/-! ### The end of the edge -/

/-- At the end `z` of the edge the corner `3` is strictly behind the hub. -/
theorem depthAtTheEnd (M : Model x L) (S0 : Shape L) (h1q : 1 - L.q < L.dlt) (F : Flat L Q (A - S ^ 2) (B - S * β) (T - β ^ 2) (L.s - S) β)
    (H : MasterRows L A B S β T) : 0 < L.zet * T - B := by
  have T' := S0.ratios
  have δ0 := dlt_pos S0
  have z0 : 0 < L.zet := T'.EU.1
  have d0 : 0 < L.gap := sub_pos.2 T'.sp
  have E0 : 0 < L.E := T'.EU.1.trans T'.EU.2.1
  have eE : L.E = L.zet + L.gap := by unfold Letters.E Letters.zet Letters.gap; ring
  have X0 := (boundX S0 H).1
  have j0 := H.j0
  by_contra hc
  have Bz : L.zet * T ≤ B := by linarith
  -- `Z = E T - B - d β` is not negative
  have Z0 : 0 ≤ L.E * T - B - L.gap * β := by
    have h1 := mul_nonneg (show 0 ≤ L.s + L.d2 * L.dlt by
      have := mul_nonneg (zero_le_one.trans S0.d2) δ0.le
      linarith [T'.s0]) j0
    have h2 : L.dlt * 0 ≤ L.dlt * (L.E * T - B - L.gap * β) := by linarith [H.L0]
    exact le_of_mul_le_mul_left h2 δ0
  have Tβ : β ≤ T := by
    have h : 0 ≤ L.gap * (T - β) := by
      have e : L.E * T = L.zet * T + L.gap * T := by rw [eE]; ring
      linarith
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h d0)
  -- the comparison at `n = δ`
  have R := H.row3 L.dlt le_rfl h1q (dlt_le S0)
  have key : (A + L.gap * S - L.E * B) + (L.E + 2 * L.dlt) * B + L.dlt ^ 2 * T + (L.zet + L.dlt) * (L.E * β - S - L.gap)
      ≤ ((L.zet + L.dlt) ^ 2 + L.zet * L.gap) * β := by
    rw [eE]
    rw [← sub_nonneg] at R ⊢
    refine R.trans_eq ?_
    ring
  have C0 : 0 < (L.zet + L.dlt) ^ 2 + L.zet * L.gap := add_pos (pow_pos (add_pos z0 δ0) 2) (mul_pos z0 d0)
  have low : ((L.zet + L.dlt) ^ 2 + L.zet * L.gap) * T ≤ (L.E + 2 * L.dlt) * B + L.dlt ^ 2 * T := by
    have h := mul_le_mul_of_nonneg_left Bz (show 0 ≤ L.E + 2 * L.dlt by linarith)
    have e : ((L.zet + L.dlt) ^ 2 + L.zet * L.gap) * T = (L.E + 2 * L.dlt) * (L.zet * T) + L.dlt ^ 2 * T := by rw [eE]; ring
    linarith
  have j1 := mul_nonneg (add_pos z0 δ0).le j0
  have Tle : T ≤ β := le_of_mul_le_mul_left (show ((L.zet + L.dlt) ^ 2 + L.zet * L.gap) * T
    ≤ ((L.zet + L.dlt) ^ 2 + L.zet * L.gap) * β by linarith) C0
  have eT : T = β := le_antisymm Tle Tβ
  rw [eT] at key low Z0 Bz
  have X00 : A + L.gap * S - L.E * B = 0 := by linarith
  have j00 : L.E * β - S - L.gap = 0 := by
    have h : (L.zet + L.dlt) * (L.E * β - S - L.gap) ≤ (L.zet + L.dlt) * 0 := by linarith
    exact le_antisymm (le_of_mul_le_mul_left h (add_pos z0 δ0)) j0
  have eB : B = L.zet * β := by
    refine le_antisymm ?_ Bz
    have e : L.E * β = L.zet * β + L.gap * β := by rw [eE]; ring
    linarith
  -- then the cap `5` has length zero
  have eS : S = L.E * β - L.gap := by linear_combination -j00
  have eA : A = L.E * B - L.gap * S := by linear_combination X00
  have zero : L.dot L.uL L.uL = 0 := by
    rw [mv_uL, dot_mv F, eT, eA, eS, eB, eE]; ring
  have pos : 0 < L.dot L.uL L.uL := by
    have h := M.gram (-1) L.p L.q (fun h => by norm_num at h)
    refine h.trans_eq ?_
    simp only [Letters.dot, Letters.uL]; ring
  exact pos.ne' zero

/-- With `V ≥ z J` and the second product positive at `z`, the solid is locally Rupert. -/
theorem pastEnd (M : Model x L) (S0 : Shape L) (h1q : 1 - L.q < L.dlt) (F : Flat L Q (A - S ^ 2) (B - S * β) (T - β ^ 2) (L.s - S) β)
    (H : MasterRows L A B S β T) (VJ : L.zet * (B + L.c * T - (S + L.c * β)) ≤ A + L.c * B - L.zet * (S + L.c * β))
    (l2 : 0 < B - S + L.zet * (β - T)) : IsLocallyRupert (univ.image x) := by
  have P := S0.pos
  have T' := S0.ratios
  have Q0 := F.Q0
  have tq := T'.tq
  have q1 := T'.q1
  have s0 := T'.s0
  have sp := T'.sp
  have z0 : 0 < L.zet := T'.EU.1
  have ez : L.zet = L.s + L.q - 1 := rfl
  have G0 := (boundG S0 H).1
  -- the second wall is behind
  have d2z : L.d2 * L.zet ≤ L.s := by
    have h1 := mul_le_mul_of_nonneg_left (boundJ S0 H).1 z0.le
    have h : ((L.d2 - 1) * L.zet) * (S + L.c * β) ≤ (1 - L.q) * (S + L.c * β) := by
      have := H.V1
      linarith
    have := le_of_mul_le_mul_right h G0
    linarith
  have m0 : L.dot (0, 1, 0) (-1, 1 - L.q + L.zet, L.q) < 0 := by
    rw [view_m F]; exact neg_neg_of_pos (mul_pos Q0 (by linarith))
  have w0 : 0 < L.dot vw (-1, 1 - L.q + L.zet, L.q) := by
    rw [view_w F]; exact mul_pos Q0 (depthAtTheEnd M S0 h1q F H)
  have M0 : L.dot L.uM (-1, 1 - L.q + L.zet, L.q) ≤ 0 := by
    rw [view_M F]; exact mul_nonpos_of_nonneg_of_nonpos Q0.le (by linarith)
  have a0 : L.dot (1, 0, 0) (-1, 1 - L.q + L.zet, L.q) < 0 := by
    have e : ∀ v : ℝ × ℝ × ℝ, L.dot L.uM v = L.dot (1, 0, 0) v - L.s * L.dot (0, 1, 0) v + L.s * L.r * L.dot vw v := by
      intro v; simp only [Letters.dot, Letters.uM, vw]; ring
    have h1 := mul_neg_of_pos_of_neg s0 m0
    have h2 := mul_pos (mul_pos s0 (T'.h0.trans T'.hr)) w0
    linarith [e (-1, 1 - L.q + L.zet, L.q)]
  have W0 : L.dot L.uW (-1, 1 - L.q + L.zet, L.q) / L.om
      < max (L.dot (1, 0, 0) (-1, 1 - L.q + L.zet, L.q)) (L.dot (0, 1, 0) (-1, 1 - L.q + L.zet, L.q)) := by
    have e : ∀ v : ℝ × ℝ × ℝ, L.dot L.uW v = L.dot (1, 0, 0) v + L.k * L.dot (0, 1, 0) v - L.t * L.dot vw v := by
      intro v; simp only [Letters.dot, Letters.uW, vw]; ring
    rw [e]; exact insertedBelow S0 a0 m0 w0.le
  -- the perturbed view
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ × ℝ × ℝ, v = fun ε => (-1, L.s + ε, L.q - ε) := ⟨_, rfl⟩
  have v0 : v 0 = (-1, 1 - L.q + L.zet, L.q) := by
    rw [hv, ez]; refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have cv : ∀ f : ℝ × ℝ × ℝ, Continuous fun ε => L.dot f (v ε) := fun f => by
    rw [hv]; unfold Letters.dot; fun_prop
  have E2' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < L.p - L.s - ε :=
    eventually_right (g := fun ε => L.p - L.s - ε) (by fun_prop) (by simpa using sp)
  have E3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < L.q - L.t - ε :=
    eventually_right (g := fun ε => L.q - L.t - ε) (by fun_prop) (by simpa using tq)
  have E4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -L.dot (0, 1, 0) (v ε) :=
    eventually_right (g := fun ε => -L.dot (0, 1, 0) (v ε)) (cv _).neg (by rw [v0]; exact neg_pos.2 m0)
  have E5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < L.dot vw (v ε) :=
    eventually_right (g := fun ε => L.dot vw (v ε)) (cv _) (by rw [v0]; exact w0)
  have E6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < max (L.dot (1, 0, 0) (v ε)) (L.dot (0, 1, 0) (v ε)) - L.dot L.uW (v ε) / L.om :=
    eventually_right (g := fun ε => max (L.dot (1, 0, 0) (v ε)) (L.dot (0, 1, 0) (v ε)) - L.dot L.uW (v ε) / L.om)
      (((cv _).max (cv _)).sub ((cv _).div_const _)) (by rw [v0]; exact sub_pos.2 W0)
  have Et3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L.d3 * ((L.s + ε) + (L.q - ε) - 1) < L.q - ε ∨ L.q - ε < L.d3 * ((L.s + ε) + (L.q - ε) - 1) := by
    have e : ∀ ε : ℝ, L.d3 * ((L.s + ε) + (L.q - ε) - 1) = L.d3 * L.zet := fun ε => by rw [ez]; ring
    rcases lt_or_ge (L.d3 * L.zet) L.q with h | h
    · have E : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < L.q - L.d3 * L.zet - ε :=
        eventually_right (g := fun ε => L.q - L.d3 * L.zet - ε) (by fun_prop) (by simpa using h)
      exact E.mono fun ε k => Or.inl (by rw [e]; linarith)
    · exact eventually_mem_nhdsWithin.mono fun ε (e0 : 0 < ε) => Or.inr (by rw [e]; linarith)
  obtain ⟨ε, ⟨k2, k3, k4, k5, k6, t3⟩, ε0⟩ := ((E2'.and (E3.and (E4.and (E5.and (E6.and Et3))))).and self_mem_nhdsWithin).exists
  replace ε0 : 0 < ε := ε0
  have ev : v ε = (-1, L.s + ε, L.q - ε) := by rw [hv]
  rw [ev] at k4 k5 k6
  have en : (L.s + ε) + (L.q - ε) - 1 = L.zet := by rw [ez]; ring
  refine pastOutline M S0 (j := L.s + ε) (k := L.q - ε) (by linarith) (by linarith) (by linarith) (by linarith)
    (by rw [en]; exact z0) (neg_pos.1 k4) (Or.inr ⟨by linarith, by rw [en]; linarith, k5⟩) ?_
  exact t3.imp_right fun h => ⟨h, sub_pos.1 k6⟩

/-! ### The necessary pair -/

/-- If the solid is not locally Rupert, then `C₂ ≤ z m₂` and `J C₂ ≤ V m₂`. -/
theorem necessaryPair (M : Model x L) (S0 : Shape L) (h1q : 1 - L.q < L.dlt) (F : Flat L Q (A - S ^ 2) (B - S * β) (T - β ^ 2) (L.s - S) β)
    (H : MasterRows L A B S β T) (hN : ¬ IsLocallyRupert (univ.image x)) :
    B - S + L.zet * (1 - β) - L.zet * (1 - 2 * β + T) ≤ 0 ∧
      (B + L.c * T - (S + L.c * β)) * (B - S + L.zet * (1 - β)) - (A + L.c * B - L.zet * (S + L.c * β)) * (1 - 2 * β + T) ≤ 0 := by
  obtain ⟨J, hJ⟩ : ∃ J, J = B + L.c * T - (S + L.c * β) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = A + L.c * B - L.zet * (S + L.c * β) := ⟨_, rfl⟩
  have J0 : 0 ≤ J := hJ ▸ (boundJ S0 H).2
  have V0 : 0 ≤ V := hV ▸ H.V0
  have m2 : 0 < 1 - 2 * β + T := by
    have e : 1 - 2 * β + T = (T - β ^ 2) + (1 - β) ^ 2 := by ring
    rw [e]; exact add_pos_of_pos_of_nonneg (sub_pos.2 H.TG) (sq_nonneg _)
  rw [← hJ, ← hV]
  rcases lt_or_ge V (L.zet * J) with h | h
  · have Jp : 0 < J := by
      refine J0.lt_of_ne fun e => ?_
      rw [← e, mul_zero] at h
      linarith
    have yz : V / J < L.zet := (div_lt_iff₀ Jp).2 h
    have l2 : B - S + L.zet * (1 - β) - V / J * (1 - 2 * β + T) ≤ 0 :=
      not_lt.1 fun k => hN (pastEdge M S0 F H (hJ ▸ Jp) (y := V / J) (by rw [hV, hJ]) yz k)
    have h1 := mul_le_mul_of_nonneg_right yz.le m2.le
    have h2 := mul_nonpos_of_nonneg_of_nonpos Jp.le l2
    have e : J * (V / J) = V := mul_div_cancel₀ _ Jp.ne'
    have e2 : J * (B - S + L.zet * (1 - β) - V / J * (1 - 2 * β + T)) = J * (B - S + L.zet * (1 - β)) - V * (1 - 2 * β + T) := by
      linear_combination (-(1 - 2 * β + T)) * e
    exact ⟨by linarith, by linarith⟩
  · have l2 : B - S + L.zet * (β - T) ≤ 0 :=
      not_lt.1 fun k => hN (pastEnd M S0 h1q F H (by rw [← hJ, ← hV]; exact h) k)
    have h1 : B - S + L.zet * (1 - β) - L.zet * (1 - 2 * β + T) ≤ 0 := by linarith
    have h2 := mul_le_mul_of_nonneg_left (show B - S + L.zet * (1 - β) ≤ L.zet * (1 - 2 * β + T) by linarith) J0
    have h3 := mul_le_mul_of_nonneg_right h m2.le
    exact ⟨h1, by linarith⟩

end Minimality.TricappedRows
