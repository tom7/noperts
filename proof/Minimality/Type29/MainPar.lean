module

public import Minimality.Type29.MainWalls
public import Minimality.Type29.G10Core

/-!
# Type 29: the normal form of the main side

`MainPar N P`: the letters and the numbers of a nopert on the main side, in terms of the parameters `P` of the normal form (`G10.Par`).
There are no denominators: `a = D (1 + l)`, `h = l D`, `e = g f`, `c = g - 1 + k`, `b = 1 - δ - D f`, `s = 1 + σ`, `r = σ l`, `t = J + σ f`, and `X = l F - f Y`.
From here on the main side is a system of inequalities between real numbers (`MainPar.rows`, `MainPar.hyp`).
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H29 Minimality.H29.QuadView Minimality.H29.Edge34

namespace Minimality.H29

variable {x : Fin 7 → ℝ³} {N : NF29 x} {a b h c e k s t : ℝ} {P : G10.Par}

/-- The main side in the parameters `P`. -/
def MainPar (N : NF29 x) (P : G10.Par) : Prop := ∃ D σ d : ℝ, P.h = P.l * D ∧ P.r = σ * P.l ∧
  MainSide N (D * (1 + P.l)) (1 - P.δ - D * P.f) (P.l * D) (P.g - 1 + P.k) (P.g * P.f) P.k (1 + σ) (P.J + σ * P.f) ∧
  Nums x d (P.l ^ 2 * P.N - 2 * P.l * P.f * P.x + P.f ^ 2) (P.l * P.x - P.f) (P.l * P.M - P.f * P.w) P.w P.L

theorem MainSide.exists_par (M : MainSide N a b h c e k s t) : ∃ P : G10.Par, MainPar N P := by
  have S := nums N
  obtain ⟨D, hD⟩ : ∃ D, D = a - h := ⟨_, rfl⟩
  have hD0 : D ≠ 0 := by rw [hD]; exact (sub_pos.2 M.hah).ne'
  obtain ⟨l, hl⟩ : ∃ l, h = l * D := ⟨h / D, (div_mul_cancel₀ _ hD0).symm⟩
  have hl0 : l ≠ 0 := by rintro rfl; linarith [M.H.hh]
  obtain ⟨g, hg⟩ : ∃ g, g = 1 + c - k := ⟨_, rfl⟩
  have hg0 : g ≠ 0 := by rw [hg]; exact M.hg.ne'
  obtain ⟨f, hf⟩ : ∃ f, e = g * f := ⟨e / g, (mul_div_cancel₀ _ hg0).symm⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ⟪x 4 - x 1, x 4 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = ⟪x 4 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = ⟪x 4 - x 1, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = ⟪x 5 - x 1, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ⟪x 3 - x 4, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ := ⟨_, rfl⟩
  rw [← hR, ← hν, ← hp, ← hw, ← hq] at S
  obtain rfl : a = D * (1 + l) := by linarith
  obtain rfl : c = g - 1 + k := by linarith
  subst hf hl
  refine ⟨⟨l * D, k, l, g, f, (s - 1) * l, t - (s - 1) * f, 1 - b - D * f, (R + 2 * f * ν + f ^ 2) / l ^ 2, (p + f * w) / l, q, (ν + f) / l, w⟩, D, s - 1, ⟪x 5 - x 1, x 5 - x 1⟫,
    rfl, rfl, ?_, ?_⟩
  · convert M using 1 <;> ring
  · convert S using 1 <;> field_simp <;> ring

/-- `|v|² ≥ 0`. -/
theorem Nums.psd {δ R ν p w q : ℝ} (S : Nums x δ R ν p w q) (v : ℝ × ℝ × ℝ) : 0 ≤ gr R ν p w q v v := S.nonneg.1 real_inner_self_nonneg

namespace MainPar
open G10.Par

theorem rows (h : MainPar N P) : Rows P := by
  obtain ⟨h, k, l, g, f, r, J, d, N', M', L', x', w⟩ := P
  obtain ⟨D, σ, δ, h1, h2, M, S⟩ := h
  dsimp only at h1 h2 M S
  subst h1 h2
  have H := M.H
  have hD : 0 < D := by linarith [M.hah]
  have hl : 0 < l := pos_of_mul_pos_left H.hh hD.le
  have hg : 0 < g := by linarith [M.hg]
  have hσ : 0 < σ := by linarith [M.hs]
  have eb : G10.Par.b ⟨l * D, k, l, g, f, σ * l, J, d, N', M', L', x', w⟩ = 1 - d - D * f := by simp only [G10.Par.b]; field_simp
  have ea : G10.Par.a ⟨l * D, k, l, g, f, σ * l, J, d, N', M', L', x', w⟩ = D * (1 + l) := by simp only [G10.Par.a, G10.Par.S]; field_simp
  have et : G10.Par.t ⟨l * D, k, l, g, f, σ * l, J, d, N', M', L', x', w⟩ = J + σ * f := by simp only [G10.Par.t]; field_simp
  have hG := M.G_pos S
  have hf : 0 < f := pos_of_mul_pos_right H.he hg.le
  have hN := S.det N
  have hlg := mul_pos hl hg
  refine ⟨H.hh, M.hhk, M.h1, hl, ?_, hf, mul_pos hσ hl, ?_, ?_, ?_, ?_, ?_, ?_, fun u => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => ?_, ?_, ?_, ?_, fun h => ?_⟩ <;> (try rw [ea]) <;> (try rw [eb]) <;>
    (try rw [et]) <;> (try par_simp) <;> (try par_simp at h)
  · exact sub_pos.1 (pos_of_mul_pos_right (a := J + σ * f) (by linarith [mul_pos hσ (mul_pos hg hf)]) H.ht.le)
  · exact sub_pos.1 (pos_of_mul_pos_right (a := D) (by linarith [M.hsa S]) hD.le)
  · exact pos_of_mul_pos_right (a := D) (by linarith [M.K_gt]) hD.le
  · exact pos_of_mul_pos_right (a := g) (by linarith [M.m1]) hg.le
  · linarith [mul_pos hl hG]
  · exact H.hb
  · exact M.ht1
  · have := S.psd (u 0 / l, u 0 * f / l + u 2, u 1)
    simp only [gr] at this; convert this using 1; field_simp; ring
  · refine sub_pos.1 (pos_of_mul_pos_right (a := l ^ 2) ?_ (sq_nonneg l)); linarith
  · linarith [M.UY S]
  · exact sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := D * (l * g)) (by linarith [(M.rowsT S).1]) (mul_pos hD hlg))
  · linarith [M.v_le S]
  · linarith [(M.rowsP S).2.1]
  · linarith [(M.rowsP S).2.2]
  · linarith [(M.rowsP S).1]
  · linarith [(M.corner S).2.2]
  · refine sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := l * D) ?_ H.hh); linarith [M.ZV S]
  · linarith [M.DQ S]
  · linarith [(M.rowA S).1 h]
  · linarith [M.AC S]
  · rw [mul_div_cancel_right₀ _ hl.ne']; exact M.e01
  · linarith [M.rowE S]
  · simp only [tau] at h ⊢
    have hv := (div_lt_iff₀ H.hh).1 h
    have h1 : 0 ≤ (l * D * (1 + f) - d) * L' - (D * (1 + f) + d) * l * M' :=
      nonneg_of_mul_nonneg_right (a := g) (by linarith [M.rowDG S (by linarith [mul_pos hg (sub_pos.2 hv)])]) hg
    refine sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := l * D) ?_ H.hh); field_simp; linarith

theorem hyp (h : MainPar N P) (hk : P.k < 1) : Hyp P := by
  have hR := h.rows
  obtain ⟨h, k, l, g, f, r, J, d, N', M', L', x', w⟩ := P
  obtain ⟨D, σ, δ, h1, h2, M, S⟩ := h
  dsimp only at h1 h2 M S hk
  subst h1 h2
  have H := M.H
  have hD : 0 < D := by linarith [M.hah]
  have hl : 0 < l := pos_of_mul_pos_left H.hh hD.le
  have hg : 0 < g := by linarith [M.hg]
  have eb : G10.Par.b ⟨l * D, k, l, g, f, σ * l, J, d, N', M', L', x', w⟩ = 1 - d - D * f := by simp only [G10.Par.b]; field_simp
  have ea : G10.Par.a ⟨l * D, k, l, g, f, σ * l, J, d, N', M', L', x', w⟩ = D * (1 + l) := by simp only [G10.Par.a, G10.Par.S]; field_simp
  have hv := M.dg_pos hk
  have hlD := H.hh
  refine ⟨hR, hk, ?_, ?_, ?_, ?_, fun h => ?_, ?_, ?_⟩ <;> (try rw [ea]) <;> (try rw [eb]) <;> (try par_simp) <;> (try par_simp at h)
  · simp only [G10.Par.c]; exact M.c_lt hk
  · refine sub_pos.1 (pos_of_mul_pos_right (a := k) ?_ H.hk.le); linarith [M.H_lt hk, mul_pos H.hh H.he, mul_pos H.hh H.hc]
  · simp only [G10.Par.c]; linarith [M.hq]
  · linarith [(M.far S).1 hk]
  · linarith [(M.rowA S).2 h]
  · simp only [tau]; rw [div_lt_iff₀ hlD]; refine sub_pos.1 (pos_of_mul_pos_right (a := g) ?_ hg.le); linarith
  · simp only [G10.Par.c, G10.Par.e]; linarith [M.row18 S hk]

theorem hyp1 (h : MainPar N P) (hk : 1 ≤ P.k) : Hyp1 P := by
  have hR := h.rows
  obtain ⟨h, k, l, g, f, r, J, d, N', M', L', x', w⟩ := P
  obtain ⟨D, σ, δ, h1, h2, M, S⟩ := h
  dsimp only at h1 h2 M S hk
  subst h1 h2
  have H := M.H
  have hD : 0 < D := by linarith [M.hah]
  have hl : 0 < l := pos_of_mul_pos_left H.hh hD.le
  have hg : 0 < g := by linarith [M.hg]
  have ea : G10.Par.a ⟨l * D, k, l, g, f, σ * l, J, d, N', M', L', x', w⟩ = D * (1 + l) := by simp only [G10.Par.a, G10.Par.S]; field_simp
  refine ⟨hR, hk, ?_, ?_, ?_, ?_, ?_⟩ <;> (try rw [ea]) <;> (try par_simp)
  · exact M.ν_neg S hk
  · refine sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := g * l) ?_ (mul_pos hg hl)); linarith [(M.far S).2 hk]
  · refine sub_pos.1 (pos_of_mul_pos_right (a := D) ?_ hD.le); linarith [M.K_lt hk]
  · exact M.ak_lt hk
  · refine sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := D * g) ?_ (mul_pos hD hg)); linarith [M.far_ge hk]

end MainPar

end Minimality.H29
