module

public import Minimality.Circle012Lex
public import Minimality.SilS0XC

@[expose] public section

namespace Minimality.RimBridge

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.Circle012Lex

/-- Binet-Cauchy: `det3 (n x m) y w = <n,y><m,w> - <n,w><m,y>`. -/
private theorem det3_cross_left (n m y w : ℝ³) :
    det3 (cross n m) y w = ⟪n, y⟫ * ⟪m, w⟫ - ⟪n, w⟫ * ⟪m, y⟫ := by
  simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

private theorem inner_cross_self_pos {n m : ℝ³} (hc : cross n m ≠ 0) : 0 < ⟪cross n m, cross n m⟫ :=
  real_inner_self_pos.mpr hc

private theorem key_real (n0 n1 n2 m0 m1 m2 d0 d1 d2 : ℝ) (hn : d0 * n0 + d1 * n1 + d2 * n2 = 0)
    (hm : d0 * m0 + d1 * m1 + d2 * m2 = 0) :
    ((n1 * m2 - n2 * m1) ^ 2 + (n2 * m0 - n0 * m2) ^ 2 + (n0 * m1 - n1 * m0) ^ 2) * d0 =
      (d0 * (n1 * m2 - n2 * m1) + d1 * (n2 * m0 - n0 * m2) + d2 * (n0 * m1 - n1 * m0)) *
        (n1 * m2 - n2 * m1) ∧
    ((n1 * m2 - n2 * m1) ^ 2 + (n2 * m0 - n0 * m2) ^ 2 + (n0 * m1 - n1 * m0) ^ 2) * d1 =
      (d0 * (n1 * m2 - n2 * m1) + d1 * (n2 * m0 - n0 * m2) + d2 * (n0 * m1 - n1 * m0)) *
        (n2 * m0 - n0 * m2) ∧
    ((n1 * m2 - n2 * m1) ^ 2 + (n2 * m0 - n0 * m2) ^ 2 + (n0 * m1 - n1 * m0) ^ 2) * d2 =
      (d0 * (n1 * m2 - n2 * m1) + d1 * (n2 * m0 - n0 * m2) + d2 * (n0 * m1 - n1 * m0)) *
        (n0 * m1 - n1 * m0) := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination ((n2 * m0 - n0 * m2) * n2 - (n0 * m1 - n1 * m0) * n1) * hm - ((n2 * m0 - n0 * m2) * m2 - (n0 * m1 - n1 * m0) * m1) * hn
  · linear_combination ((n0 * m1 - n1 * m0) * n0 - (n1 * m2 - n2 * m1) * n2) * hm - ((n0 * m1 - n1 * m0) * m0 - (n1 * m2 - n2 * m1) * m2) * hn
  · linear_combination ((n1 * m2 - n2 * m1) * n1 - (n2 * m0 - n0 * m2) * n0) * hm - ((n1 * m2 - n2 * m1) * m1 - (n2 * m0 - n0 * m2) * m0) * hn

/-- A vector orthogonal to `n` and `m` is a multiple of `n x m` (when `n x m ≠ 0`). -/
theorem exists_smul_cross {n m d : ℝ³} (hc : cross n m ≠ 0) (hn : ⟪d, n⟫ = 0) (hm : ⟪d, m⟫ = 0) :
    ∃ l : ℝ, d = l • cross n m := by
  have hcc := (inner_cross_self_pos hc).ne'
  have e0 : (cross n m) 0 = n 1 * m 2 - n 2 * m 1 := by simp [cross]
  have e1 : (cross n m) 1 = n 2 * m 0 - n 0 * m 2 := by simp [cross]
  have e2 : (cross n m) 2 = n 0 * m 1 - n 1 * m 0 := by simp [cross]
  refine ⟨⟪d, cross n m⟫ / ⟪cross n m, cross n m⟫, ?_⟩
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, e0, e1, e2] at hn hm hcc ⊢
  obtain ⟨h0, h1, h2⟩ := key_real (n 0) (n 1) (n 2) (m 0) (m 1) (m 2) (d 0) (d 1) (d 2)
    (by linarith) (by linarith)
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, e0]
    rw [div_mul_eq_mul_div, eq_div_iff hcc]; linarith only [h0]
  · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, e1]
    rw [div_mul_eq_mul_div, eq_div_iff hcc]; linarith only [h1]
  · simp only [Fin.reduceFinMk, PiLp.smul_apply, smul_eq_mul, e2]
    rw [div_mul_eq_mul_div, eq_div_iff hcc]; linarith only [h2]

private theorem rb_det3_smul_left (l : ℝ) (a b c : ℝ³) : det3 (l • a) b c = l * det3 a b c := by
  simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

private theorem rb_inner_cross_self_eq (n m : ℝ³) :
    ⟪cross n m, cross n m⟫ = det3 (cross n m) n m := by
  rw [det3_cross_left]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  simp
  ring

section Fac

variable {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}

/-- An edge `i j` on facets `a`, `b` has direction a multiple of `N a x N b`. -/
theorem edge_smul_cross (F : S0xFac m S x) {i j : Fin n} {a b : Fin m}
    (hia : i ∈ S a) (hja : j ∈ S a) (hib : i ∈ S b) (hjb : j ∈ S b)
    (hc : cross (F.N a) (F.N b) ≠ 0) :
    ∃ l : ℝ, x j - x i = l • cross (F.N a) (F.N b) := by
  apply exists_smul_cross hc
  · rw [real_inner_comm, F.inner_sub, F.zero a j hja, F.zero a i hia]; simp
  · rw [real_inner_comm, F.inner_sub, F.zero b j hjb, F.zero b i hib]; simp

/-- Facing-to-rim bridge (exact form):
`det3 (x j - x i) (x q - x i) w = l (f_a(x q) <N_b,w> - f_b(x q) <N_a,w>)`. -/
theorem det3_edge (F : S0xFac m S x) {i j : Fin n} {a b : Fin m}
    (hia : i ∈ S a) (hib : i ∈ S b) {l : ℝ}
    (hl : x j - x i = l • cross (F.N a) (F.N b)) (q : Fin n) (w : ℝ³) :
    det3 (x j - x i) (x q - x i) w =
      l * (F.f a (x q) * ⟪F.N b, w⟫ - F.f b (x q) * ⟪F.N a, w⟫) := by
  rw [hl, rb_det3_smul_left, det3_cross_left, F.inner_sub, F.inner_sub, F.zero a i hia,
    F.zero b i hib]
  ring

/-- Sign of `l`: `det3 (x j - x i) (N a) (N b) = l * |N a x N b|^2`. -/
theorem det3_edge_normals {d na nb : ℝ³} {l : ℝ} (hl : d = l • cross na nb) :
    det3 d na nb = l * ⟪cross na nb, cross na nb⟫ := by
  rw [hl, rb_det3_smul_left, ← rb_inner_cross_self_eq]

end Fac

end Minimality.RimBridge
