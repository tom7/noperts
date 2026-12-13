module

public import Minimality.Circle012Lex
public import Minimality.SilS0XC

@[expose] public section

namespace Minimality.RimBridge

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.Circle012Lex

/-- Binet-Cauchy: `det3 (n x m) y w = <n,y><m,w> - <n,w><m,y>`. -/
theorem det3_cross_left (n m y w : ℝ³) :
    det3 (cross n m) y w = ⟪n, y⟫ * ⟪m, w⟫ - ⟪n, w⟫ * ⟪m, y⟫ := by
  simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem inner_cross_self_pos {n m : ℝ³} (hc : cross n m ≠ 0) : 0 < ⟪cross n m, cross n m⟫ :=
  real_inner_self_pos.mpr hc

theorem key_real (n0 n1 n2 m0 m1 m2 d0 d1 d2 : ℝ) (hn : d0 * n0 + d1 * n1 + d2 * n2 = 0)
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
    rw [div_mul_eq_mul_div, eq_div_iff hcc]; linarith [h0]
  · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, e1]
    rw [div_mul_eq_mul_div, eq_div_iff hcc]; linarith [h1]
  · simp only [Fin.reduceFinMk, PiLp.smul_apply, smul_eq_mul, e2]
    rw [div_mul_eq_mul_div, eq_div_iff hcc]; linarith [h2]

theorem rb_det3_smul_left (l : ℝ) (a b c : ℝ³) : det3 (l • a) b c = l * det3 a b c := by
  simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem rb_inner_cross_self_eq (n m : ℝ³) :
    ⟪cross n m, cross n m⟫ = det3 (cross n m) n m := by
  rw [det3_cross_left]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  simp
  ring

theorem lex3_comb {c p0 p1 p2 r0 r1 r2 : ℝ} (hc : 0 < c) (hp : LexPos3 p0 p1 p2)
    (h0 : 0 ≤ r0) (h1 : 0 ≤ r1) (h2 : 0 ≤ r2) : LexPos3 (c * p0 + r0) (c * p1 + r1) (c * p2 + r2) := by
  unfold LexPos3 at hp ⊢
  rcases hp with h | ⟨e0, h | ⟨e1, h⟩⟩
  · left; nlinarith
  · rcases h0.lt_or_eq with h0' | h0'
    · left; rw [e0]; linarith
    · right; refine ⟨by rw [e0, ← h0']; ring, Or.inl ?_⟩
      nlinarith
  · rcases h0.lt_or_eq with h0' | h0'
    · left; rw [e0]; linarith
    · right; refine ⟨by rw [e0, ← h0']; ring, ?_⟩
      rcases h1.lt_or_eq with h1' | h1'
      · left; rw [e1]; linarith
      · right; refine ⟨by rw [e1, ← h1']; ring, ?_⟩
        nlinarith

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

/-- Corollary (facing signs): `<N a,w> < 0 < <N b,w>`, `x q` not on both facets, `l < 0`
(equivalently `det3 (x j - x i) (N a) (N b) < 0`): the rim row is positive. -/
theorem det3_edge_pos (F : S0xFac m S x) {i j : Fin n} {a b : Fin m}
    (hia : i ∈ S a) (hib : i ∈ S b) {l : ℝ}
    (hl : x j - x i = l • cross (F.N a) (F.N b)) (hl0 : l < 0) {q : Fin n}
    (hq : q ∉ S a ∨ q ∉ S b) {w : ℝ³} (hA : ⟪F.N a, w⟫ < 0) (hB : 0 < ⟪F.N b, w⟫) :
    0 < det3 (x j - x i) (x q - x i) w := by
  rw [det3_edge F hia hib hl]
  have ha := F.le a q
  have hb := F.le b q
  have : F.f a (x q) * ⟪F.N b, w⟫ - F.f b (x q) * ⟪F.N a, w⟫ < 0 := by
    rcases hq with h | h
    · have := F.neg a q h
      nlinarith [mul_nonneg (neg_nonneg.mpr hb) (neg_nonneg.mpr hA.le)]
    · have := F.neg b q h
      nlinarith [mul_nonneg (neg_nonneg.mpr ha) hB.le]
  nlinarith

/-- Same with `l > 0`: the rim row is negative (use the reversed edge, or swap `a`, `b`). -/
theorem det3_edge_neg (F : S0xFac m S x) {i j : Fin n} {a b : Fin m}
    (hia : i ∈ S a) (hib : i ∈ S b) {l : ℝ}
    (hl : x j - x i = l • cross (F.N a) (F.N b)) (hl0 : 0 < l) {q : Fin n}
    (hq : q ∉ S a ∨ q ∉ S b) {w : ℝ³} (hA : ⟪F.N a, w⟫ < 0) (hB : 0 < ⟪F.N b, w⟫) :
    det3 (x j - x i) (x q - x i) w < 0 := by
  rw [det3_edge F hia hib hl]
  have ha := F.le a q
  have hb := F.le b q
  have : F.f a (x q) * ⟪F.N b, w⟫ - F.f b (x q) * ⟪F.N a, w⟫ < 0 := by
    rcases hq with h | h
    · have := F.neg a q h
      nlinarith [mul_nonneg (neg_nonneg.mpr hb) (neg_nonneg.mpr hA.le)]
    · have := F.neg b q h
      nlinarith [mul_nonneg (neg_nonneg.mpr ha) hB.le]
  nlinarith

/-- Lex version at three levels `(u₀, v₁, v₂)`: weak facings `<N a,w> ≤ 0 ≤ <N b,w>` at every
level, and `x q` off facet `a` with `<N b,·>` lex-positive along the levels (or off facet `b`
with `-<N a,·>` lex-positive); then with `l < 0` the rim row is `LexPos3`. -/
theorem det3_edge_lex3 (F : S0xFac m S x) {i j : Fin n} {a b : Fin m}
    (hia : i ∈ S a) (hib : i ∈ S b) {l : ℝ}
    (hl : x j - x i = l • cross (F.N a) (F.N b)) (hl0 : l < 0) {q : Fin n} {u v₁ v₂ : ℝ³}
    (hA : ⟪F.N a, u⟫ ≤ 0 ∧ ⟪F.N a, v₁⟫ ≤ 0 ∧ ⟪F.N a, v₂⟫ ≤ 0)
    (hB : 0 ≤ ⟪F.N b, u⟫ ∧ 0 ≤ ⟪F.N b, v₁⟫ ∧ 0 ≤ ⟪F.N b, v₂⟫)
    (hq : (q ∉ S a ∧ LexPos3 ⟪F.N b, u⟫ ⟪F.N b, v₁⟫ ⟪F.N b, v₂⟫) ∨
          (q ∉ S b ∧ LexPos3 (-⟪F.N a, u⟫) (-⟪F.N a, v₁⟫) (-⟪F.N a, v₂⟫))) :
    LexPos3 (det3 (x j - x i) (x q - x i) u) (det3 (x j - x i) (x q - x i) v₁)
      (det3 (x j - x i) (x q - x i) v₂) := by
  simp only [det3_edge F hia hib hl]
  have ha := F.le a q
  have hb := F.le b q
  obtain ⟨hA0, hA1, hA2⟩ := hA
  obtain ⟨hB0, hB1, hB2⟩ := hB
  rcases hq with ⟨h, hlex⟩ | ⟨h, hlex⟩
  · have hf := F.neg a q h
    have := lex3_comb (c := l * F.f a (x q)) (by nlinarith) hlex
      (r0 := (-l) * (-F.f b (x q)) * (-⟪F.N a, u⟫))
      (r1 := (-l) * (-F.f b (x q)) * (-⟪F.N a, v₁⟫))
      (r2 := (-l) * (-F.f b (x q)) * (-⟪F.N a, v₂⟫))
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    convert this using 2 <;> ring
  · have hf := F.neg b q h
    have := lex3_comb (c := l * F.f b (x q)) (by nlinarith) hlex
      (r0 := (-l) * (-F.f a (x q)) * ⟪F.N b, u⟫) (r1 := (-l) * (-F.f a (x q)) * ⟪F.N b, v₁⟫)
      (r2 := (-l) * (-F.f a (x q)) * ⟪F.N b, v₂⟫)
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hB0)
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hB1)
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hB2)
    convert this using 2 <;> ring

end Fac

end Minimality.RimBridge
