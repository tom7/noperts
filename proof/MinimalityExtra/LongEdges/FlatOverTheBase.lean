module

public import MinimalityExtra.LongEdges.FlatOverTheBaseNumbers
public import MinimalityExtra.LongEdges.ShortTipEdge

/-!
# A capped octahedron that is flat over its base

The solid is an octahedron with a cap `x 6` (the tip) on the face `x 0`, `x 1`, `x 2` (the base), with all ten faces and with coordinates below one. If a side of the base is fifty times as long as
the height of the tip, or if an angle at the tip is almost flat, then the solid is Rupert.

- `width_bound`: if a solid in the parallelepiped of the edges at the tip is not Rupert, then three widths of the base are almost as long as each side.
- `Foot`, `exists_foot`: the foot of the tip and its coordinates, and the products of the edges.
- `foot_row`: the altitude in a face at the tip, written with the foot of the tip.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.FlatOverTheBase

open TipPiercing

/-! ## The passage -/

/-- Bessel's inequality for a unit vector `e` and a vector `b` perpendicular to it. -/
theorem bessel {e b : ℝ³} (ee : ⟪e, e⟫ = 1) (eb : ⟪e, b⟫ = 0) (w : ℝ³) : ⟪e, w⟫ ^ 2 * ⟪b, b⟫ + ⟪b, w⟫ ^ 2 ≤ ⟪w, w⟫ * ⟪b, b⟫ := by
  rcases eq_or_ne b 0 with rfl | b0
  · simp
  have bb : 0 < ⟪b, b⟫ := real_inner_self_pos.2 b0
  have h := real_inner_self_nonneg (x := ⟪b, b⟫ • w - ⟪b, w⟫ • b - (⟪b, b⟫ * ⟪e, w⟫) • e)
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, ee, eb, real_inner_comm e w, real_inner_comm b w, real_inner_comm e b] at h
  refine le_of_mul_le_mul_left ?_ bb
  linarith

/-- The solid is in the parallelepiped of the edges `p l`, and `T + u` is the foot of `T` on the plane of their ends. The chords are the side from `j` to `k` and its altitude `P - f`, and the box
has one side perpendicular to `u` and to the line from the end of `p l` to the foot. -/
theorem width_bound {V : Finset ℝ³} {T : ℝ³} {p : Fin 3 → ℝ³} (hR : ¬ IsRupert V) (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (hp : ∀ l, T + p l ∈ V)
    (hV : ∀ v ∈ V, ∃ m : Fin 3 → ℝ, (∀ l, 0 ≤ m l ∧ m l ≤ 1) ∧ v - T = ∑ l, m l • p l) {d : Fin 3 → ℝ} {u : ℝ³} (d0 : ∀ l, 0 < d l) (hu : u = ∑ l, d l • p l) (u0 : 0 < ‖u‖)
    (hu' : ∀ l, ⟪u, p l⟫ = ‖u‖ ^ 2) {i j k : Fin 3} {f : ℝ³} (hf : f ∈ segment ℝ (T + p j) (T + p k)) (o : ⟪T + p i - f, p k - p j⟫ = 0)
    {l m n : Fin 3} (hlm : l ≠ m) (hmn : m ≠ n) (hln : l ≠ n) :
    ∃ E : ℝ, E ^ 2 ≤ ‖p m - p n‖ ^ 2 ∧ E ^ 2 * (⟪p l, p l⟫ - ‖u‖ ^ 2) + ⟪p l, p m - p n⟫ ^ 2 ≤ ‖p m - p n‖ ^ 2 * (⟪p l, p l⟫ - ‖u‖ ^ 2) ∧
      ‖p k - p j‖ * ‖T + p i - f‖ ≤ E * ‖T + p i - f‖ + 3 * ‖u‖ * ‖p k - p j‖ := by
  obtain ⟨e, ee, eu, eb⟩ := NopertWidth.exists_unit_orth u (p l - u)
  have el : ⟪e, p l⟫ = 0 := by rw [inner_sub_right, eu] at eb; linarith
  have uu : ⟪u, u⟫ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
  have sum : d m * ⟪e, p m⟫ + d n * ⟪e, p n⟫ = 0 := by
    have h := eu
    rw [hu, SameFaces.sum_three hlm hmn hln, comb, el] at h
    linarith
  have b1 := bessel ee eb (p m - p n)
  have e1 : ⟪p l - u, p l - u⟫ = ⟪p l, p l⟫ - ‖u‖ ^ 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, uu, hu', real_inner_comm u (p l), hu']; ring
  have e2 : ⟪p l - u, p m - p n⟫ = ⟪p l, p m - p n⟫ := by
    rw [inner_sub_left, inner_sub_right u, hu', hu', sub_self, sub_zero]
  rw [e1, e2, real_inner_self_eq_norm_sq (p m - p n)] at b1
  have b2 : ⟪e, p m - p n⟫ ^ 2 ≤ ‖p m - p n‖ ^ 2 := by
    have h := real_inner_mul_inner_self_le e (p m - p n)
    rw [ee, real_inner_self_eq_norm_sq] at h
    linarith
  obtain ⟨g, hg⟩ : ∃ g, g = ‖u‖⁻¹ • u := ⟨_, rfl⟩
  have gg : ⟪g, g⟫ = 1 := by rw [hg, real_inner_smul_left, real_inner_smul_right, uu]; field_simp
  have eg : ⟪e, g⟫ = 0 := by rw [hg, real_inner_smul_right, eu, mul_zero]
  have gp : ∀ l, ⟪g, p l⟫ = ‖u‖ := fun l => by rw [hg, real_inner_smul_left, hu']; field_simp
  have hull : ∀ l, T + p l ∈ convexHull ℝ (V : Set ℝ³) := fun l => subset_convexHull ℝ _ (mem_coe.2 (hp l))
  have hf' : f ∈ convexHull ℝ (V : Set ℝ³) := (convex_convexHull ℝ _).segment_subset (hull j) (hull k) hf
  have sub (v w : ℝ³) : (T + v) - (T + w) = v - w := add_sub_add_left_eq_sub _ _ _
  have o' : ⟪(T + p k) - (T + p j), (T + p i) - f⟫ = 0 := by rw [sub, real_inner_comm]; exact o
  obtain ⟨y, hy⟩ : ∃ y, y = ⟪e, p m⟫ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = ⟪e, p n⟫ := ⟨_, rfl⟩
  have eE : ⟪e, p m - p n⟫ = y - z := by rw [inner_sub_right, hy, hz]
  rw [← hy, ← hz] at sum
  rw [eE] at b1 b2
  have dm := d0 m
  have dn := d0 n
  -- the box, for both signs
  have final : ∀ a E : ℝ, (∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → a ≤ s * y + t * z ∧ s * y + t * z ≤ a + E) →
      ‖p k - p j‖ * ‖T + p i - f‖ ≤ E * ‖T + p i - f‖ + 3 * ‖u‖ * ‖p k - p j‖ := fun a E h => by
    by_contra! c
    refine hR (isRupert_of_perpendicular_chords V hsol _ _ _ _ (hull j) (hull k) hf' (hull i) o' e g ee gg eg (⟪e, T⟫ + a) ⟪g, T⟫ E (3 * ‖u‖) (fun v hv => ?_) (by rw [sub]; exact c))
    obtain ⟨r, hr, e3⟩ := hV v hv
    rw [SameFaces.sum_three hlm hmn hln] at e3
    have f1 := congrArg (fun w => ⟪e, w⟫) e3
    have g1 := congrArg (fun w => ⟪g, w⟫) e3
    simp only [inner_sub_right, comb, gp, el, ← hy, ← hz] at f1 g1
    obtain ⟨h1, h2⟩ := h _ _ (hr m).1 (hr m).2 (hr n).1 (hr n).2
    have q : ∀ l, 0 ≤ r l * ‖u‖ ∧ r l * ‖u‖ ≤ ‖u‖ := fun l => ⟨mul_nonneg (hr l).1 u0.le, mul_le_of_le_one_left u0.le (hr l).2⟩
    exact ⟨by linarith, by linarith, by linarith [(q l).1, (q m).1, (q n).1], by linarith [(q l).2, (q m).2, (q n).2]⟩
  rcases le_total 0 y with c | c
  · have c' : z ≤ 0 := by
      by_contra! h
      linarith [mul_pos dn h, mul_nonneg dm.le c]
    refine ⟨y - z, b2, b1, final z _ fun s t s0 s1 t0 t1 => ?_⟩
    constructor <;> linarith [mul_nonneg s0 c, mul_nonneg t0 (neg_nonneg.2 c'), mul_le_mul_of_nonneg_right s1 c, mul_le_mul_of_nonneg_right t1 (neg_nonneg.2 c')]
  · have c' : 0 ≤ z := by
      by_contra! h
      linarith [mul_pos dn (neg_pos.2 h), mul_nonneg dm.le (neg_nonneg.2 c)]
    refine ⟨z - y, by linarith, by linarith, final y _ fun s t s0 s1 t0 t1 => ?_⟩
    constructor <;> linarith [mul_nonneg s0 (neg_nonneg.2 c), mul_nonneg t0 c', mul_le_mul_of_nonneg_right s1 (neg_nonneg.2 c), mul_le_mul_of_nonneg_right t1 c']

/-! ## The foot of the tip -/

/-- The numbers of three edges whose ends have the same height `‖u‖` along `u = ∑ l, d l • p l`. Here `D l` is the product of the two sides at the corner `l`. -/
structure Foot (p : Fin 3 → ℝ³) (d D : Fin 3 → ℝ) (u : ℝ³) : Prop where
  sum : ∑ l, d l = 1
  foot : u = ∑ l, d l • p l
  height : ∀ l, ⟪u, p l⟫ = ‖u‖ ^ 2
  corner : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → D i = ⟪p j - p i, p k - p i⟫

variable {p : Fin 3 → ℝ³} {d D : Fin 3 → ℝ} {u : ℝ³}

theorem exists_corner (p : Fin 3 → ℝ³) : ∃ D : Fin 3 → ℝ, ∀ i j k, i ≠ j → j ≠ k → i ≠ k → D i = ⟪p j - p i, p k - p i⟫ := by
  refine ⟨![⟪p 1 - p 0, p 2 - p 0⟫, ⟪p 0 - p 1, p 2 - p 1⟫, ⟪p 0 - p 2, p 1 - p 2⟫], fun i j k h1 h2 h3 => ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | rfl | exact real_inner_comm _ _

/-- The products of the edges. -/
theorem Foot.gram (F : Foot p d D u) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⟪p i, p j⟫ = ‖u‖ ^ 2 + d k * D k - (d i * (1 - d i) * D i + d j * (1 - d j) * D j + d k * (1 - d k) * D k) ∧
      ⟪p i, p i⟫ = ‖u‖ ^ 2 + d j * (D i + D j) + d k * (D i + D k) - (d i * (1 - d i) * D i + d j * (1 - d j) * D j + d k * (1 - d k) * D k) := by
  have s : d i + d j + d k = 1 := by rw [← SameFaces.sum_three hij hjk hik]; exact F.sum
  have E : ∀ l, d i * ⟪p i, p l⟫ + d j * ⟪p j, p l⟫ + d k * ⟪p k, p l⟫ = ‖u‖ ^ 2 := fun l => by
    rw [← F.height l, F.foot, SameFaces.sum_three hij hjk hik, comb']
  have Ei := E i
  have Ej := E j
  have Ek := E k
  have hi := F.corner i j k hij hjk hik
  have hj := F.corner j i k hij.symm hik hjk
  have hk := F.corner k i j hik.symm hij hjk.symm
  simp only [inner_sub_left, inner_sub_right, real_inner_comm (p i) (p j), real_inner_comm (p i) (p k), real_inner_comm (p j) (p k)] at hi hj hk Ei Ej Ek
  exact LongSide.gram (Gkk := ⟪p k, p k⟫) (Gij := ⟪p i, p j⟫) (Gik := ⟪p i, p k⟫) (Gjk := ⟪p j, p k⟫) s Ei Ej Ek (by linarith) (by linarith) (by linarith)

/-- The square of a side. -/
theorem Foot.side (F : Foot p d D u) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : ‖p i - p j‖ ^ 2 = D i + D j := by
  rw [F.corner i j k hij hjk hik, F.corner j i k hij.symm hik hjk, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_comm (p i) (p j)]
  ring

/-- The altitude of the base from `k`, times the side from `i` to `j`. -/
theorem altitude_sq (F : Foot p d D u) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {T f : ℝ³} (hf : f ∈ segment ℝ (T + p i) (T + p j)) (o : ⟪T + p k - f, p j - p i⟫ = 0) :
    ‖T + p k - f‖ ^ 2 * (D i + D j) = D i * D j + D j * D k + D k * D i := by
  rw [segment_eq_image'] at hf
  obtain ⟨θ, -, rfl⟩ := hf
  have e : T + p k - (T + p i + θ • (T + p j - (T + p i))) = (p k - p i) - θ • (p j - p i) := by module
  have hi : ⟪p k - p i, p j - p i⟫ = D i := by rw [real_inner_comm]; exact (F.corner i j k hij hjk hik).symm
  have bb : ⟪p j - p i, p j - p i⟫ = D i + D j := by rw [real_inner_self_eq_norm_sq, F.side hij.symm hik hjk]; ring
  have aa : ⟪p k - p i, p k - p i⟫ = D i + D k := by rw [real_inner_self_eq_norm_sq, F.side hik.symm hij hjk.symm]; ring
  dsimp only at o ⊢
  rw [e, inner_sub_left, real_inner_smul_left, hi, bb] at o
  rw [e, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left (_ - _) (θ • _), inner_sub_right (_ - _) _ (θ • _), inner_sub_right (θ • _) _ (θ • _), real_inner_smul_left, real_inner_smul_right, hi, bb, aa, real_inner_comm (p k - p i) (p j - p i)]
  linear_combination (D i - θ * (D i + D j)) * o

section Solid

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}

theorem exists_foot (H : Solid x q t f g) (hp : p = fun l => ![x 0, x 1, x 2] l - x 6) : ∃ d D u, Foot p d D u ∧ 0 < ‖u‖ := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := H.tip
  obtain ⟨n, hn⟩ : ∃ n, n = -(t 0 + t 1 + t 2) := ⟨_, rfl⟩
  have n' : ∀ l, ⟪n, p l⟫ = 1 := fun l => by
    rw [hn, hp, inner_neg_left, inner_add_left, inner_add_left]
    fin_cases l
    · show -(⟪t 0, x 0 - x 6⟫ + ⟪t 1, x 0 - x 6⟫ + ⟪t 2, x 0 - x 6⟫) = 1
      rw [H.nt0, a3, a5]; norm_num
    · show -(⟪t 0, x 1 - x 6⟫ + ⟪t 1, x 1 - x 6⟫ + ⟪t 2, x 1 - x 6⟫) = 1
      rw [H.nt1, a1, a6]; norm_num
    · show -(⟪t 0, x 2 - x 6⟫ + ⟪t 1, x 2 - x 6⟫ + ⟪t 2, x 2 - x 6⟫) = 1
      rw [H.nt2, a2, a4]; norm_num
  have n0 : n ≠ 0 := by
    rintro h
    have := n' 0
    rw [h, inner_zero_left] at this
    exact zero_ne_one this
  have nn : 0 < ⟪n, n⟫ := real_inner_self_pos.2 n0
  obtain ⟨u, hu⟩ : ∃ u, u = (⟪n, n⟫)⁻¹ • n := ⟨_, rfl⟩
  have uu : ‖u‖ ^ 2 = (⟪n, n⟫)⁻¹ := by
    rw [← real_inner_self_eq_norm_sq, hu, real_inner_smul_left, real_inner_smul_right]; field_simp
  have hh : ∀ l, ⟪u, p l⟫ = ‖u‖ ^ 2 := fun l => by rw [uu, hu, real_inner_smul_left, n', mul_one]
  have u0 : 0 < ‖u‖ := norm_pos_iff.2 (by rw [hu]; exact smul_ne_zero (inv_pos.2 nn).ne' n0)
  obtain ⟨d, hd⟩ := RightAngledComparison.expand_edges (p := p) (by rw [hp]; exact H.det_ne) u
  obtain ⟨D, hD⟩ := exists_corner p
  refine ⟨d, D, u, ⟨?_, by rw [Fin.sum_univ_three]; exact hd, hh, hD⟩, u0⟩
  have h1 : ⟪u, u⟫ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
  conv_lhs at h1 => arg 2; rw [hd]
  rw [comb', real_inner_comm, real_inner_comm u (p 1), real_inner_comm u (p 2), hh, hh, hh] at h1
  rw [Fin.sum_univ_three]
  exact mul_right_cancel₀ (pow_pos u0 2).ne' (by linarith)

/-- The coordinates of the foot are positive, if no angle at the tip is acute. -/
theorem foot_pos (H : Solid x q t f g) (hp : p = fun l => ![x 0, x 1, x 2] l - x 6) (F : Foot p d D u) (tip : ∀ i j, i ≠ j → ⟪p i, p j⟫ ≤ 0) (D0 : ∀ l, 0 < D l) (k : Fin 3) : 0 < d k := by
  obtain ⟨i, j, hki, hij, hkj⟩ := RightAngledComparison.others k
  have li : LinearIndependent ℝ p := by
    have h := LongSide.independent H
    have e : p = ![x 0 - x 6, x 1 - x 6, x 2 - x 6] := by rw [hp]; funext l; fin_cases l <;> rfl
    rwa [e]
  have pair : LinearIndependent ℝ ![p i, p j] := by
    have h := li.comp ![i, j] (fun a b h => by fin_cases a <;> fin_cases b <;> simp_all)
    have e : p ∘ ![i, j] = ![p i, p j] := by funext l; fin_cases l <;> rfl
    rwa [e] at h
  have ne : ⟪p j, p j⟫ • p i - ⟪p i, p j⟫ • p j ≠ 0 := by
    intro h
    have h1 := LinearIndependent.pair_iff.1 pair ⟪p j, p j⟫ (-⟪p i, p j⟫) (by rw [neg_smul, ← sub_eq_add_neg]; exact h)
    exact li.ne_zero j (inner_self_eq_zero.1 h1.1)
  have jj : 0 < ⟪p j, p j⟫ := real_inner_self_pos.2 (li.ne_zero j)
  have ii : 0 < ⟪p i, p i⟫ := real_inner_self_pos.2 (li.ne_zero i)
  have G : 0 < ⟪p i, p i⟫ * ⟪p j, p j⟫ - ⟪p i, p j⟫ ^ 2 := by
    have h := real_inner_self_pos.2 ne
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm (p i) (p j)] at h
    refine pos_of_mul_pos_right (a := ⟪p j, p j⟫) ?_ jj.le
    linarith
  have g1 := tip i j hij
  have g2 := tip i k hki.symm
  have g3 := tip j k hkj.symm
  have s1 := mul_nonneg_of_nonpos_of_nonpos g1 g2
  have s2 := mul_nonneg_of_nonpos_of_nonpos g1 g3
  have s3 := mul_nonneg ii.le (neg_nonneg.2 g3)
  have s4 := mul_nonneg jj.le (neg_nonneg.2 g2)
  have s : d i + d j + d k = 1 := by rw [← SameFaces.sum_three hij hkj.symm hki.symm]; exact F.sum
  obtain ⟨gij, gii⟩ := F.gram hij hkj.symm hki.symm
  obtain ⟨-, gjj⟩ := F.gram hij.symm hki.symm hkj.symm
  obtain ⟨gik, -⟩ := F.gram hki.symm hkj hij
  obtain ⟨gjk, -⟩ := F.gram hkj.symm hki hij.symm
  have e : d k * (D i * D j + D j * D k + D k * D i) =
      (⟪p i, p i⟫ * ⟪p j, p j⟫ - ⟪p i, p j⟫ ^ 2) + (⟪p i, p j⟫ * ⟪p i, p k⟫ + ⟪p i, p j⟫ * ⟪p j, p k⟫ + ⟪p i, p i⟫ * -⟪p j, p k⟫ + ⟪p j, p j⟫ * -⟪p i, p k⟫) := by
    rw [gij, gii, gjj, gik, gjk]
    have h : d i = 1 - d j - d k := by linarith
    rw [h]; ring
  have Δ0 : 0 < D i * D j + D j * D k + D k * D i := by have := D0 i; have := D0 j; have := D0 k; positivity
  exact pos_of_mul_pos_left (by rw [e]; linarith) Δ0.le

/-- The altitude in the face with the edges `i` and `j`. -/
theorem foot_row (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hN : ¬ IsLocallyRupert (univ.image x)) (B : ∀ i l, i ≠ l → q i l < 1)
    (hp : p = fun l => ![x 0, x 1, x 2] l - x 6) (F : Foot p d D u) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (pos : 0 < ⟪g j, p i⟫) :
    d k * (q i k / (∑ l, q i l - 1) - d k) * (D i * D j + D j * D k + D k * D i) ≤ ‖u‖ ^ 2 * (D i + D j) := by
  have L : ∀ l, 0 < ⟪p l, p l⟫ := fun l => by
    rw [hp]; exact real_inner_self_pos.2 (sub_ne_zero.2 (by fin_cases l <;> exact H.injective.ne (by decide)))
  have g1 : ⟪p i, p j⟫ ≤ 0 := by rw [hp]; exact AcuteBase.no_acute_perm hij hjk hik H hh hN B
  have A := (AcuteBase.altitude_any H hh hN B hp hij hjk hik rfl rfl
    (by linarith [mul_pos (show 0 < ⟪p j, p j⟫ - ⟪p i, p j⟫ by linarith [L j]) pos, L i])).2
  have R0 := H.nums.height i
  obtain ⟨R, hR⟩ : ∃ R, R = ∑ l, q i l - 1 := ⟨_, rfl⟩
  have S : q i i + q i j - 1 = R - q i k := by rw [hR, RightAngledTipBounds.sum_three _ hij hjk hik]; ring
  rw [← hR] at R0 ⊢
  have s : d i + d j + d k = 1 := by rw [← SameFaces.sum_three hij hjk hik]; exact F.sum
  obtain ⟨gij, gii⟩ := F.gram hij hjk hik
  obtain ⟨-, gjj⟩ := F.gram hij.symm hik hjk
  obtain ⟨gik, -⟩ := F.gram hik hjk.symm hij
  obtain ⟨gjk, -⟩ := F.gram hjk hik.symm hij.symm
  have e : (R - q i k) * (⟪p i, p i⟫ * ⟪p j, p j⟫ - ⟪p i, p j⟫ ^ 2) + q i k * ((⟪p j, p j⟫ - ⟪p i, p j⟫) * ⟪p i, p k⟫ + (⟪p i, p i⟫ - ⟪p i, p j⟫) * ⟪p j, p k⟫) =
      R * (‖u‖ ^ 2 * (D i + D j)) - d k * (q i k - d k * R) * (D i * D j + D j * D k + D k * D i) := by
    rw [gij, gii, gjj, gik, gjk]
    have h : d i = 1 - d j - d k := by linarith
    rw [h]; ring
  rw [S, e] at A
  have e2 : d k * (q i k - d k * R) = R * (d k * (q i k / R - d k)) := by field_simp
  rw [e2] at A
  refine le_of_mul_le_mul_left ?_ R0
  linarith

end Solid

theorem _root_.MinimalityExtra.footCoordinateAndCoordinates : FootCoordinateAndCoordinates := by
  intro x q ten hq B hN d u sum hu hh
  obtain ⟨p, hp⟩ : ∃ p, p = fun l => ![x 0, x 1, x 2] l - x 6 := ⟨_, rfl⟩
  have e : ∀ l, ![x 0, x 1, x 2] l - x 6 = p l := fun l => by rw [hp]
  have e' : ∀ l, ![x 0, x 1, x 2] l = x 6 + p l := fun l => by rw [← e]; abel
  have Fa := ShortTipEdge.facts ten hq B hN hp
  obtain ⟨D, hD⟩ := exists_corner p
  have F : Foot p d D u := ⟨sum, by simpa only [e] using hu, by simpa only [e] using hh, hD⟩
  have D0 : ∀ l, 0 < D l := fun i => by
    obtain ⟨j, k, hij, hjk, hik⟩ := RightAngledComparison.others i
    rw [hD i j k hij hjk hik]; exact Fa.acute i j k hij hjk hik
  obtain ⟨n, hn⟩ := ten {3, 4, 5} (by decide)
  refine ⟨?_, fun i j k hij hjk hik m hm hmi f hf o => ?_⟩
  · obtain ⟨t, f, g, H⟩ := exists_solid (AcuteBase.nine_of_ten ten) hq
    exact foot_pos H hp F Fa.tip D0
  · obtain ⟨m0, t, f', g, H, hg⟩ := Below.exists_solid_with (AcuteBase.nine_of_ten ten) hq j hm
    have r := foot_row H hn hN B hp F hij hjk hik (by rw [hg, real_inner_smul_left, ← e]; exact mul_pos (inv_pos.2 m0) hmi)
    simp only [e', add_sub_add_left_eq_sub] at hf o
    have a := altitude_sq F hij hjk hik hf o
    rw [e']
    refine le_of_mul_le_mul_right ?_ (add_pos (D0 i) (D0 j))
    rw [mul_assoc, a]
    exact r

/-! ## The theorem -/

theorem products (D : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    2 * (D i * D j + D j * D k + D k * D i) = (∑ l, D l) ^ 2 - ∑ l, D l ^ 2 := by
  rw [SameFaces.sum_three hij hjk hik, SameFaces.sum_three hij hjk hik]; ring

theorem _root_.MinimalityExtra.cappedOctahedronWithASideOfFiftyHeights : CappedOctahedronWithASideOfFiftyHeights := by
  intro x q ten hq B f₀ hf₀ a₀ b₀ long
  by_contra hR
  have hN : ¬ IsLocallyRupert (univ.image x) := fun h => hR h.isRupert
  obtain ⟨n, hn⟩ := ten {3, 4, 5} (by decide)
  obtain ⟨t, f, g, H⟩ := exists_solid (AcuteBase.nine_of_ten ten) hq
  obtain ⟨p, hp⟩ : ∃ p, p = fun l => ![x 0, x 1, x 2] l - x 6 := ⟨_, rfl⟩
  have e2 : ∀ l m, ![x 0, x 1, x 2] l - ![x 0, x 1, x 2] m = p l - p m := fun l m => by rw [hp]; exact (sub_sub_sub_cancel_right _ _ _).symm
  have Fa := ShortTipEdge.facts ten hq B hN hp
  obtain ⟨d, D, u, F, u0⟩ := exists_foot H hp
  have D0 : ∀ l, 0 < D l := fun i => by
    obtain ⟨j, k, hij, hjk, hik⟩ := RightAngledComparison.others i
    rw [F.corner i j k hij hjk hik]; exact Fa.acute i j k hij hjk hik
  have d0 := foot_pos H hp F Fa.tip D0
  have W : ‖u‖ ≤ ‖x 6 - f₀‖ := by
    have h : ∀ l, ⟪u, ![x 0, x 1, x 2] l - x 6⟫ = ‖u‖ ^ 2 := fun l => by rw [← F.height l, hp]
    refine LongSide.height_le (s := {x 0, x 1, x 2}) (fun v hv => ?_) u0 hf₀
    rcases hv with rfl | rfl | rfl
    exacts [h 0, h 1, h 2]
  rw [e2] at long
  -- the longest side is opposite to `a`
  obtain ⟨a, ha⟩ := Finite.exists_min D
  obtain ⟨b, c, hab, hbc, hac⟩ := RightAngledComparison.others a
  have Dsum : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → D i + D j + D k = ∑ l, D l := fun i j k h1 h2 h3 => (SameFaces.sum_three h1 h2 h3 D).symm
  obtain ⟨s, hs⟩ : ∃ s, s = ‖p c - p b‖ := ⟨_, rfl⟩
  have s2 : D b + D c = s ^ 2 := by rw [hs, F.side hbc.symm hab.symm hac.symm]; ring
  have le : ∀ i j, i ≠ j → D i + D j ≤ s ^ 2 := fun i j hij => by
    obtain ⟨k, hjk, hik⟩ := RightAngledComparison.third hij
    linarith [Dsum i j k hij hjk hik, Dsum a b c hab hbc hac, ha k]
  have s0 : 0 < s := (hs ▸ norm_nonneg _ : 0 ≤ s).lt_of_ne fun h => by
    rw [← h] at s2
    linarith [D0 b, D0 c]
  have hW : 50 * ‖u‖ ≤ s := by
    have hne : a₀ ≠ b₀ := by
      rintro rfl
      rw [sub_self, norm_zero] at long
      linarith
    obtain ⟨k, hjk, hik⟩ := RightAngledComparison.third hne
    have h1 : ‖p a₀ - p b₀‖ ≤ s := by
      refine le_of_sq_le_sq ?_ s0.le
      rw [F.side hne hjk hik]; exact le _ _ hne
    linarith
  have ge : ∀ i j, i ≠ j → 16 / 289 * s ^ 2 ≤ D i + D j := fun i j hij => by
    obtain ⟨k, hjk, hik⟩ := RightAngledComparison.third hij
    by_contra! h
    refine hR (cappedOctahedronWithABaseSideFourTimesAnother x q ten hq B i j c b hij ?_)
    rw [e2, e2, ← hs]
    refine le_of_sq_le_sq ?_ s0.le
    rw [mul_pow, F.side hij hjk hik]
    linarith
  -- the altitude over the longest side
  have sub (v w : ℝ³) : (x 6 + v) - (x 6 + w) = v - w := add_sub_add_left_eq_sub _ _ _
  obtain ⟨z, hz, z0, -⟩ := LongSide.foot (P := x 6 + p a) (Q := x 6 + p b) (S := x 6 + p c) rfl rfl rfl
    (by rw [sub, sub, ← F.corner b a c hab.symm hac hbc]; exact D0 b) (by rw [sub, sub, ← F.corner c a b hac.symm hab hbc.symm]; exact D0 c)
  rw [sub] at z0
  have z2 := altitude_sq F hbc hac.symm hab.symm hz z0
  obtain ⟨η, hη⟩ : ∃ η, η = ‖x 6 + p a - z‖ := ⟨_, rfl⟩
  rw [← hη, s2] at z2
  have Δ0 : 0 < D b * D c + D c * D a + D a * D b := by have := D0 a; have := D0 b; have := D0 c; positivity
  have η0 : 0 < η := (hη ▸ norm_nonneg _ : 0 ≤ η).lt_of_ne fun h => by
    rw [← h] at z2
    linarith
  have hΔ : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → η ^ 2 * s ^ 2 = D i * D j + D j * D k + D k * D i := by
    intro i j k h1 h2 h3
    linarith [products D h1 h2 h3, products D hbc hac.symm hab.symm]
  have dsum : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → d i + d j + d k = 1 := fun i j k h1 h2 h3 => by rw [← SameFaces.sum_three h1 h2 h3]; exact F.sum
  -- the three widths
  have width : ∀ i, ∃ E : ℝ, (∀ j k, i ≠ j → j ≠ k → i ≠ k → E ^ 2 ≤ D j + D k ∧
      E ^ 2 * (d j * (D i + D j) + d k * (D i + D k) - (d i * (1 - d i) * D i + d j * (1 - d j) * D j + d k * (1 - d k) * D k)) ≤ (1 - d i) ^ 2 * (η ^ 2 * s ^ 2)) ∧
      s * η ≤ E * η + 3 * ‖u‖ * s := fun i => by
    obtain ⟨j₀, k₀, h1, h2, h3⟩ := RightAngledComparison.others i
    obtain ⟨E, E1, E2, E3⟩ := width_bound hR Fa.solid Fa.ends Fa.inside d0 F.foot u0 F.height hz z0 h1 h2 h3
    rw [← hs, ← hη] at E3
    refine ⟨E, fun j k h4 h5 h6 => ?_, E3⟩
    have same : ‖p j₀ - p k₀‖ ^ 2 = D j + D k ∧ ⟪p i, p j₀ - p k₀⟫ ^ 2 = (d k * D k - d j * D j) ^ 2 := by
      have cases : ∀ i j₀ k₀ j k : Fin 3, i ≠ j₀ → j₀ ≠ k₀ → i ≠ k₀ → i ≠ j → j ≠ k → i ≠ k → (j₀ = j ∧ k₀ = k) ∨ (j₀ = k ∧ k₀ = j) := by decide
      have g1 := (F.gram h4 h5 h6).1
      have g2 := (F.gram h6 h5.symm h4).1
      rcases cases i j₀ k₀ j k h1 h2 h3 h4 h5 h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨F.side h5 h6.symm h4.symm, ?_⟩
        rw [inner_sub_right, g1, g2]; ring
      · refine ⟨by rw [F.side h5.symm h4.symm h6.symm]; ring, ?_⟩
        rw [inner_sub_right, g1, g2]; ring
    rw [same.1] at E1 E2
    rw [same.2, (F.gram h4 h5 h6).2] at E2
    refine ⟨E1, ?_⟩
    rw [hΔ i j k h4 h5 h6]
    have s := dsum i j k h4 h5 h6
    obtain ⟨β, hβ⟩ : ∃ β, β = d j * (D i + D j) + d k * (D i + D k) - (d i * (1 - d i) * D i + d j * (1 - d j) * D j + d k * (1 - d k) * D k) := ⟨_, rfl⟩
    have e : (1 - d i) ^ 2 * (D i * D j + D j * D k + D k * D i) = (D j + D k) * β - (d k * D k - d j * D j) ^ 2 := by
      rw [hβ]
      have h : d i = 1 - d j - d k := by linarith
      rw [h]; ring
    rw [e, ← hβ]
    have e3 : ‖u‖ ^ 2 + d j * (D i + D j) + d k * (D i + D k) - (d i * (1 - d i) * D i + d j * (1 - d j) * D j + d k * (1 - d k) * D k) - ‖u‖ ^ 2 = β := by rw [hβ]; ring
    rw [e3] at E2
    linarith
  choose E E1 E3 using width
  -- the piercing numbers
  obtain ⟨c', hc⟩ : ∃ c : Fin 3 → ℝ, ∀ i, c i = q i i / (∑ l, q i l - 1) := ⟨_, fun _ => rfl⟩
  obtain ⟨c0, -⟩ := Below.piercing H (not_opens hN) hc
  have cs := Below.sum_le H.toCap (not_opens hN)
  simp only [← hc] at cs
  refine numbers_scaled (c := c') (Δ := η ^ 2 * s ^ 2) hbc D0 d0 F.sum c0 cs hΔ dsum s0 u0.le hW s2 le ge η0 rfl (fun i j k h1 h2 h3 => (E1 i j k h1 h2 h3).1)
    (fun i j k h1 h2 h3 => (E1 i j k h1 h2 h3).2) E3 fun j => ?_
  have row : ∀ i k, i ≠ j → j ≠ k → i ≠ k → 0 < ⟪g j, p i⟫ → d k * (1 - c' i - d k) * (η ^ 2 * s ^ 2) ≤ ‖u‖ ^ 2 * (D i + D j) := fun i k h1 h2 h3 pos => by
    have r := foot_row H hn hN B hp F h1 h2 h3 pos
    rw [← hΔ i j k h1 h2 h3] at r
    refine le_trans ?_ r
    have R0 := H.nums.height i
    have h4 : 1 - c' i ≤ q i k / (∑ l, q i l - 1) := by
      rw [hc, le_div_iff₀ R0, sub_mul, div_mul_cancel₀ _ R0.ne', RightAngledTipBounds.sum_three _ h1 h2 h3]
      linarith [B i j h1]
    have := (d0 k).le
    gcongr
  obtain ⟨i, k, h1, h2, h3⟩ := RightAngledComparison.others j
  rcases H.nums.not_both h1 h2 h3 (B i j h1.symm) with pos | pos
  · exact ⟨i, k, h1.symm, h3, h2, row i k h1.symm h3 h2 (by rw [hp]; exact pos)⟩
  · exact ⟨k, i, h3.symm, h1, h2.symm, row k i h3.symm h1 h2.symm (by rw [hp]; exact pos)⟩

/-- The tip is close to the side between the ends of two edges with an almost flat angle. -/
theorem close_to_side {v w : ℝ³} (h : ⟪v, w⟫ ≤ -(997 / 1000) * (‖v‖ * ‖w‖)) : ∃ r : ℝ, 50 * ‖v + r • (w - v)‖ ≤ ‖v - w‖ := by
  obtain ⟨a, ha⟩ : ∃ a, a = ‖v‖ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ‖w‖ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = ⟪v, w⟫ := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; exact norm_nonneg _
  have b0 : 0 ≤ b := by rw [hb]; exact norm_nonneg _
  have cs := abs_real_inner_le_norm v w
  rw [← ha, ← hb, ← hg] at h cs
  have cs' := (abs_le.1 cs).1
  have ab := mul_nonneg a0 b0
  have s2 : ‖v - w‖ ^ 2 = a ^ 2 - 2 * g + b ^ 2 := by rw [norm_sub_sq_real, ha, hb, hg]
  rcases eq_or_ne (v - w) 0 with e | e
  · have e1 : v = w := sub_eq_zero.1 e
    refine ⟨0, ?_⟩
    have h1 : g = a ^ 2 := by rw [hg, ← e1, real_inner_self_eq_norm_sq, ha]
    have h2 : b = a := by rw [hb, ha, e1]
    rw [h1, h2] at h
    have h3 : a = 0 := by nlinarith [sq_nonneg a]
    rw [zero_smul, add_zero, ← ha, h3, mul_zero]; exact norm_nonneg _
  have s0 : 0 < a ^ 2 - 2 * g + b ^ 2 := by rw [← s2]; exact pow_pos (norm_pos_iff.2 e) 2
  obtain ⟨r, hr⟩ : ∃ r, r = (a ^ 2 - g) / (a ^ 2 - 2 * g + b ^ 2) := ⟨_, rfl⟩
  have hr' : r * (a ^ 2 - 2 * g + b ^ 2) = a ^ 2 - g := by rw [hr]; exact div_mul_cancel₀ _ s0.ne'
  refine ⟨r, le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  have e1 : ‖v + r • (w - v)‖ ^ 2 = a ^ 2 - r * (a ^ 2 - g) := by
    rw [← real_inner_self_eq_norm_sq]
    have h1 : ⟪v, v⟫ = a ^ 2 := by rw [real_inner_self_eq_norm_sq, ha]
    have h2 : ⟪w, w⟫ = b ^ 2 := by rw [real_inner_self_eq_norm_sq, hb]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm v w, h1, h2, ← hg]
    linear_combination r * hr'
  rw [mul_pow, s2, e1]
  refine le_of_mul_le_mul_right ?_ s0
  have e2 : (a ^ 2 - r * (a ^ 2 - g)) * (a ^ 2 - 2 * g + b ^ 2) = (a * b) ^ 2 - g ^ 2 := by linear_combination -(a ^ 2 - g) * hr'
  have h1 : (997 / 1000 * (a * b)) ^ 2 ≤ g ^ 2 := by
    rw [← neg_sq g]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 : 1997 / 500 * (a * b) ≤ a ^ 2 - 2 * g + b ^ 2 := by linarith [sq_nonneg (a - b)]
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  have h4 := sq_nonneg (a * b)
  rw [mul_assoc, e2]
  linarith

theorem _root_.MinimalityExtra.cappedOctahedronWithAFlatAngleAtTheTip : CappedOctahedronWithAFlatAngleAtTheTip := by
  intro x q ten hq B a b h
  obtain ⟨r, hr⟩ := close_to_side h
  have mem : ∀ l, ![x 0, x 1, x 2] l ∈ affineSpan ℝ {x 0, x 1, x 2} := fun l => subset_affineSpan ℝ _ (by fin_cases l <;> simp)
  refine cappedOctahedronWithASideOfFiftyHeights x q ten hq B _ (AffineSubspace.smul_vsub_vadd_mem _ r (mem b) (mem a) (mem a)) a b ?_
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at hr
  rw [vsub_eq_sub, vadd_eq_add, norm_sub_rev (x 6)]
  convert hr using 3
  abel

/-! ## Examples -/

open ShortTipEdge

/-- The conditions of `FootCoordinateAndCoordinates` can be satisfied by the SeptopertM18, if the solids around it are not locally Rupert. -/
example (h : RightSolidsAroundSeptM18AreNotLocally) : let x := RightAngledTipBounds.exampleM18
    ∃ (q : Fin 3 → Fin 3 → ℝ) (d : Fin 3 → ℝ) (u : ℝ³), (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) ∧ (∀ i l, i ≠ l → q i l < 1) ∧ ¬ IsLocallyRupert (univ.image x) ∧
      ∑ l, d l = 1 ∧ u = ∑ l, d l • (![x 0, x 1, x 2] l - x 6) ∧ ∀ l, ⟪u, ![x 0, x 1, x 2] l - x 6⟫ = ‖u‖ ^ 2 := by
  obtain ⟨ten, ⟨q, hq, B⟩, hN⟩ := AcuteBase.exampleM18_conditions_below h
  obtain ⟨t, f, g, H⟩ := exists_solid (AcuteBase.nine_of_ten ten) hq
  obtain ⟨d, D, u, F, -⟩ := exists_foot H rfl
  exact ⟨q, d, u, hq, B, hN, F.sum, F.foot, F.height⟩

/-- The conditions of `CappedOctahedronWithASideOfFiftyHeights` can be satisfied. -/
example : IsRupert (univ.image flatExample) := by
  refine cappedOctahedronWithASideOfFiftyHeights flatExample _ flatExample_faces flatExample_coordinates flatExample_below (flatExample 2) (subset_affineSpan ℝ _ (by simp)) 0 1 ?_
  have h2 : ‖flatExample 6 - flatExample 2‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [flatExample]
  have h0 : 120 ≤ ‖flatExample 0 - flatExample 1‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine Real.le_sqrt_of_sq_le ?_
    simp [flatExample]; norm_num
  show 50 * ‖flatExample 6 - flatExample 2‖ ≤ ‖flatExample 0 - flatExample 1‖
  linarith

/-- The conditions of `CappedOctahedronWithAFlatAngleAtTheTip` can be satisfied. -/
example : IsRupert (univ.image flatExample) := by
  refine cappedOctahedronWithAFlatAngleAtTheTip flatExample _ flatExample_faces flatExample_coordinates flatExample_below 0 1 ?_
  have h0 : ‖flatExample 0 - flatExample 6‖ ≤ 1001 / 10 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    simp [flatExample]; norm_num
  have h1 : ‖flatExample 1 - flatExample 6‖ ≤ 2001 / 100 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    simp [flatExample]; norm_num
  have h2 : ⟪flatExample 0 - flatExample 6, flatExample 1 - flatExample 6⟫ = -(9999 / 5) := by
    simp [flatExample, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  show ⟪flatExample 0 - flatExample 6, flatExample 1 - flatExample 6⟫ ≤ -(997 / 1000) * (‖flatExample 0 - flatExample 6‖ * ‖flatExample 1 - flatExample 6‖)
  rw [h2]
  linarith [mul_le_mul h0 h1 (norm_nonneg _) (by norm_num)]

end MinimalityExtra.FlatOverTheBase

/-- info: 'MinimalityExtra.footCoordinateAndCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.footCoordinateAndCoordinates

/-- info: 'MinimalityExtra.cappedOctahedronWithASideOfFiftyHeights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.cappedOctahedronWithASideOfFiftyHeights

/-- info: 'MinimalityExtra.cappedOctahedronWithAFlatAngleAtTheTip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.cappedOctahedronWithAFlatAngleAtTheTip
