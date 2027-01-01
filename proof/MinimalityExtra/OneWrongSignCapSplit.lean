module

public import MinimalityExtra.AltitudeExcess
public import MinimalityExtra.OneWrongSignRows
public import MinimalityExtra.RowsAtABaseEdge
public import MinimalityExtra.HeightsAlongABaseEdge
public import MinimalityExtra.CappedOctahedron.Statements4

/-!
# One normal of the wrong sign, and the top not higher at the second end of a base edge

`OneWrongSignBelowTheCap` is the statement. The view is on the line through `Q - P` and `Z - Q`, and the outline is the
pentagon of the tip, `x i`, `x (3 + k)`, `x (3 + i)`, `x k` (`MinimalityExtra.OneWrongSign.view`).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra

namespace CapSplit

open TipPiercing Below AcuteBase OneWrongSign

/-- The numeric core. Here `y` stands for `φ * (x - b * (g + z - 1) / l)`, `ρ` for `H / P0` and `lam` for `δ / L`. -/
theorem core {l z c b φ ρ lam y : ℝ} (l0 : 0 < l) (l1 : l < 1) (zc : z < c) (c0 : 0 ≤ c) (c1 : c < 1) (φ0 : 0 ≤ φ) (φl : 2 * φ < l) (b0 : 0 < b) (b1 : b < 1)
    (lam0 : 0 ≤ lam) (hρ : φ * b * (1 - lam) < l * ρ) (hy : l * y ≤ φ * b * (1 - z) - lam * (l - l * φ * (1 - c) - φ * b * z)) :
    0 < (1 - z - φ * (1 - c)) * ρ + φ * (1 - c) - y := by
  have z1 : z < 1 := zc.trans c1
  have φh : φ < 1 / 2 := by linarith
  have pc : φ * (1 - c) ≤ φ * (1 - z) := mul_le_mul_of_nonneg_left (by linarith) φ0
  have pb : φ * b ≤ φ := mul_le_of_le_one_right φ0 b1.le
  have A : 0 < 1 - z - φ * (1 - c) := by
    have : φ * (1 - z) ≤ 1 / 2 * (1 - z) := mul_le_mul_of_nonneg_right φh.le (by linarith)
    linarith
  have B : 0 < l - φ * b := by linarith
  have E : 0 < l - l * φ * (1 - c) - φ * b := by
    have h1 : φ * (1 - c) ≤ φ := mul_le_of_le_one_right φ0 (by linarith)
    have : l * (φ * (1 - c)) ≤ l * (1 / 2) := mul_le_mul_of_nonneg_left (h1.trans φh.le) l0.le
    linarith
  refine pos_of_mul_pos_right (a := l) ?_ l0.le
  rcases le_or_gt 1 ρ with r | r
  · have h1 := mul_nonneg (mul_nonneg l0.le A.le) (sub_nonneg.2 r)
    have h2 := mul_pos (sub_pos.2 z1) B
    have h3 : 0 ≤ lam * (l - l * φ * (1 - c) - φ * b * z) := by
      refine mul_nonneg lam0 ?_
      have : φ * b * z ≤ φ * b := by
        exact mul_le_of_le_one_right (mul_nonneg φ0 b0.le) z1.le
      linarith
    linarith
  · have h1 : 0 ≤ l * φ * (1 - c) * (1 - ρ) := mul_nonneg (mul_nonneg (mul_nonneg l0.le φ0) (by linarith)) (by linarith)
    have h2 := mul_lt_mul_of_pos_left hρ (sub_pos.2 z1)
    have h3 := mul_nonneg lam0 E.le
    linarith

/-- The inequalities for the Gram matrix. The rows of `x (3 + i)` and `x (3 + k)` are `(x, b, c)` and `(g, l, z)`, the number `η` is the piercing number of `x (3 + j)`, and `Γ` is the smaller of two quotients. -/
theorem numbers {x b c g l z η Γ A B C s u w : ℝ} (b0 : 0 < b) (b1 : b < 1) (c0 : 0 < c) (c1 : c < 1) (g1 : g < 1) (l0 : 0 < l) (l1 : l < 1)
    (z0 : 0 < z) (zc : z < c) (S0 : 0 < g + l - 1) (zl : 1 ≤ z + l) (I0 : 0 < x + b + c - 1) (η0 : 0 < η) (sum : x / (x + b + c - 1) + η + z / (g + l + z - 1) ≤ 1)
    (Γ0 : 0 ≤ Γ) (Γc : Γ * c ≤ x + b - 1) (Γη : Γ / (1 + Γ) < η)
    (A0 : 0 < A) (s0 : 0 ≤ s) (u0 : 0 ≤ u) (w0 : 0 ≤ w)
    (δ0 : 0 ≤ w - u) (v0 : 0 < A + s - w + u) (ZE : l * (B + s) - g * (A + s) - z * (w - u) ≤ 0)
    (lin : (x + b) * (w - u) ≤ Γ * (b * (B + s) - x * (A + s)))
    (t0 : 0 < b * (B + s) - x * (A + s) + (1 - c) * (w - u))
    (pier : 0 ≤ (1 - η - z / (g + l + z - 1)) * A - η * s + (1 - η - z / (g + l + z - 1) - z / (g + l + z - 1)) * u + η * w - z / (g + l + z - 1) * C)
    (D0 : 0 < A * C - u ^ 2) (alt : l * ((C + u) * s + (A + u) * w) ≤ (g + z - 1) * (A * C - u ^ 2))
    (UU : 0 ≤ (g + l - 1) * ((g + l - 1) * A - z * u) + z * (z * C - (g + l - 1) * u))
    {P0 Q0 R0 t j0 A1 B1 : ℝ} (hP : P0 = (g + l - 1) * A - z * u) (hQ : Q0 = -(g + l - 1) * s - z * w) (hR : R0 = z * C - (g + l - 1) * u)
    (ht : t = b * (B + s) - x * (A + s) + (1 - c) * (w - u)) (hj : j0 = l * (B + s) - g * (A + s) - z * (w - u) + (w - u))
    (hA : A1 = x * P0 + b * Q0 + (c - 1) * R0) (hB : B1 = g * P0 + l * Q0 + (z - 1) * R0) (pos : 0 < A1) :
    0 < P0 + (1 - l) * (A + s) ∧ 0 < t - j0 ∧ 0 < B1 * t - A1 * j0 := by
  obtain ⟨S, hS⟩ : ∃ S, S = g + l - 1 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = g + l + z - 1 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = w - u := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = A + s := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = B + s := ⟨_, rfl⟩
  have K0 : 0 < K := by linarith
  have L0 : 0 < L := by linarith
  have δ0' : 0 ≤ δ := by linarith
  have v0' : 0 < L - δ := by linarith
  have t0' : 0 < t := by rw [ht]; exact t0
  have m0 : 0 ≤ x + b - 1 := (mul_nonneg Γ0 c0.le).trans Γc
  -- the number `φ`
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = δ / t := ⟨_, rfl⟩
  have φt : φ * t = δ := by rw [hφ]; exact div_mul_cancel₀ _ t0'.ne'
  have φ0 : 0 ≤ φ := by rw [hφ]; exact div_nonneg δ0' t0'.le
  have G1 : 0 < 1 + Γ := by linarith
  have φΓ : φ ≤ Γ / (1 + Γ) := by
    rw [le_div_iff₀ G1, hφ, div_mul_eq_mul_div, div_le_iff₀ t0']
    have e : Γ * (b * (B + s) - x * (A + s)) = Γ * t - Γ * ((1 - c) * δ) := by rw [ht, hδ]; ring
    have h1 : (1 + Γ) * δ ≤ (x + b + (1 - c) * Γ) * δ := mul_le_mul_of_nonneg_right (by linarith only [Γc]) δ0'
    rw [← hδ] at lin
    linarith only [lin, e, h1]
  have φη : φ < η := φΓ.trans_lt Γη
  have φp : φ < x / (x + b + c - 1) := by
    have mc : 0 < x + b - 1 + c := by linarith
    have h1 : Γ / (1 + Γ) ≤ (x + b - 1) / (x + b + c - 1) := by
      rw [div_le_div_iff₀ G1 I0]; linarith only [Γc]
    exact (φΓ.trans h1).trans_lt ((div_lt_div_iff_of_pos_right I0).2 (by linarith))
  obtain ⟨r, hr⟩ : ∃ r, r = z / (g + l + z - 1) := ⟨_, rfl⟩
  have rK : r * K = z := by rw [hr, ← hK]; exact div_mul_cancel₀ _ K0.ne'
  rw [← hr] at pier sum
  have rl : 1 - l < r := by
    rw [hr, lt_div_iff₀ (by rw [← hK]; exact K0)]
    have h1 : (1 - l) * l ≤ z * l := mul_le_mul_of_nonneg_right (by linarith) l0.le
    have h2 : (1 - l) * (g + l - 1) < (1 - l) * l := mul_lt_mul_of_pos_left (by linarith) (by linarith)
    linarith only [h1, h2]
  have φl : 2 * φ < l := by linarith
  -- the piercing point
  obtain ⟨H, hH⟩ : ∃ H, H = P0 - R0 := ⟨_, rfl⟩
  have Hv : η * K * (L - δ) ≤ H := by
    have h1 := mul_nonneg K0.le pier
    have e : K * ((1 - η - r) * A - η * s + (1 - η - r - r) * u + η * w - r * C) = H - η * K * (L - δ) := by
      rw [hH, hP, hR, hL, hδ]
      linear_combination (-A - 2 * u - C) * rK + (A + u) * hK
    linarith only [h1, e]
  have H0 : 0 < H := lt_of_lt_of_le (mul_pos (mul_pos η0 K0) v0') Hv
  have P00 : 0 < P0 := by
    have h1 : 0 < z * H := mul_pos z0 H0
    have e : (g + l - 1) * ((g + l - 1) * A - z * u) + z * (z * C - (g + l - 1) * u) = (g + l - 1 + z) * P0 - z * H := by
      rw [hH, ← hP, ← hR]; ring
    refine pos_of_mul_pos_right (a := g + l - 1 + z) ?_ (by linarith)
    linarith only [h1, e, UU]
  have PSL : P0 ≤ S * L := by
    have h1 := mul_nonneg S0.le s0
    have h2 := mul_nonneg z0.le u0
    have e : S * L - P0 = (g + l - 1) * s + z * u := by rw [hS, hL, hP]; ring
    linarith only [h1, h2, e]
  have SlK : S < l * K := by
    have h1 : 0 < (1 - g) * (1 - l) := mul_pos (by linarith) (by linarith)
    have h2 : g * l ≤ K * l := mul_le_mul_of_nonneg_right (by linarith) l0.le
    linarith only [h1, h2, hS]
  have key : φ * b * (L - δ) * P0 < l * H * L := by
    have φb : φ * b ≤ φ := mul_le_of_le_one_right φ0 b1.le
    have h1 : φ * b * (L - δ) * P0 ≤ φ * b * (L - δ) * (S * L) := mul_le_mul_of_nonneg_left PSL (mul_nonneg (mul_nonneg φ0 b0.le) v0'.le)
    have h2 : φ * b * (L - δ) * (S * L) ≤ η * (L - δ) * (S * L) := by
      have : 0 ≤ S := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) v0'.le) (mul_nonneg this L0.le)
    have h3 : η * (L - δ) * (S * L) < η * (L - δ) * (l * K * L) := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right SlK L0) (mul_pos η0 v0')
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hv l0.le) L0.le
    linarith only [h1, h2, h3, h4]
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = H / P0 := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = δ / L := ⟨_, rfl⟩
  have ρP : ρ * P0 = H := by rw [hρ]; exact div_mul_cancel₀ _ P00.ne'
  have lL : lam * L = δ := by rw [hlam]; exact div_mul_cancel₀ _ L0.ne'
  have lam0 : 0 ≤ lam := by rw [hlam]; exact div_nonneg δ0' L0.le
  have cρ : φ * b * (1 - lam) < l * ρ := by
    refine lt_of_mul_lt_mul_right (a := L * P0) ?_ (mul_pos L0 P00).le
    have e1 : φ * b * (1 - lam) * (L * P0) = φ * b * (L - δ) * P0 := by rw [← lL]; ring
    have e2 : l * ρ * (L * P0) = l * H * L := by rw [← ρP]; ring
    rw [e1, e2]; exact key
  obtain ⟨y, hy⟩ : ∃ y, y = φ * (x - b * (g + z - 1) / l) := ⟨_, rfl⟩
  have ly : l * y = φ * (l * x - b * (g + z - 1)) := by rw [hy]; field_simp
  have cy : l * y ≤ φ * b * (1 - z) - lam * (l - l * φ * (1 - c) - φ * b * z) := by
    refine le_of_mul_le_mul_right (a := L) ?_ L0
    have h1 : l * M ≤ g * L + z * δ := by rw [hM, hL, hδ]; linarith only [ZE]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg φ0 b0.le)
    have e1 : φ * (b * M - x * L) = δ - φ * (1 - c) * δ := by
      have : t = b * M - x * L + (1 - c) * δ := by rw [ht, hM, hL, hδ]
      linear_combination φt - φ * this
    have e2 : (φ * b * (1 - z) - lam * (l - l * φ * (1 - c) - φ * b * z)) * L = φ * b * (1 - z) * L - δ * (l - l * φ * (1 - c) - φ * b * z) := by
      rw [← lL]; ring
    have e3 : l * y * L = φ * b * (l * M) - l * (φ * (b * M - x * L)) - φ * b * (g + z - 1) * L := by rw [ly]; ring
    rw [e2, e3, e1]
    linarith only [h2]
  have T := mul_pos (core l0 l1 zc c0.le c1 φ0 φl b0 b1 lam0 cρ cy) P00
  have T' : 0 < (1 - z - φ * (1 - c)) * H + φ * (1 - c) * P0 - y * P0 := by
    have e : ((1 - z - φ * (1 - c)) * ρ + φ * (1 - c) - y) * P0 = (1 - z - φ * (1 - c)) * H + φ * (1 - c) * P0 - y * P0 := by
      rw [← ρP]; ring
    linarith only [T, e]
  -- the altitude in the plane of `P`, `R`
  have N : l * (-Q0) ≤ (g + z - 1) * P0 := by
    refine le_of_mul_le_mul_left (a := A * C - u ^ 2) ?_ D0
    have RP : R0 ≤ P0 := by linarith
    have h1 : l * (A * w + u * s) * R0 ≤ l * (A * w + u * s) * P0 :=
      mul_le_mul_of_nonneg_left RP (mul_nonneg l0.le (add_nonneg (mul_nonneg A0.le w0) (mul_nonneg u0 s0)))
    have h2 := mul_le_mul_of_nonneg_right alt P00.le
    have e : (A * C - u ^ 2) * (l * (-Q0)) = l * (C * s + u * w) * P0 + l * (A * w + u * s) * R0 := by
      rw [hP, hQ, hR]; ring
    linarith only [h1, h2, e]
  have φb : φ * b < l := lt_of_le_of_lt (mul_le_of_le_one_right φ0 b1.le) (by linarith)
  have diff : 0 < B1 - φ * A1 := by
    have h1 : 0 ≤ (l - φ * b) * ((g + z - 1) * P0 / l - (-Q0)) := by
      refine mul_nonneg (by linarith) (sub_nonneg.2 ?_)
      rw [le_div_iff₀ l0]; linarith only [N]
    have e : B1 - φ * A1 = (1 - z - φ * (1 - c)) * H + φ * (1 - c) * P0 - y * P0 + (l - φ * b) * ((g + z - 1) * P0 / l - (-Q0)) := by
      rw [hA, hB, hH, hy]; field_simp; ring
    linarith only [h1, e, T']
  have jδ : j0 ≤ δ := by rw [hj, hδ]; linarith only [ZE]
  refine ⟨?_, ?_, ?_⟩
  · have := mul_pos (sub_pos.2 l1) L0
    rw [← hL]; linarith
  · have h1 : 2 * φ * t < 1 * t := mul_lt_mul_of_pos_right (by linarith) t0'
    linarith
  · have h1 := mul_le_mul_of_nonneg_left jδ pos.le
    have h2 := mul_pos diff t0'
    have e : (B1 - φ * A1) * t = B1 * t - A1 * δ := by rw [← φt]; ring
    linarith only [h1, h2, e]

/-- **The statement for normals with `⟪G l, p l⟫ = 1`.** -/
theorem normalized (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ)
    (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) (below : ∀ i l, i ≠ l → q i l < 1)
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (G : Fin 3 → ℝ³) (hG : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l))
    (h : ℝ³) (hh : IsOuterNormal x {3, 4, 5} h) (p : Fin 3 → ℝ³) (hp : ∀ l, p l = ![x 0, x 1, x 2] l - x 6)
    (one : ∀ l, ⟪G l, p l⟫ = 1) (nij : 0 < ⟪G i, p j⟫) (nik : 0 < ⟪G i, p k⟫) (nji : 0 < ⟪G j, p i⟫) (njk : 0 < ⟪G j, p k⟫) (nki : 0 < ⟪G k, p i⟫) (nkj : ⟪G k, p j⟫ ≤ 0)
    (hQP : ⟪h, p j - p i⟫ ≤ 0) (a0 : 0 < ⟪![x 3, x 4, x 5] i - x 6 - p k, ![x 3, x 4, x 5] k - x 6 - p j⟫) :
    IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  -- three sums of two coordinates are at least `1`
  have two : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c → 0 < ⟪G b, p a⟫ → 1 ≤ q a a + q a b := fun a b c hab hbc hac n => by
    by_contra s
    exact hN (locallyForTwoCoordinatesWithSumBelowOne x q faces hq below a b c hab hbc hac (not_le.1 s) (G b) (hG b) (.inl (by rw [← hp]; exact n.le)))
  have si := two i j k hij hjk hik nji
  have sj := two j i k hij.symm hik hjk nij
  have sk := two k j i hjk.symm hij.symm hik.symm njk
  obtain ⟨t, f, H⟩ := solid_of faces hq hG (fun l => by rw [← hp]; exact one l)
  have N := H.nums
  have inn : ∀ l m, prod x G l m = ⟪G l, p m⟫ := fun l m => by rw [hp]; rfl
  have cap : ∀ a, ![x 3, x 4, x 5] a - x 6 = q a i • p i + q a j • p j + q a k • p k := fun a => cap_expand hq p hp a i j k hij hjk hik
  have rows : ∀ a l, ∑ m, q a m * prod x G l m = q a i * ⟪G l, p i⟫ + q a j * ⟪G l, p j⟫ + q a k * ⟪G l, p k⟫ := fun a l => by
    rw [sum_three' _ hij hjk hik]; simp only [inn]
  have R : ∀ a, ∑ m, q a m = q a i + q a j + q a k := fun a => sum_three' _ hij hjk hik
  -- the normals: `z < c`
  have zc : q k k < q i k := by
    have e1 := N.face j i hij.symm
    have e2 := N.face j k hjk
    have e3 := N.face k i hik.symm
    have e4 := N.opposite k
    rw [rows, one] at e1 e2 e3 e4
    have I0 := N.height i
    have K0 := N.height k
    have P1 := N.pierce i k hik
    have P2 := N.pierce k i hik.symm
    rw [R] at I0 K0
    rw [R, R] at P1 P2
    by_contra hc
    rw [not_lt] at hc
    have key : (1 + -⟪G k, p j⟫ * ⟪G j, p k⟫) * (q i k - q k k) > (⟪G k, p i⟫ + -⟪G k, p j⟫ * ⟪G j, p i⟫) * (q k i - q i i) := by
      have h1 : q k i * ⟪G k, p i⟫ + q k j * ⟪G k, p j⟫ + q k k < q i i * ⟪G k, p i⟫ + q i j * ⟪G k, p j⟫ + q i k := by linarith only [e3, e4]
      have h2 : q k j - q i j = q i i * ⟪G j, p i⟫ + q i k * ⟪G j, p k⟫ - q k i * ⟪G j, p i⟫ - q k k * ⟪G j, p k⟫ := by linear_combination e2 - e1
      have h3 : ⟪G k, p j⟫ * (q k j - q i j) = ⟪G k, p j⟫ * (q i i * ⟪G j, p i⟫ + q i k * ⟪G j, p k⟫ - q k i * ⟪G j, p i⟫ - q k k * ⟪G j, p k⟫) := by rw [h2]
      linarith only [h1, h3]
    have v0 : 0 ≤ -⟪G k, p j⟫ := by linarith
    have lhs : (1 + -⟪G k, p j⟫ * ⟪G j, p k⟫) * (q i k - q k k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by have := mul_nonneg v0 njk.le; linarith) (by linarith)
    have gx : q k i < q i i := by
      by_contra g
      have : 0 ≤ (⟪G k, p i⟫ + -⟪G k, p j⟫ * ⟪G j, p i⟫) * (q k i - q i i) :=
        mul_nonneg (add_nonneg nki.le (mul_nonneg v0 nji.le)) (by linarith)
      linarith only [this, key, lhs]
    have h1 := mul_lt_mul'' P1 P2 (mul_nonneg (N.pos i i).le K0.le) (mul_nonneg (N.pos k k).le I0.le)
    have h2 : q i i * q k k < q k i * q i k := by
      refine lt_of_mul_lt_mul_right (a := (q i i + q i j + q i k - 1) * (q k i + q k j + q k k - 1)) ?_ (mul_pos I0 K0).le
      linarith only [h1]
    have h3 : q k i * q i k ≤ q i i * q i k := mul_le_mul_of_nonneg_right gx.le (N.pos i k).le
    have h4 : q i i * q i k ≤ q i i * q k k := mul_le_mul_of_nonneg_left hc (N.pos i i).le
    exact lt_irrefl _ (h2.trans_le (h3.trans h4))
  -- the angles
  have perm := (H.perm hij hjk hik).no_acute (top_perm hh i j k hij hjk hik) (below_perm hij hjk hik below) (not_perm hij hjk hik hN)
  have s0 : ⟪p i, p j⟫ ≤ 0 := by rw [hp, hp]; exact perm.1
  have u0 : ⟪p i, p k⟫ ≤ 0 := by rw [hp, hp]; exact perm.2.1
  have w0 : ⟪p j, p k⟫ ≤ 0 := by rw [hp, hp]; exact perm.2.2
  have pne : ∀ l, p l ≠ 0 := fun l e => by have := one l; rw [e, inner_zero_right] at this; exact zero_ne_one this
  have A0 : 0 < ⟪p i, p i⟫ := real_inner_self_pos.2 (pne i)
  have v0 : 0 < ⟪p j - p i, p k - p i⟫ := by
    have := (MinimalityExtra.baseIsAcuteForCoordinatesBelowOne x q faces hq below hN i j k hij hjk hik).2
    have e : ∀ a b, p a - p b = ![x 0, x 1, x 2] a - ![x 0, x 1, x 2] b := fun a b => by rw [hp, hp, sub_sub_sub_cancel_right]
    rwa [e, e]
  -- heights along the base edge
  have E : p j - p i = ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i := by rw [hp, hp, sub_sub_sub_cancel_right]
  have hGk : ⟪G k, p j - p i⟫ ≤ 0 := by rw [inner_sub_right]; linarith only [nkj, nki]
  have three := BaseEdgeHeights.three_heights_along x q faces hq below hN i j k hij hjk hik (p j - p i) E (G k) h (hG k) hh hGk hQP
  have along := (BaseEdgeHeights.heights_along x q faces hq below hN i j k hij hjk hik (p j - p i) E).2
  rw [← hp] at three along
  -- the smaller quotient
  have mx : 0 ≤ q i i + q i j - 1 := by linarith
  have my : 0 ≤ q j j + q j i - 1 := by linarith
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = min ((q i i + q i j - 1) / q i k) ((q j j + q j i - 1) / q j k) := ⟨_, rfl⟩
  have Γ0 : 0 ≤ Γ := by rw [hΓ]; exact le_min (div_nonneg mx (N.pos i k).le) (div_nonneg my (N.pos j k).le)
  have Γi : Γ * q i k ≤ q i i + q i j - 1 := (le_div_iff₀ (N.pos i k)).1 (hΓ.trans_le (min_le_left _ _))
  have Γj : Γ * q j k ≤ q j j + q j i - 1 := (le_div_iff₀ (N.pos j k)).1 (hΓ.trans_le (min_le_right _ _))
  have guard : (∃ n, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) n ∧ 0 ≤ ⟪n, p i⟫ ∧ q i i + q i j - 1 ≤ Γ * q i k) ∨
      (∃ n, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) n ∧ 0 ≤ ⟪n, p j⟫ ∧ q j j + q j i - 1 ≤ Γ * q j k) := by
    rcases min_choice ((q i i + q i j - 1) / q i k) ((q j j + q j i - 1) / q j k) with m | m
    · refine .inl ⟨G j, hG j, nji.le, ?_⟩
      rw [hΓ, m, div_mul_cancel₀ _ (N.pos i k).ne']
    · refine .inr ⟨G i, hG i, nij.le, ?_⟩
      rw [hΓ, m, div_mul_cancel₀ _ (N.pos j k).ne']
  have lin := (BaseEdgeRows.two_rows x q faces hq below hN i j k hij hjk hik (p i) (p j) (p k) (hp i) (hp j) (hp k)
    (G k) h (hG k) hh nki hGk hQP Γ guard).2
  -- the piercing numbers
  have J0 := N.height j
  rw [R] at J0
  have η0 : 0 < q j j / (q j i + q j j + q j k - 1) := div_pos (N.pos j j) J0
  have sum := Below.sum_le H.toCap (not_opens hN)
  rw [sum_three' _ hij hjk hik, R, R, R] at sum
  have Γη : Γ / (1 + Γ) < q j j / (q j i + q j j + q j k - 1) := by
    have h1 : Γ / (1 + Γ) ≤ (q j j + q j i - 1) / (q j i + q j j + q j k - 1) := by
      rw [div_le_div_iff₀ (by linarith) J0]; linarith only [Γj]
    exact h1.trans_lt ((div_lt_div_iff_of_pos_right J0).2 (by linarith only [below j i hij.symm]))
  have pier := pierce_row faces hq below hN (fun l => ∑ m, q l m - 1) (fun l => q l l / (∑ m, q l m - 1)) (fun _ => rfl) (fun _ => rfl) p hp i j k hij hjk hik
    _ _ _ _ _ rfl rfl rfl rfl rfl
  simp only [R] at pier
  -- the altitude in the plane of `p i`, `p k`
  have hg : 0 < (⟪p i, p i⟫ - ⟪p k, p i⟫) * ⟪G i, p k⟫ + (⟪p k, p k⟫ - ⟪p k, p i⟫) := by
    have h1 : 0 ≤ ⟪p k, p k⟫ := real_inner_self_nonneg
    have h2 := real_inner_comm (p i) (p k)
    have := mul_pos (show 0 < ⟪p i, p i⟫ - ⟪p k, p i⟫ by linarith) nik
    linarith
  have alt := altitude_any H hh hN below (p := p) (funext hp) (i := k) (j := i) (k := j) hik.symm hij hjk.symm rfl rfl hg
  -- the numbers
  have I0 := N.height i
  have K0 := N.height k
  rw [R] at I0 K0
  have S0 : 1 < q k i + q k j := by
    have P := Cap.one (H.perm (i := k) (j := i) (k := j) hik.symm hij hjk.symm).toCap (by rwa [image_perm hik.symm hij hjk.symm])
    exact P
  obtain ⟨U, hU⟩ : ∃ U, U = (q k i + q k j - 1) • p i + q k k • p k := ⟨_, rfl⟩
  have UU : 0 ≤ ⟪U, U⟫ := real_inner_self_nonneg
  have eik := real_inner_comm (p i) (p k)
  have eij := real_inner_comm (p i) (p j)
  have ejk := real_inner_comm (p j) (p k)
  simp only [hU, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, eik] at UU
  obtain ⟨X, hX⟩ : ∃ X, X = ![x 3, x 4, x 5] i - x 6 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ![x 3, x 4, x 5] k - x 6 := ⟨_, rfl⟩
  rw [← hX, ← hZ] at a0 three
  rw [← hX] at along
  have eX : X = q i i • p i + q i j • p j + q i k • p k := hX.trans (cap i)
  have eZ : Z = q k i • p i + q k j • p j + q k k • p k := hZ.trans (cap k)
  obtain ⟨a, ha⟩ : ∃ a, a = ⟪X - p k, Z - p j⟫ := ⟨_, rfl⟩
  rw [← ha] at a0
  have ZE := three.2.1
  have δ0 := three.1
  simp only [eX, eZ, inner_add_left, inner_sub_right, inner_sub_left, real_inner_smul_left, eik, eij, ejk] at ZE δ0 along lin v0 alt pier
  have main := numbers (x := q i i) (b := q i j) (c := q i k) (g := q k i) (l := q k j) (z := q k k) (η := q j j / (q j i + q j j + q j k - 1)) (Γ := Γ)
    (A := ⟪p i, p i⟫) (B := ⟪p j, p j⟫) (C := ⟪p k, p k⟫) (s := -⟪p i, p j⟫) (u := -⟪p i, p k⟫) (w := -⟪p j, p k⟫)
    (N.pos i j) (below i j hij) (N.pos i k) (below i k hik) (below k i hik.symm) (N.pos k j) (below k j hjk.symm)
    (N.pos k k) zc (by linarith) sk (by linarith) η0 sum Γ0 Γi Γη A0 (by linarith) (by linarith) (by linarith)
    (by linarith only [δ0]) (by linarith only [v0]) (by linarith only [ZE]) (by linarith only [lin]) (by linarith only [along, δ0])
    (by linarith only [pier]) (by linarith only [alt.1]) (by linarith only [alt.2]) (by linarith only [UU])
    (P0 := ⟪p i, U⟫) (Q0 := ⟪p j, U⟫) (R0 := ⟪p k, U⟫) (t := ⟪X - p k, p j - p i⟫) (j0 := ⟪Z - p k, p j - p i⟫) (A1 := ⟪X - p k, U⟫) (B1 := ⟪Z - p k, U⟫)
    (by rw [hU]; simp only [inner_add_right, real_inner_smul_right]; ring)
    (by rw [hU]; simp only [inner_add_right, real_inner_smul_right, eij]; ring)
    (by rw [hU]; simp only [inner_add_right, real_inner_smul_right, eik]; ring)
    (by rw [eX]; simp only [inner_add_left, inner_sub_right, inner_sub_left, real_inner_smul_left, eik, eij, ejk]; ring)
    (by rw [eZ]; simp only [inner_add_left, inner_sub_right, inner_sub_left, real_inner_smul_left, eik, eij, ejk]; ring)
    (by rw [eX]; simp only [inner_add_left, inner_sub_left, real_inner_smul_left]; ring)
    (by rw [eZ]; simp only [inner_add_left, inner_sub_left, real_inner_smul_left]; ring)
  have eU : U = (Z - p j) + (1 - q k j) • (p j - p i) := by rw [hU, eZ]; module
  have eA : ⟪X - p k, U⟫ = a + (1 - q k j) * ⟪X - p k, p j - p i⟫ := by rw [eU, inner_add_right, real_inner_smul_right, ha]
  have eB : ⟪Z - p k, U⟫ = ⟪Z - p k, Z - p j⟫ + (1 - q k j) * ⟪Z - p k, p j - p i⟫ := by rw [eU, inner_add_right, real_inner_smul_right]
  have t0 : 0 < ⟪X - p k, p j - p i⟫ := by
    rw [inner_sub_left]
    have := (BaseEdgeHeights.heights_along x q faces hq below hN i j k hij hjk hik (p j - p i) E).2
    rw [← hp, ← hX] at this
    linarith only [this]
  have l1 : 0 < 1 - q k j := by linarith only [below k j hjk.symm]
  obtain ⟨J, D, W⟩ := main (by rw [eA]; have := mul_pos l1 t0; linarith)
  -- the parameter of the view
  obtain ⟨tt, htt⟩ : ∃ tt, tt = ⟪X - p k, p j - p i⟫ := ⟨_, rfl⟩
  obtain ⟨jj, hjj⟩ : ∃ jj, jj = ⟪Z - p k, p j - p i⟫ := ⟨_, rfl⟩
  obtain ⟨bb, hbb⟩ : ∃ bb, bb = ⟪Z - p k, Z - p j⟫ := ⟨_, rfl⟩
  rw [eA, eB, ← htt, ← hjj, ← hbb] at W
  rw [← htt] at t0 D
  rw [← hjj] at D
  obtain ⟨m, hm⟩ : ∃ m, m = a - bb := ⟨_, rfl⟩
  have W' : m * tt < a * (tt - jj) := by rw [hm]; linarith only [W]
  have low : max (m / (tt - jj)) 0 < a / tt := by
    refine max_lt ?_ (div_pos a0 t0)
    rw [div_lt_div_iff₀ D t0]; exact W'
  obtain ⟨θ, θ1, θ2⟩ := exists_between low
  have θ0 : 0 < θ := lt_of_le_of_lt (le_max_right _ _) θ1
  have θa : θ * tt < a := (lt_div_iff₀ t0).1 θ2
  have θm : m < θ * (tt - jj) := (div_lt_iff₀ D).1 (lt_of_le_of_lt (le_max_left _ _) θ1)
  -- the view
  have gθ : 0 < q k i + θ := by linarith only [N.pos k i, θ0]
  obtain ⟨V, hV⟩ : ∃ V, V = (Z - p j) - θ • (p j - p i) := ⟨_, rfl⟩
  have eV : V = (q k i + θ) • p i - (1 - q k j + θ) • p j + q k k • p k := by rw [hV, eZ]; module
  obtain ⟨v, hv⟩ : ∃ v, v = (q k i + θ)⁻¹ • V := ⟨_, rfl⟩
  have sc : ∀ y : ℝ³, ⟪y, v⟫ = (q k i + θ)⁻¹ * ⟪y, V⟫ := fun y => by rw [hv, real_inner_smul_right]
  have pos : ∀ y : ℝ³, 0 < ⟪y, V⟫ → 0 < ⟪y, v⟫ := fun y hy => by rw [sc]; exact mul_pos (inv_pos.2 gθ) hy
  have lt : ∀ y y' : ℝ³, 0 < ⟪y' - y, V⟫ → ⟪y, v⟫ < ⟪y', v⟫ := fun y y' hy => by
    have := pos _ hy; rw [inner_sub_left] at this; linarith only [this]
  have Gn : ∀ l, ⟪G l, V⟫ = (q k i + θ) * ⟪G l, p i⟫ - (1 - q k j + θ) * ⟪G l, p j⟫ + q k k * ⟪G l, p k⟫ := fun l => by
    rw [eV, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
  have eZj := N.face j k hjk
  rw [rows, one] at eZj
  have ni : ⟪G j, v⟫ ≤ 0 := by
    rw [sc]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 gθ).le ?_
    rw [Gn, one]
    have b := N.below j i hij.symm
    rw [inn] at b
    have := mul_nonneg θ0.le (sub_nonneg.2 b.le)
    linarith only [this, eZj]
  have nj : 0 < ⟪G i, v⟫ := by
    refine pos _ ?_
    rw [Gn, one]
    have b := N.below i j hij
    rw [inn] at b
    have h1 := mul_pos (add_pos l1 θ0) (sub_pos.2 b)
    have h2 := mul_pos (N.pos k k) nik
    linarith only [h1, h2, S0]
  have nk : 0 < ⟪G k, v⟫ := by
    refine pos _ ?_
    rw [Gn, one]
    have h1 := mul_pos gθ nki
    have h2 := mul_nonpos_of_nonneg_of_nonpos (add_pos l1 θ0).le nkj
    linarith only [h1, h2, N.pos k k]
  have nh : 0 < ⟪h, v⟫ := by
    refine pos _ ?_
    have b : ⟪h, p j⟫ < ⟪h, Z⟫ := by
      have e1 : p j = x (![0, 1, 2] j) - x 6 := by rw [hp]; fin_cases j <;> rfl
      have e2 : Z = x (![3, 4, 5] k) - x 6 := by rw [hZ]; fin_cases k <;> rfl
      rw [e1, e2]
      exact less hh (i := ![3, 4, 5] k) (j := ![0, 1, 2] j) (by fin_cases k <;> simp) (by fin_cases k <;> fin_cases j <;> simp)
    have e : ⟪h, V⟫ = ⟪h, Z⟫ - ⟪h, p j⟫ - θ * ⟪h, p j - p i⟫ := by rw [hV, inner_sub_right, inner_sub_right, real_inner_smul_right]
    have := mul_nonpos_of_nonneg_of_nonpos θ0.le hQP
    linarith only [b, e, this]
  have J' : 0 < ⟪p i, v⟫ := by
    refine pos _ ?_
    have e : ⟪p i, V⟫ = ⟪p i, U⟫ + (1 - q k j) * (⟪p i, p i⟫ + -⟪p i, p j⟫) + θ * (⟪p i, p i⟫ + -⟪p i, p j⟫) := by
      rw [hV, eU]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right]; ring
    have := mul_pos θ0 (show 0 < ⟪p i, p i⟫ + -⟪p i, p j⟫ by linarith only [A0, s0])
    linarith only [J, e, this]
  have yV : ∀ y : ℝ³, ⟪y, V⟫ = ⟪y, Z - p j⟫ - θ * ⟪y, p j - p i⟫ := fun y => by rw [hV, inner_sub_right, real_inner_smul_right]
  have KE : ⟪p k, v⟫ < ⟪X, v⟫ := by
    refine lt _ _ ?_
    have e : ⟪X - p k, V⟫ = a - θ * tt := by rw [yV, ha, htt]
    linarith only [e, θa]
  have EF : ⟪X, v⟫ < ⟪Z, v⟫ := by
    refine lt _ _ ?_
    have e : ⟪Z - X, V⟫ = θ * (tt - jj) - m := by
      have d : Z - X = (Z - p k) - (X - p k) := by abel
      rw [d, inner_sub_left, yV, yV, ← hjj, ← hbb, ← ha, ← htt, hm]; ring
    linarith only [e, θm]
  have τ1 : (1 - q k j + θ) / (q k i + θ) ≤ 1 := by rw [div_le_one gθ]; linarith only [S0]
  have τ0 : 1 - q k j ≤ (1 - q k j + θ) / (q k i + θ) * q k i := by
    rw [div_mul_eq_mul_div, le_div_iff₀ gθ]
    have := mul_nonneg θ0.le (show 0 ≤ q k i - (1 - q k j) by linarith only [S0])
    linarith only [this]
  have hμ : q k k / (q k i + θ) * (q k j + q k i - 1) = q k k * (1 - (1 - q k j + θ) / (q k i + θ)) := by
    field_simp; ring
  refine hN (OneWrongSign.view x q faces hq j i k hij.symm hik hjk (below k j hjk.symm) _ _ τ0 τ1 hμ v ?_ G hG h hh ni nj nk nh ?_ ?_ ?_)
  · rw [← hp, ← hp, ← hp, hv, eV, smul_add, smul_sub, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ gθ.ne', one_smul, inv_mul_eq_div, inv_mul_eq_div]
  · rw [← hp]; exact J'
  · rw [← hp, ← hX]; exact KE
  · rw [← hX, ← hZ]; exact EF

end CapSplit

theorem oneWrongSignBelowTheCap : OneWrongSignBelowTheCap := by
  intro x q faces hq below i j k hij hjk hik G hG h hh p hp nij nik nji njk nki nkj hQP a0
  have pos : ∀ l, 0 < ⟪G l, p l⟫ := by
    have h0 : IsOuterNormal x {0, 4, 5} (G 0) := hG 0
    have h1 : IsOuterNormal x {1, 3, 5} (G 1) := hG 1
    have h2 : IsOuterNormal x {2, 3, 4} (G 2) := hG 2
    have a : 0 < ⟪G 0, x 0 - x 6⟫ := by simpa using TipPiercing.less h0 (i := 0) (j := 6) (by decide) (by decide)
    have b : 0 < ⟪G 1, x 1 - x 6⟫ := by simpa using TipPiercing.less h1 (i := 1) (j := 6) (by decide) (by decide)
    have c : 0 < ⟪G 2, x 2 - x 6⟫ := by simpa using TipPiercing.less h2 (i := 2) (j := 6) (by decide) (by decide)
    intro l
    rw [hp]; fin_cases l
    exacts [a, b, c]
  have sc : ∀ l y, ⟪(⟪G l, p l⟫)⁻¹ • G l, y⟫ = (⟪G l, p l⟫)⁻¹ * ⟪G l, y⟫ := fun l y => real_inner_smul_left _ _ _
  have m : ∀ l y, 0 < ⟪G l, y⟫ → 0 < ⟪(⟪G l, p l⟫)⁻¹ • G l, y⟫ := fun l y hy => by rw [sc]; exact mul_pos (inv_pos.2 (pos l)) hy
  refine CapSplit.normalized x q faces hq below i j k hij hjk hik (fun l => (⟪G l, p l⟫)⁻¹ • G l)
    (fun l => TipPiercing.scale (hG l) (inv_pos.2 (pos l))) h hh p hp (fun l => ?_) (m _ _ nij) (m _ _ nik) (m _ _ nji) (m _ _ njk) (m _ _ nki) ?_ hQP a0
  · rw [sc, inv_mul_cancel₀ (pos l).ne']
  · rw [sc]; exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 (pos k)).le nkj

/-- If the solid of `OneWrongSignBelowTheCap` is not locally Rupert, then the product in its last hypothesis is not positive. -/
theorem product_nonpos_of_oneWrongSignBelowTheCap (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ)
    (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) (below : ∀ i l, i ≠ l → q i l < 1)
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (G : Fin 3 → ℝ³) (hG : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l))
    (h : ℝ³) (hh : IsOuterNormal x {3, 4, 5} h) (p : Fin 3 → ℝ³) (hp : ∀ l, p l = ![x 0, x 1, x 2] l - x 6)
    (nij : 0 < ⟪G i, p j⟫) (nik : 0 < ⟪G i, p k⟫) (nji : 0 < ⟪G j, p i⟫) (njk : 0 < ⟪G j, p k⟫) (nki : 0 < ⟪G k, p i⟫) (nkj : ⟪G k, p j⟫ ≤ 0)
    (hQP : ⟪h, p j - p i⟫ ≤ 0) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) :
    ⟪![x 3, x 4, x 5] i - x 6 - p k, ![x 3, x 4, x 5] k - x 6 - p j⟫ ≤ 0 :=
  not_lt.1 fun a0 => hN (oneWrongSignBelowTheCap x q faces hq below i j k hij hjk hik G hG h hh p hp nij nik nji njk nki nkj hQP a0)

/-- The hypotheses of `OneWrongSignBelowTheCap` can hold together: the solid `OneWrongSign.example34` satisfies them for `i, j, k = 0, 1, 2`. -/
theorem oneWrongSignBelowTheCap_example : IsLocallyRupert (Finset.univ.image OneWrongSign.example34) := by
  obtain ⟨h, hh⟩ := OneWrongSign.example34_faces {3, 4, 5} (by decide)
  have a := TipPiercing.inner_eq hh (i := 3) (j := 4) (by decide) (by decide)
  have b := TipPiercing.inner_eq hh (i := 3) (j := 5) (by decide) (by decide)
  have c := TipPiercing.less hh (i := 3) (j := 6) (by decide) (by decide)
  have hQP : ⟪h, (![OneWrongSign.example34 0, OneWrongSign.example34 1, OneWrongSign.example34 2] 1 - OneWrongSign.example34 6) -
      (![OneWrongSign.example34 0, OneWrongSign.example34 1, OneWrongSign.example34 2] 0 - OneWrongSign.example34 6)⟫ ≤ 0 := by
    simp [OneWrongSign.example34, PiLp.inner_apply, Fin.sum_univ_three] at a b c ⊢
    linarith
  refine oneWrongSignBelowTheCap _ OneWrongSign.example34q OneWrongSign.example34_faces OneWrongSign.example34_coordinates ?_ 0 1 2 (by decide) (by decide) (by decide)
    OneWrongSign.example34G OneWrongSign.example34_normals h hh _ (fun _ => rfl) ?_ ?_ ?_ ?_ ?_ ?_ hQP ?_
  · intro i l hil
    fin_cases i <;> fin_cases l <;> first | exact absurd rfl hil | (norm_num [OneWrongSign.example34q])
  iterate 6 (rw [← OneWrongSign.example34_products]; norm_num [OneWrongSign.example34n])
  simp [OneWrongSign.example34, PiLp.inner_apply, Fin.sum_univ_three]
  norm_num

end MinimalityExtra

