module

public import MinimalityExtra.ChippedNear
public import MinimalityExtra.ChippedNopertsStatements
public import MinimalityExtra.ThreefoldFits
public import MinimalityExtra.CompactFamily
public import ChippedM18.Model

/-!
# The Noperts near the Chipped M18

`chippedM18FamilyOfNoperts`: `ChippedM18FamilyOfNoperts`, from the three facts about the Chipped M18 in `ChippedNear.lean`.

`fitsOnlyTrivially_of_nearTrivial`: the first of these facts, in the form in which the certificates of `Pipeline` give it.

`eq_of_similar`: the solids that differ only in `N` are not similar. The longest distance of two vertices is `√2 N` times the length of the edges at the
apex, and the shortest one is proportional to `1 - N`.
-/

@[expose] public section

open scoped RealInnerProductSpace Matrix Similar

namespace MinimalityExtra.ChippedNear

open Robust ThreefoldNear

/-! ### The edges with rational coordinates -/

/-- The product of two edges, if `(a, 2, 2)` is an edge. -/
noncomputable def product (a : ℝ) : ℝ := (4 * a + 4) / (a ^ 2 + 8)

theorem edge_eq {a : ℝ} (h1 : -4 ≤ a) (h2 : a ≤ 2) (k : Fin 3) :
    (![!₂[a, 2, 2], !₂[2, a, 2], !₂[2, 2, a]] : Fin 3 → ℝ³) k = √(a ^ 2 + 8) • chippedEdge (product a) k := by
  have hp : 0 < a ^ 2 + 8 := by positivity
  have hL : √(a ^ 2 + 8) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have e1 : √(1 + 2 * product a) = (a + 4) / √(a ^ 2 + 8) := by
    rw [show 1 + 2 * product a = (a + 4) ^ 2 / (a ^ 2 + 8) by unfold product; field_simp; ring, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have e2 : √(1 - product a) = (2 - a) / √(a ^ 2 + 8) := by
    rw [show 1 - product a = (2 - a) ^ 2 / (a ^ 2 + 8) by unfold product; field_simp; ring, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by linarith)]
  ext r
  simp only [chippedEdge, e1, e2]
  fin_cases k <;> fin_cases r <;> simp <;> field_simp <;> ring

theorem family_scaled {a : ℝ} (h1 : -4 ≤ a) (h2 : a ≤ 2) (x z τ ν N : ℝ) (i : Fin 19) :
    chippedM18Family a x z τ ν N i = √(a ^ 2 + 8) • chippedFamily (product a) x z τ ν N i := by
  have h := edge_eq h1 h2
  have e : chippedM18Family a x z τ ν N i = atEdges ![!₂[a, 2, 2], !₂[2, a, 2], !₂[2, 2, a]] (chippedCoord x z τ ν N i) := by
    fin_cases i <;> rfl
  rw [e, atEdges, h, h, h, chippedFamily, atEdges]
  module

theorem abs_product_le (a : ℝ) : |product a| ≤ |a + 1| := by
  have hp : 0 < a ^ 2 + 8 := by positivity
  rw [product, abs_div, abs_of_pos hp, div_le_iff₀ hp, show 4 * a + 4 = 4 * (a + 1) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  nlinarith [abs_nonneg (a + 1), sq_nonneg a]

theorem product_nonpos (a : ℝ) : product a ≤ 0 ↔ a ≤ -1 := by
  have hp : 0 < a ^ 2 + 8 := by positivity
  rw [product, div_le_iff₀ hp, zero_mul]
  constructor <;> intro h <;> linarith

theorem image_scaled {a : ℝ} (h1 : -4 ≤ a) (h2 : a ≤ 2) (x z τ ν N : ℝ) : Finset.univ.image (chippedM18Family a x z τ ν N) =
    (Finset.univ.image (chippedFamily (product a) x z τ ν N)).image (√(a ^ 2 + 8) • ·) := by
  rw [Finset.image_image]
  exact Finset.image_congr fun i _ => family_scaled h1 h2 x z τ ν N i

theorem isRupert_scaled {a : ℝ} (h1 : -4 ≤ a) (h2 : a ≤ 2) (x z τ ν N : ℝ) : IsRupert (Finset.univ.image (chippedM18Family a x z τ ν N)) ↔
    IsRupert (Finset.univ.image (chippedFamily (product a) x z τ ν N)) := by
  have hL : √(a ^ 2 + 8) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [image_scaled h1 h2]
  refine ⟨fun h => ?_, fun h => CompactFamily.isRupert_image_smul hL h⟩
  have := CompactFamily.isRupert_image_smul (inv_ne_zero hL) h
  rwa [Finset.image_image, show ((√(a ^ 2 + 8))⁻¹ • ·) ∘ (√(a ^ 2 + 8) • ·) = (id : ℝ³ → ℝ³) from funext fun y => inv_smul_smul₀ hL y, Finset.image_id] at this

theorem not_coplanar_scaled {a x z τ ν N : ℝ} (ha : |a + 1| < 1 / 10000) (hN : |N - 53 / 54| < 1 / 10000) :
    ¬ Coplanar ℝ ((Finset.univ.image (chippedM18Family a x z τ ν N) : Finset ℝ³) : Set ℝ³) := by
  rw [abs_lt] at ha hN
  have m : ∀ i, chippedM18Family a x z τ ν N i ∈ Finset.univ.image (chippedM18Family a x z τ ν N) := fun i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine Noperts.not_coplanar_of_det3_ne_zero (m 5) (m 0) (m 12) (m 13) ?_
  have e : Noperts.det3 (chippedM18Family a x z τ ν N 0 - chippedM18Family a x z τ ν N 5)
      (chippedM18Family a x z τ ν N 12 - chippedM18Family a x z τ ν N 5) (chippedM18Family a x z τ ν N 13 - chippedM18Family a x z τ ν N 5) =
      N ^ 3 * ((2 - a) ^ 2 * (a + 4)) := by
    simp [chippedM18Family, Noperts.det3, Matrix.det_fin_three]; ring
  rw [e]
  have h1 : 0 < N := by linarith
  have h2 : 0 < 2 - a := by linarith
  have h3 : 0 < a + 4 := by linarith
  positivity

/-! ### Solids with different `N` are not similar -/

/-- The derivatives of the nine values with respect to `-N`. -/
def slope : Fin 9 → ℚ := ![0, -1, -7 / 6, 7 / 6, -119 / 33, 448 / 33, 14 / 3, 0, 0]

theorem val_line (w : ℝ) (l : Fin 9) : val (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54 - w) l = valQ l + slope l * w := by
  have e1 : chipY (1 / 7) (53 / 54 - w) = 7 / 324 + 7 / 6 * w := by unfold chipY; ring
  have e2 : chipS (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54 - w) = 301 / 891 + 602 / 33 * w := by unfold chipS; ring
  have e3 : chipH (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54 - w) = 7 / 81 + 14 / 3 * w := by unfold chipH; rw [e2]; ring
  simp only [val, e1, e2, e3]
  fin_cases l <;> simp [valQ, slope] <;> ring

/-- The square of the distance of two vertices is `9 (c₀ + c₁ w + c₂ w²)` for `N = 53/54 - w`. -/
def coeff (i j : Fin 19) : ℚ × ℚ × ℚ :=
  let d := fun k => valQ (lab i k) - valQ (lab j k)
  let e := fun k => slope (lab i k) - slope (lab j k)
  (d 0 * d 0 + d 1 * d 1 + d 2 * d 2, 2 * (d 0 * e 0 + d 1 * e 1 + d 2 * e 2), e 0 * e 0 + e 1 * e 1 + e 2 * e 2)

theorem dist_sq (w : ℝ) (i j : Fin 19) : dist (chippedM18Family (-1) (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54 - w) i)
    (chippedM18Family (-1) (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54 - w) j) ^ 2 =
      9 * ((coeff i j).1 + (coeff i j).2.1 * w + (coeff i j).2.2 * w ^ 2) := by
  have hs := sym_chippedEdge (g := 0) (by norm_num) (by norm_num)
  have h9 : √((-1 : ℝ) ^ 2 + 8) = 3 := by rw [show (-1 : ℝ) ^ 2 + 8 = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have h0 : product (-1) = 0 := by norm_num [product]
  have key : ∀ a b c : ℝ, ⟪a • chippedEdge 0 0 + b • chippedEdge 0 1 + c • chippedEdge 0 2, a • chippedEdge 0 0 + b • chippedEdge 0 1 + c • chippedEdge 0 2⟫ =
      a * a + b * b + c * c := fun a b c => by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hs _ _]
    simp
  rw [dist_eq_norm, family_scaled (by norm_num) (by norm_num), family_scaled (by norm_num) (by norm_num), h9, h0, ← smul_sub, norm_smul, mul_pow, Real.norm_ofNat,
    ← real_inner_self_eq_norm_sq, family_eq, family_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [val_line]
  rw [show ∀ (a b c a' b' c' : ℝ) (p q r : ℝ³), a • p + b • q + c • r - (a' • p + b' • q + c' • r) = (a - a') • p + (b - b') • q + (c - c') • r from
    fun a b c a' b' c' p q r => by module, key]
  simp only [coeff]
  push_cast
  ring

/-- `c₀ + c₁ w + c₂ w²` is not negative for `|w| ≤ 1/2000`. -/
def Nonneg (c : ℚ × ℚ × ℚ) : Prop := |c.2.1| / 2000 + |c.2.2| / 4000000 ≤ c.1

instance (c : ℚ × ℚ × ℚ) : Decidable (Nonneg c) := inferInstanceAs (Decidable (_ ≤ _))

theorem Nonneg.le {c : ℚ × ℚ × ℚ} (h : Nonneg c) {w : ℝ} (hw : |w| ≤ 1 / 2000) : 0 ≤ (c.1 : ℝ) + c.2.1 * w + c.2.2 * w ^ 2 := by
  have h' : |(c.2.1 : ℝ)| / 2000 + |(c.2.2 : ℝ)| / 4000000 ≤ c.1 := by exact_mod_cast h
  have a1 := (abs_le.1 (ChippedRupert.abs_mul_le (le_refl |(c.2.1 : ℝ)|) hw)).1
  have a2 : |w ^ 2| ≤ 1 / 4000000 := by
    rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg w) hw 2).trans (by norm_num)
  have a3 := (abs_le.1 (ChippedRupert.abs_mul_le (le_refl |(c.2.2 : ℝ)|) a2)).1
  linarith

/-- The vertices `0` and `12` have the longest distance, for all `N`. -/
theorem long_Q : ∀ i j, Nonneg (coeff 0 12 - coeff i j) := by decide +kernel
/-- The vertices `0` and `1` have the shortest distance. -/
theorem short_Q : ∀ i j, i ≠ j → Nonneg (coeff i j - coeff 0 1) := by decide +kernel

theorem coeff_long : coeff 0 12 = (2 * (53 / 54) ^ 2, -(2 * (53 / 27)), 2) := by decide +kernel
theorem coeff_short : coeff 0 1 = (25 / 18 / 54 ^ 2, 25 / 18 / 27, 25 / 18) := by decide +kernel

theorem dist_long (w : ℝ) : dist (chippedM18Family (-1) (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54 - w) 0)
    (chippedM18Family (-1) (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54 - w) 12) ^ 2 = 18 * (53 / 54 - w) ^ 2 := by
  rw [dist_sq, coeff_long]; push_cast; ring

theorem dist_short (w : ℝ) : dist (chippedM18Family (-1) (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54 - w) 0)
    (chippedM18Family (-1) (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54 - w) 1) ^ 2 = 25 / 2 * (1 / 54 + w) ^ 2 := by
  rw [dist_sq, coeff_short]; push_cast; ring

theorem dist_le {w : ℝ} (hw : |w| ≤ 1 / 2000) (i j : Fin 19) : dist (chippedM18Family (-1) (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54 - w) i)
    (chippedM18Family (-1) (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54 - w) j) ^ 2 ≤ 18 * (53 / 54 - w) ^ 2 := by
  have := (long_Q i j).le hw
  rw [← dist_long, dist_sq, dist_sq]
  simp only [Prod.fst_sub, Prod.snd_sub, Rat.cast_sub] at this
  linarith

theorem le_dist {w : ℝ} (hw : |w| ≤ 1 / 2000) {i j : Fin 19} (hij : i ≠ j) : 25 / 2 * (1 / 54 + w) ^ 2 ≤
    dist (chippedM18Family (-1) (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54 - w) i) (chippedM18Family (-1) (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54 - w) j) ^ 2 := by
  have := (short_Q i j hij).le hw
  rw [← dist_short, dist_sq, dist_sq]
  simp only [Prod.fst_sub, Prod.snd_sub, Rat.cast_sub] at this
  linarith

/-- If a solid is similar to another one, then its chips are not deeper. -/
theorem le_of_similar {w w' : ℝ} (hw : |w| ≤ 1 / 2000) (hw' : |w'| ≤ 1 / 2000) {σ : Equiv.Perm (Fin 19)}
    (h : chippedM18Family (-1) (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54 - w) ∼ chippedM18Family (-1) (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54 - w') ∘ σ) :
    w' ≤ w := by
  obtain ⟨r, -, hr⟩ := similar_iff_exists_dist_eq.1 h
  have hr' := fun i j => congrArg (· ^ 2) (hr i j)
  simp only [mul_pow, Function.comp] at hr'
  have h1 := hr' 0 12
  have h2 := hr' 0 1
  rw [dist_long] at h1
  rw [dist_short] at h2
  have h3 := mul_le_mul_of_nonneg_left (dist_le hw' (σ 0) (σ 12)) (sq_nonneg (r : ℝ))
  have h4 := mul_le_mul_of_nonneg_left (le_dist hw' (σ.injective.ne (by decide : (0 : Fin 19) ≠ 1))) (sq_nonneg (r : ℝ))
  rw [abs_le] at hw hw'
  have r0 : (0 : ℝ) ≤ r := r.2
  have k1 : 53 / 54 - w ≤ r * (53 / 54 - w') := le_of_sq_le_sq (by rw [mul_pow]; linarith) (mul_nonneg r0 (by linarith))
  have k2 : r * (1 / 54 + w') ≤ 1 / 54 + w := le_of_sq_le_sq (by rw [mul_pow]; linarith) (by linarith)
  have k3 := mul_le_mul_of_nonneg_right k1 (by linarith : 0 ≤ 1 / 54 + w')
  have k4 := mul_le_mul_of_nonneg_right k2 (by linarith : 0 ≤ 53 / 54 - w')
  linarith

/-- **No two of the solids that differ only in `N` are similar**, whatever the order of the vertices. -/
theorem eq_of_similar {N N' : ℝ} (hN : |N - 53 / 54| ≤ 1 / 2000) (hN' : |N' - 53 / 54| ≤ 1 / 2000) {σ : Equiv.Perm (Fin 19)}
    (h : chippedM18Family (-1) (64 / 81) (22 / 81) 0 (1 / 7) N ∼ chippedM18Family (-1) (64 / 81) (22 / 81) 0 (1 / 7) N' ∘ σ) : N = N' := by
  obtain ⟨w, rfl⟩ : ∃ w, N = 53 / 54 - w := ⟨53 / 54 - N, by ring⟩
  obtain ⟨w', rfl⟩ : ∃ w, N' = 53 / 54 - w := ⟨53 / 54 - N', by ring⟩
  have hw : |w| ≤ 1 / 2000 := by rwa [sub_sub_cancel_left, abs_neg] at hN
  have hw' : |w'| ≤ 1 / 2000 := by rwa [sub_sub_cancel_left, abs_neg] at hN'
  have h' : chippedM18Family (-1) (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54 - w') ∼
      chippedM18Family (-1) (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54 - w) ∘ (σ⁻¹ : Equiv.Perm (Fin 19)) := by
    obtain ⟨r, h0, hr⟩ := similar_iff_exists_dist_eq.1 h.symm
    refine similar_iff_exists_dist_eq.2 ⟨r, h0, fun i j => ?_⟩
    simpa using hr (σ⁻¹ i) (σ⁻¹ j)
  rw [le_antisymm (le_of_similar hw' hw h') (le_of_similar hw hw' h)]

/-! ### The result -/

/-- **The Noperts near the Chipped M18**, given three facts about it: it has only the trivial fits, even with contact, it is rigid to first order at all
views except along the edges at the apex and along the mirror normals, and the condition `RigidAtMirror` holds at the mirror normals. -/
theorem chippedM18FamilyOfNoperts (hfit : FitsOnlyTrivially) (hrig : RigidOffSpecialViews) (hal : RigidAtMirror) : ChippedM18FamilyOfNoperts := by
  obtain ⟨ε, hε, hε1, H⟩ := not_isRupert_iff hfit hrig hal
  refine ⟨ε, hε, fun a x z τ ν N ha hx hz hτ hν hN => ⟨not_coplanar_scaled (ha.trans_le hε1) (hN.trans_le hε1), ?_⟩, fun N N' hN hN' ⟨σ, h⟩ =>
    eq_of_similar (by linarith) (by linarith) h⟩
  have h := abs_lt.1 (ha.trans_le hε1)
  rw [isRupert_scaled (by linarith) (by linarith), H _ _ _ _ _ _ ((abs_product_le a).trans_lt ha) hx hz hτ hν hN, product_nonpos]

/-! ### The trivial fits, from certificates -/

open Noperts Noperts.Pipeline ChippedM18

/-- The squares of the distances of the vertices from the axis point `0`. -/
def normQ (i : Fin 19) : ℚ := vertexQ i 0 * vertexQ i 0 + vertexQ i 1 * vertexQ i 1 + vertexQ i 2 * vertexQ i 2

/-- The far ends of the three edges at the apex. -/
def far : Fin 3 → Fin 19 := ![0, 12, 13]

theorem norm_vertex (i : Fin 19) : (toR3 (vertexQ i)).ofLp ⬝ᵥ (toR3 (vertexQ i)).ofLp = normQ i := by
  simp [toR3, dotProduct, Fin.sum_univ_three, normQ]

theorem edge_far (k : Fin 3) : chippedEdge 0 k = (32 / 27 * (54 / 53) : ℝ) • (poly.v (far k) - poly.v 5) := by
  ext r
  fin_cases k <;> fin_cases r <;> simp [chippedEdge, poly, toR3, vertexQ, far] <;> norm_num

/-- A linear symmetry of the Chipped M18 permutes the three edges at the apex. -/
theorem symmetry_edges {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsLinearSymmetry (Set.range poly.v) g) :
    ∃ π : Equiv.Perm (Fin 3), ∀ i, g.toEuclideanLin (chippedEdge 0 i) = chippedEdge 0 (π i) := by
  have hn : ∀ i, ∃ j, g.toEuclideanLin (poly.v i) = poly.v j ∧ normQ i = normQ j := by
    intro i
    obtain ⟨j, hj⟩ := hg.2 ⟨i, rfl⟩
    refine ⟨j, hj.symm, ?_⟩
    have h1 := dotProduct_mulVec_orthogonal hg.1 (poly.v i).ofLp
    have h2 : g *ᵥ (poly.v i).ofLp = (poly.v j).ofLp := congrArg (·.ofLp) hj.symm
    rw [h2] at h1
    have h3 := (norm_vertex j).symm.trans (h1.trans (norm_vertex i))
    exact_mod_cast h3.symm
  have h5 : g.toEuclideanLin (poly.v 5) = poly.v 5 := by
    obtain ⟨j, h1, h2⟩ := hn 5
    rw [h1, (by decide +kernel : ∀ j, normQ 5 = normQ j → j = 5) j h2]
  have h3 : ∀ i, ∃ k, g.toEuclideanLin (chippedEdge 0 i) = chippedEdge 0 k := by
    intro i
    obtain ⟨j, h1, h2⟩ := hn (far i)
    obtain ⟨k, rfl⟩ := (by decide +kernel : ∀ i j, normQ (far i) = normQ j → ∃ k, far k = j) i j h2
    exact ⟨k, by rw [edge_far, edge_far, map_smul, map_sub, h1, h5]⟩
  choose f hf using h3
  have hi : ∀ x y, ⟪g.toEuclideanLin x, g.toEuclideanLin y⟫ = ⟪x, y⟫ := fun x y => by
    rw [← inner_transpose, ← MinimalityExtra.tel_mul, (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hg.1]; simp
  have hs := sym_chippedEdge (g := 0) (by norm_num) (by norm_num)
  have hfi : Function.Injective f := fun i j hij => by
    by_contra h
    have h1 := hi (chippedEdge 0 i) (chippedEdge 0 j)
    rw [hf, hf, hs, hs, hij] at h1
    simp [h] at h1
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi), hf⟩

/-- **The Chipped M18 has only the trivial fits, if each fit of it is a trivial pose** in the sense of `Pipeline`. -/
theorem fitsOnlyTrivially_of_nearTrivial
    (h : ∀ p : MatrixPose, FitsWithin 0 p ChippedM18.solid → NearTrivial (Set.range poly.v) 0 p.innerRot.val p.outerRot.val) : FitsOnlyTrivially := by
  intro Ri hRi Ro hRo o hf
  have e : ∀ i, poly.v (id i) = !₂[-9 / 32, -9 / 32, -9 / 32] + (27 / 32 : ℝ) • chipped0 i := fun i =>
    Eq.trans (by ext k; fin_cases k <;> rfl) (chippedFamily_published i)
  exact ThreefoldFits.fits_of_shadowFits (P := poly) (fun _ => symmetry_edges) h hRi hRo
    (ThreefoldFits.shadowFits_of_affine Function.surjective_id e (fitsItself_hull_iff.1 hf))

end MinimalityExtra.ChippedNear
