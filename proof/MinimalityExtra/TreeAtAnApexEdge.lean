module

public import MinimalityExtra.TwoOutlinesAtAnEdge
public import MinimalityExtra.EdgeMeetsPlane

/-!
# A tree of outlines for a bipyramid

Proofs of `BipyramidWithAQuadrilateralAtARingEdgeIsLocallyRupert`, `BipyramidWithTheRingAndAQuadrilateralIsLocallyRupert`,
`BipyramidWithTheRingAndAnOutlineAtTwoApexesIsLocallyRupert` and `BipyramidWithAShortFourthCoordinateIsLocallyRupert`.

- `NegLex`, `cone`: A determinant with a side of an outline is a positive combination of the determinants for the two faces at this side.
- `atRingEdge`: The edge `34`.
- `FaceSigns`, `faceSigns`: The faces in coordinates.
- `ringStrict`, `quadStrict`, `apexClosed`: The three outlines.
- `ringAndQuad`: The first pair. `ringAndApexes`: The second pair.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TreeAtAnApexEdge

open _root_.MinimalityExtra.TwoOutlinesAtAnEdge
open _root_.MinimalityExtra.PairOfOutlines (turn det3_map)

/-! ### Signs to second order -/

/-- The first of the numbers `a`, `b`, `c` that is not zero is negative. -/
def NegLex (a b c : ℝ) : Prop := a < 0 ∨ a = 0 ∧ (b < 0 ∨ b = 0 ∧ c < 0)

theorem NegLex.of_neg {a b c : ℝ} (h : a < 0) : NegLex a b c := Or.inl h

theorem NegLex.comb {a1 a2 a3 b1 b2 b3 l n : ℝ} (A : NegLex a1 a2 a3) (B : NegLex b1 b2 b3) (l0 : 0 ≤ l) (n0 : 0 ≤ n) (p : 0 < l ∨ 0 < n) :
    NegLex (l * a1 + n * b1) (l * a2 + n * b2) (l * a3 + n * b3) := by
  have key : ∀ {x y : ℝ}, x ≤ 0 → y ≤ 0 → l * x + n * y ≤ 0 ∧ (l * x + n * y = 0 → (0 < l → x = 0) ∧ (0 < n → y = 0)) := by
    intro x y hx hy
    have h1 : l * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos l0 hx
    have h2 : n * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos n0 hy
    refine ⟨by linarith, fun h => ⟨fun q => ?_, fun q => ?_⟩⟩
    · exact (mul_eq_zero.1 (show l * x = 0 by linarith)).resolve_left q.ne'
    · exact (mul_eq_zero.1 (show n * y = 0 by linarith)).resolve_left q.ne'
  have le1 : ∀ {a b c : ℝ}, NegLex a b c → a ≤ 0 := fun h => h.elim le_of_lt fun h => h.1.le
  have le2 : ∀ {a b c : ℝ}, NegLex a b c → a = 0 → b ≤ 0 := fun h e => by
    rcases h with h | ⟨-, h | h⟩
    exacts [absurd e h.ne, h.le, h.1.le]
  have le3 : ∀ {a b c : ℝ}, NegLex a b c → a = 0 → b = 0 → c < 0 := fun h e e' => by
    rcases h with h | ⟨-, h | h⟩
    exacts [absurd e h.ne, absurd e' h.ne, h.2]
  obtain ⟨h1, z1⟩ := key (le1 A) (le1 B)
  rcases h1.lt_or_eq with h1 | h1
  · exact Or.inl h1
  refine Or.inr ⟨h1, ?_⟩
  -- a form with a positive weight vanishes at the first view
  have a0 : 0 < l → a1 = 0 := (z1 h1).1
  have b0 : 0 < n → b1 = 0 := (z1 h1).2
  obtain ⟨a2', a20, a30, ea2, ea3⟩ : ∃ a2' : ℝ, a2' ≤ 0 ∧ (0 < l → a2' = 0 → a3 < 0) ∧ l * a2 = l * a2' ∧ (0 < l → a2 = a2') := by
    rcases l0.lt_or_eq with q | q
    · exact ⟨a2, le2 A (a0 q), fun _ e => le3 A (a0 q) e, rfl, fun _ => rfl⟩
    · exact ⟨0, le_rfl, fun h => absurd q h.ne, by simp [← q], fun h => absurd q h.ne⟩
  obtain ⟨b2', b20, b30, eb2, eb3⟩ : ∃ b2' : ℝ, b2' ≤ 0 ∧ (0 < n → b2' = 0 → b3 < 0) ∧ n * b2 = n * b2' ∧ (0 < n → b2 = b2') := by
    rcases n0.lt_or_eq with q | q
    · exact ⟨b2, le2 B (b0 q), fun _ e => le3 B (b0 q) e, rfl, fun _ => rfl⟩
    · exact ⟨0, le_rfl, fun h => absurd q h.ne, by simp [← q], fun h => absurd q h.ne⟩
  rw [ea2, eb2]
  obtain ⟨h2, z2⟩ := key a20 b20
  rcases h2.lt_or_eq with h2 | h2
  · exact Or.inl h2
  refine Or.inr ⟨h2, ?_⟩
  have a3n : 0 < l → l * a3 < 0 := fun q => mul_neg_of_pos_of_neg q (a30 q ((z2 h2).1 q))
  have b3n : 0 < n → n * b3 < 0 := fun q => mul_neg_of_pos_of_neg q (b30 q ((z2 h2).2 q))
  have a3le : l * a3 ≤ 0 := l0.lt_or_eq.elim (fun q => (a3n q).le) fun q => by simp [← q]
  have b3le : n * b3 ≤ 0 := n0.lt_or_eq.elim (fun q => (b3n q).le) fun q => by simp [← q]
  rcases p with q | q
  · linarith [a3n q]
  · linarith [b3n q]

/-- **A side of an outline.** The faces at the side `e` have the third corners `a` and `b`, and `z` is a fourth point. The sign `τ` is that of the determinants which say that `z` is behind the two faces. -/
theorem cone {e a b z u y w : ℝ³} (τ : ℝ) (h0 : 0 < τ * det3 e a b) (h1 : 0 ≤ τ * det3 e a z) (h2 : 0 ≤ τ * det3 e z b)
    (h3 : 0 < τ * det3 e a z ∨ 0 < τ * det3 e z b)
    (A : NegLex (det3 e a u) (det3 e a y) (det3 e a w)) (B : NegLex (det3 e b u) (det3 e b y) (det3 e b w)) :
    NegLex (det3 e z u) (det3 e z y) (det3 e z w) := by
  have id : ∀ v : ℝ³, det3 e z v = (τ * det3 e z b) / (τ * det3 e a b) * det3 e a v + (τ * det3 e a z) / (τ * det3 e a b) * det3 e b v := by
    intro v
    have c : det3 e a b * det3 e z v = det3 e z b * det3 e a v + det3 e a z * det3 e b v := by simp only [det3]; ring
    have d0 : det3 e a b ≠ 0 := fun h => by simp [h] at h0
    have t0 : τ ≠ 0 := fun h => by simp [h] at h0
    field_simp
    linear_combination c
  rw [id u, id y, id w]
  exact NegLex.comb A B (div_nonneg h2 h0.le) (div_nonneg h1 h0.le) (h3.symm.imp (fun h => div_pos h h0) fun h => div_pos h h0)

/-- `strict2` for the orientation `-1`. -/
theorem strictNegLex {n : ℕ} {K : Fin 7 → ℝ³} {r : Fin (n + 1) → Fin 7} {u y w : ℝ³}
    (H : ∀ i j, j ≠ r i → j ≠ r (i + 1) → NegLex (det3 (K (r (i + 1)) - K (r i)) (K j - K (r i)) u)
      (det3 (K (r (i + 1)) - K (r i)) (K j - K (r i)) y) (det3 (K (r (i + 1)) - K (r i)) (K j - K (r i)) w)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Strict K r (-1) (u + t • y + t ^ 2 • w) := by
  refine strict2 fun i j h1 h2 => ?_
  simpa only [NegLex, neg_one_mul, neg_pos, neg_eq_zero] using H i j h1 h2

/-! ### The edge `34` -/

theorem atRingEdge {x : Fin 7 → ℝ³} {a b m i d f J c k : ℝ}
    (h5 : x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3))
    (h0 : x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3))
    (h1 : x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3))
    (hΔ : det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0)
    (a0 : 0 < a) (m0 : 0 < m) (J0 : 0 < J) (k0 : 0 < k) (i0 : 0 < i) (i1 : i < 1) (d0 : 0 < d) (fd : 1 - i + d ≤ f)
    (A1 : (1 - i) * k < f * (1 - J)) (A2 : (1 - f) * J < i * (1 - k)) (C1 : (1 - i) * m < f * (a - 1)) (C2 : 1 - f < i * (a - m)) :
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => A (x i)) := by
  intro A
  have f0 : 0 < f := by linarith
  obtain ⟨L, hx, hL⟩ := coords a0.ne' h5 h0 h1 hΔ
  obtain ⟨g, hg⟩ : ∃ g, g = a⁻¹ := ⟨_, rfl⟩
  rw [← hg] at hx
  have g0 : 0 < g := hg ▸ inv_pos.2 a0
  have ga : g * a = 1 := hg ▸ inv_mul_cancel₀ a0.ne'
  have C1' : (1 - i) * (m * g) < f * (1 - g) := by linear_combination (mul_lt_mul_of_pos_left C1 g0) + f * ga
  have C2' : (1 - f) * g < i * (1 - m * g) := by linear_combination (mul_lt_mul_of_pos_left C2 g0) + i * ga
  set K := pts g b m i d f J c k with hK
  set Δ := det3 (L !₂[1, 0, 0]) (L !₂[0, 1, 0]) (L !₂[0, 0, 1]) with hΔ'
  have dx : ∀ p q r s t u, det3 (x q - x p) (x s - x r) (x u - x t) = Δ * det3 (K q - K p) (K s - K r) (K u - K t) := by
    intro p q r s t u
    rw [hx p, hx q, hx r, hx s, hx t, hx u, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub,
      ← map_sub, ← map_sub, ← map_sub, det3_map]
  -- the other six points, and the quadrilateral `3 5 1 6`
  obtain ⟨y, hy⟩ : ∃ y : Fin 6 → ℝ³, y = ![x 0, x 1, x 2, x 3, x 5, x 6] := ⟨_, rfl⟩
  have img : (univ.image fun i => A (x i)) = univ.image fun i => A ((Fin.cons (x 4) y : Fin 7 → ℝ³) i) := by
    have e : (univ.image x) = univ.image (Fin.cons (x 4) y : Fin 7 → ℝ³) := by
      have : (Fin.cons (x 4) y : Fin 7 → ℝ³) = fun n => x (![4, 0, 1, 2, 3, 5, 6] n) := by
        funext n; fin_cases n <;> simp [hy]
      rw [this]
      have p : univ.image (![4, 0, 1, 2, 3, 5, 6] : Fin 7 → Fin 7) = univ := by decide
      change univ.image x = univ.image (x ∘ ![4, 0, 1, 2, 3, 5, 6])
      rw [← Finset.image_image, p]
    have := congrArg (fun s => s.image (fun p => A p)) e
    simpa only [Finset.image_image, Function.comp_def] using this
  rw [img]
  have e0 : y ((![3, 4, 1, 5] : Fin 4 → Fin 6) 0) = x 3 := by simp [hy]
  refine edgeThroughThePlaneOfItsShadowByDeterminants 6 y (x 4) ![3, 4, 1, 5] (if 0 < Δ then -1 else 1) le_rfl (by decide) (fun p q h1 h2 => ?_) ?_ A
  · have hs : (if 0 < Δ then -1 else 1) * Δ < (0:ℝ) := by
      split_ifs with h
      · simpa using h
      · have : Δ < 0 := lt_of_le_of_ne (not_lt.1 h) hL
        linarith
    have P : det3 (y ((![3, 4, 1, 5] : Fin 4 → Fin 6) (p + 1)) - y ((![3, 4, 1, 5] : Fin 4 → Fin 6) p)) (y q - y ((![3, 4, 1, 5] : Fin 4 → Fin 6) p)) (x 4 - x 3) / Δ < 0 := by
      have gm : 0 < g * m := mul_pos g0 m0
      have if1 : 0 < i + f - 1 := by linarith
      fin_cases p <;> fin_cases q <;> first
        | exact (h1 rfl).elim
        | exact (h2 rfl).elim
        | (simp only [hy, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]; rw [dx, mul_div_cancel_left₀ _ hL]; simp [hK, pts, det3] <;> linarith)
    rw [e0]
    have := mul_pos_of_neg_of_neg hs P
    rwa [mul_assoc, mul_div_cancel₀ _ hL] at this
  · have E : ∀ t, det3 (y ((![3, 4, 1, 5] : Fin 4 → Fin 6) 1) - y ((![3, 4, 1, 5] : Fin 4 → Fin 6) 2)) (y ((![3, 4, 1, 5] : Fin 4 → Fin 6) 3) - y ((![3, 4, 1, 5] : Fin 4 → Fin 6) 2)) (t - y ((![3, 4, 1, 5] : Fin 4 → Fin 6) 2)) = det3 (x 5 - x 1) (x 6 - x 1) (t - x 1) := fun t => by simp [hy]
    rw [e0, E, E, dx, dx]
    have p : det3 (K 5 - K 1) (K 6 - K 1) (K 3 - K 1) * det3 (K 5 - K 1) (K 6 - K 1) (K 4 - K 1) = d * (1 - i + d - f) := by
      have a1 : det3 (K 5 - K 1) (K 6 - K 1) (K 3 - K 1) = -d := by simp [hK, pts, det3]; ring
      have a2 : det3 (K 5 - K 1) (K 6 - K 1) (K 4 - K 1) = -(1 - i + d - f) := by simp [hK, pts, det3]; ring
      rw [a1, a2, neg_mul_neg]
    have : d * (1 - i + d - f) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos d0.le (by linarith)
    have := mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg Δ) this
    rw [← p] at this
    linear_combination this

/-! ### The faces in coordinates -/

/-- The corners of the pentagon. -/
def R : Fin 5 → Fin 7 := ![0, 1, 2, 3, 4]

/-- The determinant of the face with the side `i` of the ring and the apex `p`, at the point `j`. -/
noncomputable def face (K : Fin 7 → ℝ³) (p : Fin 7) (i : Fin 5) (j : Fin 7) : ℝ := det3 (K (R (i + 1)) - K (R i)) (K p - K (R i)) (K j - K (R i))

structure FaceSigns (K : Fin 7 → ℝ³) : Prop where
  P : ∀ i j, j ≠ R i → j ≠ R (i + 1) → j ≠ 5 → face K 5 i j < 0
  Q : ∀ i j, j ≠ R i → j ≠ R (i + 1) → j ≠ 6 → 0 < face K 6 i j

theorem FaceSigns.Ple {K} (F : FaceSigns K) (i j) : face K 5 i j ≤ 0 := by
  by_cases h1 : j = R i
  · simp [face, h1, det3]
  by_cases h2 : j = R (i + 1)
  · simp only [face, h2, det3]; ring_nf; exact le_rfl
  by_cases h3 : j = 5
  · simp only [face, h3, det3]; ring_nf; exact le_rfl
  exact (F.P i j h1 h2 h3).le

theorem FaceSigns.Qge {K} (F : FaceSigns K) (i j) : 0 ≤ face K 6 i j := by
  by_cases h1 : j = R i
  · simp [face, h1, det3]
  by_cases h2 : j = R (i + 1)
  · simp only [face, h2, det3]; ring_nf; exact le_rfl
  by_cases h3 : j = 6
  · simp only [face, h3, det3]; ring_nf; exact le_rfl
  exact (F.Q i j h1 h2 h3).le

theorem faceSigns {x K : Fin 7 → ℝ³} {L : ℝ³ →ₗ[ℝ] ℝ³} {o : ℝ³} {σ : ℝ} (hx : ∀ i, x i = o + L (K i))
    (F : HasBipyramidFaces x σ) (neg : face K 5 0 3 < 0) : FaceSigns K := by
  set Δ := det3 (L !₂[1, 0, 0]) (L !₂[0, 1, 0]) (L !₂[0, 0, 1]) with hΔ'
  have dx : ∀ p q r s t u, det3 (x q - x p) (x s - x r) (x u - x t) = Δ * det3 (K q - K p) (K s - K r) (K u - K t) := by
    intro p q r s t u
    rw [hx p, hx q, hx r, hx s, hx t, hx u, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub,
      ← map_sub, ← map_sub, ← map_sub, det3_map]
  have G : ∀ i j, j ≠ R i → j ≠ R (i + 1) → (j ≠ 5 → 0 < σ * Δ * face K 5 i j) ∧ (j ≠ 6 → σ * Δ * face K 6 i j < 0) := by
    intro i j h1 h2
    have := F i j h1 h2
    simp only [dx] at this
    simpa only [face, R, mul_assoc] using this
  have s : σ * Δ < 0 := by
    have := (G 0 3 (by decide) (by decide)).1 (by decide)
    exact neg_of_mul_pos_left this neg.le
  exact ⟨fun i j h1 h2 h3 => neg_of_mul_pos_right ((G i j h1 h2).1 h3) s.le,
    fun i j h1 h2 h3 => pos_of_mul_neg_right ((G i j h1 h2).2 h3) s.le⟩

/-- Three of the faces in the coordinates of the three edges at `3`. -/
theorem faceFacts {x : Fin 7 → ℝ³} {σ a b m i d f J c k : ℝ}
    (h5 : x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3))
    (h0 : x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3))
    (h1 : x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3))
    (hΔ : det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0) (F : HasBipyramidFaces x σ)
    (a0 : 0 < a) (c0 : 0 < c) (d0 : 0 < d) (f0 : 0 < f) (k0 : 0 < k) :
    d < b * i ∧ d * m < b * f ∧ c * (1 - i) + d * (1 - J) < c * f + d * k := by
  obtain ⟨L, hx, -⟩ := coords a0.ne' h5 h0 h1 hΔ
  obtain ⟨g, hg⟩ : ∃ g, g = a⁻¹ := ⟨_, rfl⟩
  rw [← hg] at hx
  have g0 : 0 < g := hg ▸ inv_pos.2 a0
  set K := pts g b m i d f J c k with hK
  have n03 : face K 5 0 3 = -(c * f + d * k) := by simp [face, R, hK, pts, det3]; ring
  have FS : FaceSigns K := faceSigns hx F (by rw [n03]; have := mul_pos c0 f0; have := mul_pos d0 k0; linarith)
  refine ⟨?_, ?_, ?_⟩
  · have e : face K 6 2 1 = g * (b * i - d) := by simp [face, R, hK, pts, det3]; ring
    have := FS.Q 2 1 (by decide) (by decide) (by decide)
    rw [e] at this
    have := pos_of_mul_pos_right this g0.le
    linarith
  · have e : face K 5 1 3 = -(g * (b * f - d * m)) := by simp [face, R, hK, pts, det3]; ring
    have := FS.P 1 3 (by decide) (by decide) (by decide)
    rw [e, neg_lt_zero] at this
    have := pos_of_mul_pos_right this g0.le
    linarith
  · have e : face K 5 0 6 = -(c * f + d * k - (c * (1 - i) + d * (1 - J))) := by simp [face, R, hK, pts, det3]; ring
    have := FS.P 0 6 (by decide) (by decide) (by decide)
    rw [e, neg_lt_zero] at this
    linarith

/-! ### The sides of the quadrilaterals -/

/-- `cone` without the signs of the second order. -/
theorem coneClosed {e a b z v : ℝ³} (h0 : 0 < det3 e a b) (h1 : 0 ≤ det3 e a z) (h2 : 0 ≤ det3 e z b) (A : 0 ≤ det3 e a v) (B : 0 ≤ det3 e b v) :
    0 ≤ det3 e z v := by
  have c : det3 e a b * det3 e z v = det3 e z b * det3 e a v + det3 e a z * det3 e b v := by simp only [det3]; ring
  have : 0 ≤ det3 e a b * det3 e z v := c ▸ add_nonneg (mul_nonneg h2 A) (mul_nonneg h1 B)
  exact nonneg_of_mul_nonneg_right this h0

/-- The quadrilateral `4 5 1 6` is strict in the views next to `w`, if the determinants for the two faces at each side are negative to second order. -/
theorem quadStrict {K : Fin 7 → ℝ³} (F : FaceSigns K) {w y z : ℝ³}
    (a0 : NegLex (det3 (K 5 - K 4) (K 3 - K 4) w) (det3 (K 5 - K 4) (K 3 - K 4) y) (det3 (K 5 - K 4) (K 3 - K 4) z))
    (b0 : NegLex (det3 (K 5 - K 4) (K 0 - K 4) w) (det3 (K 5 - K 4) (K 0 - K 4) y) (det3 (K 5 - K 4) (K 0 - K 4) z))
    (a1 : NegLex (det3 (K 1 - K 5) (K 0 - K 5) w) (det3 (K 1 - K 5) (K 0 - K 5) y) (det3 (K 1 - K 5) (K 0 - K 5) z))
    (b1 : NegLex (det3 (K 1 - K 5) (K 2 - K 5) w) (det3 (K 1 - K 5) (K 2 - K 5) y) (det3 (K 1 - K 5) (K 2 - K 5) z))
    (a2 : NegLex (det3 (K 6 - K 1) (K 0 - K 1) w) (det3 (K 6 - K 1) (K 0 - K 1) y) (det3 (K 6 - K 1) (K 0 - K 1) z))
    (b2 : NegLex (det3 (K 6 - K 1) (K 2 - K 1) w) (det3 (K 6 - K 1) (K 2 - K 1) y) (det3 (K 6 - K 1) (K 2 - K 1) z))
    (a3 : NegLex (det3 (K 4 - K 6) (K 3 - K 6) w) (det3 (K 4 - K 6) (K 3 - K 6) y) (det3 (K 4 - K 6) (K 3 - K 6) z))
    (b3 : NegLex (det3 (K 4 - K 6) (K 0 - K 6) w) (det3 (K 4 - K 6) (K 0 - K 6) y) (det3 (K 4 - K 6) (K 0 - K 6) z)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Strict K ![4, 5, 1, 6] (-1) (w + t • y + t ^ 2 • z) := by
  have P := F.Ple
  have Q := F.Qge
  have s0 : ∀ j : Fin 7, j ≠ 4 → j ≠ 5 → NegLex (det3 (K 5 - K 4) (K j - K 4) w) (det3 (K 5 - K 4) (K j - K 4) y) (det3 (K 5 - K 4) (K j - K 4) z) := by
    intro j j4 j5
    have e1 : ∀ j, det3 (K 5 - K 4) (K 3 - K 4) (K j - K 4) = face K 5 3 j := fun j => by simp [face, R, det3]; ring
    have e2 : ∀ j, det3 (K 5 - K 4) (K j - K 4) (K 0 - K 4) = face K 5 4 j := fun j => by simp [face, R, det3]; ring
    refine cone (-1) ?_ ?_ ?_ ?_ a0 b0
    · rw [e1]; linarith [F.P 3 0 (by decide) (by decide) (by decide)]
    · rw [e1]; linarith [P 3 j]
    · rw [e2]; linarith [P 4 j]
    · by_cases h : j = 3
      · right; rw [e2, h]; linarith [F.P 4 3 (by decide) (by decide) (by decide)]
      · left; rw [e1]; linarith [F.P 3 j (by simpa [R] using h) (by simpa [R] using j4) j5]
  have s1 : ∀ j : Fin 7, j ≠ 5 → j ≠ 1 → NegLex (det3 (K 1 - K 5) (K j - K 5) w) (det3 (K 1 - K 5) (K j - K 5) y) (det3 (K 1 - K 5) (K j - K 5) z) := by
    intro j j5 j1
    have e1 : ∀ j, det3 (K 1 - K 5) (K 0 - K 5) (K j - K 5) = -face K 5 0 j := fun j => by simp [face, R, det3]; ring
    have e2 : ∀ j, det3 (K 1 - K 5) (K j - K 5) (K 2 - K 5) = -face K 5 1 j := fun j => by simp [face, R, det3]; ring
    refine cone 1 ?_ ?_ ?_ ?_ a1 b1
    · rw [e1]; linarith [F.P 0 2 (by decide) (by decide) (by decide)]
    · rw [e1]; linarith [P 0 j]
    · rw [e2]; linarith [P 1 j]
    · by_cases h : j = 0
      · right; rw [e2, h]; linarith [F.P 1 0 (by decide) (by decide) (by decide)]
      · left; rw [e1]; linarith [F.P 0 j (by simpa [R] using h) (by simpa [R] using j1) j5]
  have s2 : ∀ j : Fin 7, j ≠ 1 → j ≠ 6 → NegLex (det3 (K 6 - K 1) (K j - K 1) w) (det3 (K 6 - K 1) (K j - K 1) y) (det3 (K 6 - K 1) (K j - K 1) z) := by
    intro j j1 j6
    have e1 : ∀ j, det3 (K 6 - K 1) (K 0 - K 1) (K j - K 1) = face K 6 0 j := fun j => by simp [face, R, det3]; ring
    have e2 : ∀ j, det3 (K 6 - K 1) (K j - K 1) (K 2 - K 1) = face K 6 1 j := fun j => by simp [face, R, det3]; ring
    refine cone 1 ?_ ?_ ?_ ?_ a2 b2
    · rw [e1]; linarith [F.Q 0 2 (by decide) (by decide) (by decide)]
    · rw [e1]; linarith [Q 0 j]
    · rw [e2]; linarith [Q 1 j]
    · by_cases h : j = 0
      · right; rw [e2, h]; linarith [F.Q 1 0 (by decide) (by decide) (by decide)]
      · left; rw [e1]; linarith [F.Q 0 j (by simpa [R] using h) (by simpa [R] using j1) j6]
  have s3 : ∀ j : Fin 7, j ≠ 6 → j ≠ 4 → NegLex (det3 (K 4 - K 6) (K j - K 6) w) (det3 (K 4 - K 6) (K j - K 6) y) (det3 (K 4 - K 6) (K j - K 6) z) := by
    intro j j6 j4
    have e1 : ∀ j, det3 (K 4 - K 6) (K 3 - K 6) (K j - K 6) = -face K 6 3 j := fun j => by simp [face, R, det3]; ring
    have e2 : ∀ j, det3 (K 4 - K 6) (K j - K 6) (K 0 - K 6) = -face K 6 4 j := fun j => by simp [face, R, det3]; ring
    refine cone (-1) ?_ ?_ ?_ ?_ a3 b3
    · rw [e1]; linarith [F.Q 3 0 (by decide) (by decide) (by decide)]
    · rw [e1]; linarith [Q 3 j]
    · rw [e2]; linarith [Q 4 j]
    · by_cases h : j = 3
      · right; rw [e2, h]; linarith [F.Q 4 3 (by decide) (by decide) (by decide)]
      · left; rw [e1]; linarith [F.Q 3 j (by simpa [R] using h) (by simpa [R] using j4) j6]
  refine strictNegLex fun i j => ?_
  fin_cases i
  · exact s0 j
  · exact s1 j
  · exact s2 j
  · exact s3 j

/-- The other quadrilateral, `0 5 3 6`: It is not inside out in a view `v` where the determinants for the two faces at each side are not negative. -/
theorem apexClosed {K : Fin 7 → ℝ³} (F : FaceSigns K) {v : ℝ³}
    (a0 : 0 ≤ det3 (K 5 - K 0) (K 1 - K 0) v) (b0 : 0 ≤ det3 (K 5 - K 0) (K 4 - K 0) v)
    (a1 : 0 ≤ det3 (K 3 - K 5) (K 2 - K 5) v) (b1 : 0 ≤ det3 (K 3 - K 5) (K 4 - K 5) v)
    (a2 : 0 ≤ det3 (K 6 - K 3) (K 2 - K 3) v) (b2 : 0 ≤ det3 (K 6 - K 3) (K 4 - K 3) v)
    (a3 : 0 ≤ det3 (K 0 - K 6) (K 1 - K 6) v) (b3 : 0 ≤ det3 (K 0 - K 6) (K 4 - K 6) v) :
    ∀ i j, 0 ≤ det3 (K ((![0, 5, 3, 6] : Fin 4 → Fin 7) (i + 1)) - K ((![0, 5, 3, 6] : Fin 4 → Fin 7) i)) (K j - K ((![0, 5, 3, 6] : Fin 4 → Fin 7) i)) v := by
  have P := F.Ple
  have Q := F.Qge
  have s0 : ∀ j, 0 ≤ det3 (K 5 - K 0) (K j - K 0) v := by
    intro j
    have e1 : ∀ j, det3 (K 5 - K 0) (K 1 - K 0) (K j - K 0) = -face K 5 0 j := fun j => by simp [face, R, det3]; ring
    have e2 : ∀ j, det3 (K 5 - K 0) (K j - K 0) (K 4 - K 0) = -face K 5 4 j := fun j => by simp [face, R, det3]; ring
    refine coneClosed ?_ ?_ ?_ a0 b0
    · rw [e1]; linarith [F.P 0 4 (by decide) (by decide) (by decide)]
    · rw [e1]; linarith [P 0 j]
    · rw [e2]; linarith [P 4 j]
  have s1 : ∀ j, 0 ≤ det3 (K 3 - K 5) (K j - K 5) v := by
    intro j
    have e1 : ∀ j, det3 (K 3 - K 5) (K 2 - K 5) (K j - K 5) = -face K 5 2 j := fun j => by simp [face, R, det3]; ring
    have e2 : ∀ j, det3 (K 3 - K 5) (K j - K 5) (K 4 - K 5) = -face K 5 3 j := fun j => by simp [face, R, det3]; ring
    refine coneClosed ?_ ?_ ?_ a1 b1
    · rw [e1]; linarith [F.P 2 4 (by decide) (by decide) (by decide)]
    · rw [e1]; linarith [P 2 j]
    · rw [e2]; linarith [P 3 j]
  have s2 : ∀ j, 0 ≤ det3 (K 6 - K 3) (K j - K 3) v := by
    intro j
    have e1 : ∀ j, det3 (K 6 - K 3) (K 2 - K 3) (K j - K 3) = face K 6 2 j := fun j => by simp [face, R, det3]; ring
    have e2 : ∀ j, det3 (K 6 - K 3) (K j - K 3) (K 4 - K 3) = face K 6 3 j := fun j => by simp [face, R, det3]; ring
    refine coneClosed ?_ ?_ ?_ a2 b2
    · rw [e1]; linarith [F.Q 2 4 (by decide) (by decide) (by decide)]
    · rw [e1]; linarith [Q 2 j]
    · rw [e2]; linarith [Q 3 j]
  have s3 : ∀ j, 0 ≤ det3 (K 0 - K 6) (K j - K 6) v := by
    intro j
    have e1 : ∀ j, det3 (K 0 - K 6) (K 1 - K 6) (K j - K 6) = face K 6 0 j := fun j => by simp [face, R, det3]; ring
    have e2 : ∀ j, det3 (K 0 - K 6) (K j - K 6) (K 4 - K 6) = face K 6 4 j := fun j => by simp [face, R, det3]; ring
    refine coneClosed ?_ ?_ ?_ a3 b3
    · rw [e1]; linarith [F.Q 0 4 (by decide) (by decide) (by decide)]
    · rw [e1]; linarith [Q 0 j]
    · rw [e2]; linarith [Q 4 j]
  intro i j
  fin_cases i
  · exact s0 j
  · exact s1 j
  · exact s2 j
  · exact s3 j

/-- The ring is strict in the views next to `u` toward `z`, if the determinants for the two faces at each side are negative to first order. -/
theorem ringStrict {K : Fin 7 → ℝ³} (F : FaceSigns K) {u z : ℝ³}
    (A : ∀ i, NegLex (det3 (K (R (i + 1)) - K (R i)) (K 5 - K (R i)) u) (det3 (K (R (i + 1)) - K (R i)) (K 5 - K (R i)) z)
      (det3 (K (R (i + 1)) - K (R i)) (K 5 - K (R i)) z))
    (B : ∀ i, NegLex (det3 (K (R (i + 1)) - K (R i)) (K 6 - K (R i)) u) (det3 (K (R (i + 1)) - K (R i)) (K 6 - K (R i)) z)
      (det3 (K (R (i + 1)) - K (R i)) (K 6 - K (R i)) z)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Strict K R (-1) (u + t • z) := by
  refine strict1 fun i j h1 h2 => ?_
  have e1 : ∀ p j, det3 (K (R (i + 1)) - K (R i)) (K p - K (R i)) (K j - K (R i)) = face K p i j := fun _ _ => rfl
  have e2 : ∀ j, det3 (K (R (i + 1)) - K (R i)) (K j - K (R i)) (K 6 - K (R i)) = -face K 6 i j := fun j => by simp [face, det3]; ring
  have n56 : ∀ i : Fin 5, (6 : Fin 7) ≠ R i ∧ (5 : Fin 7) ≠ R i := by decide
  have h6 : face K 5 i 6 < 0 := F.P i 6 (n56 i).1 (n56 (i + 1)).1 (by decide)
  have c : NegLex (det3 (K (R (i + 1)) - K (R i)) (K j - K (R i)) u) (det3 (K (R (i + 1)) - K (R i)) (K j - K (R i)) z)
      (det3 (K (R (i + 1)) - K (R i)) (K j - K (R i)) z) := by
    refine cone (-1) ?_ ?_ ?_ ?_ (A i) (B i)
    · rw [e1]; linarith
    · rw [e1]; linarith [F.Ple i j]
    · rw [e2]; linarith [F.Qge i j]
    · by_cases h : j = 5
      · right; rw [e2, h]; linarith [F.Q i 5 (n56 i).2 (n56 (i + 1)).2 (by decide)]
      · left; rw [e1]; linarith [F.P i j h1 h2 h]
  simp only [neg_one_mul, neg_pos, neg_eq_zero]
  rcases c with c | ⟨c, d | ⟨-, d⟩⟩
  exacts [Or.inl c, Or.inr ⟨c, d⟩, Or.inr ⟨c, d⟩]

/-! ### The ring and the quadrilateral `4 5 1 6` -/

theorem ringAndQuad {x : Fin 7 → ℝ³} {σ a b m i d f J c k : ℝ}
    (h5 : x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3))
    (h0 : x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3))
    (h1 : x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3))
    (hΔ : det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0) (F : HasBipyramidFaces x σ)
    (a0 : 0 < a) (b0 : 0 < b) (i0 : 0 < i) (d0 : 0 < d) (f0 : 0 < f) (J0 : 0 < J) (c0 : 0 < c) (k0 : 0 < k) (i1 : i < 1) (J1 : J < 1)
    (S1 : (1 - i) * k ≤ (1 - J) * f)
    (S01 : ((1 - J) * f - (1 - i) * k) * (J * d + c * i) < (i * (1 - k) - J * (1 - f)) * (c * (1 - i) + d * (1 - J)))
    (Kn : b * (1 - i) ≤ d * (a - 1)) (Y0 : 1 < a * i + f - i * m) (E : (1 - i) * (1 - c - k) < J * (f - d)) (t : f < 1 - i + d)
    (V : (J + c - 1) * (a * i + f - i * m - 1) ≤ k * (b * i - d)) :
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => A (x i)) := by
  obtain ⟨L, hx, hL⟩ := coords a0.ne' h5 h0 h1 hΔ
  obtain ⟨g, hg⟩ : ∃ g, g = a⁻¹ := ⟨_, rfl⟩
  rw [← hg] at hx
  have g0 : 0 < g := hg ▸ inv_pos.2 a0
  have ga : g * a = 1 := hg ▸ inv_mul_cancel₀ a0.ne'
  set K := pts g b m i d f J c k with hK
  have n03 : face K 5 0 3 = -(c * f + d * k) := by simp [face, R, hK, pts, det3]; ring
  have FS : FaceSigns K := faceSigns hx F (by rw [n03]; have := mul_pos c0 f0; have := mul_pos d0 k0; linarith)
  have P := FS.P
  have Q := FS.Q
  -- the faces that are used
  have F1 := P 0 4 (by decide) (by decide) (by decide)
  have F2 := P 0 2 (by decide) (by decide) (by decide)
  have F3 := P 0 6 (by decide) (by decide) (by decide)
  have F4 := P 1 4 (by decide) (by decide) (by decide)
  have F5 := Q 1 0 (by decide) (by decide) (by decide)
  have F6 := Q 1 3 (by decide) (by decide) (by decide)
  simp [face, R, hK, pts, det3] at F1 F2 F3 F4 F5 F6
  -- the hypotheses with `g = 1 / a`
  obtain ⟨iq, L0, -⟩ := faceFacts h5 h0 h1 hΔ F a0 c0 d0 f0 k0
  have a1 : 0 < a - 1 := pos_of_mul_pos_right ((mul_pos b0 (sub_pos.2 i1)).trans_le Kn) d0.le
  have Kn' : g * (b * (1 - i)) ≤ d * (1 - g) := by linear_combination (mul_le_mul_of_nonneg_left Kn g0.le) + d * ga
  obtain ⟨X, hX⟩ : ∃ X, X = b * i - d := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = i + g * (f - i * m - 1) := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; linarith
  have Yp : 0 < Y := by
    have e : Y = g * (a * i + f - i * m - 1) := by rw [hY]; linear_combination (-i) * ga
    rw [e]; exact mul_pos g0 (by linarith)
  have V' : (J + c - 1) * Y ≤ g * (k * X) := by
    have e : Y = g * (a * i + f - i * m - 1) := by rw [hY]; linear_combination (-i) * ga
    rw [e, hX]; linear_combination mul_le_mul_of_nonneg_left V g0.le
  have g1 : g < 1 := by
    have : g * 1 < g * a := mul_lt_mul_of_pos_left (by linarith) g0
    linarith
  -- the two views
  obtain ⟨u, hu⟩ : ∃ u : ℝ³, u = !₂[i - 1, -d, f] := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ³, z = !₂[-i, 1 + d, -f] := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ³, w = !₂[0, g * X, Y] := ⟨_, rfl⟩
  have P10 : 0 ≤ (1 - J) * f - (1 - i) * k := sub_nonneg.2 S1
  have Q10 : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 (sub_pos.2 i1)) (mul_pos d0 (sub_pos.2 J1))
  have gbf : 0 < g * (b * f - d * m) := mul_pos g0 (sub_pos.2 L0)
  have tj : 0 < 1 - i + d - f := by linarith
  have U0 : 0 < c * f + d * k - ((1 - J) * f - (1 - i) * k) := by linear_combination F1
  have RA : ∀ q, NegLex (det3 (K (R (q + 1)) - K (R q)) (K 5 - K (R q)) u) (det3 (K (R (q + 1)) - K (R q)) (K 5 - K (R q)) z)
      (det3 (K (R (q + 1)) - K (R q)) (K 5 - K (R q)) z) := by
    have u0 : det3 (K (R 1) - K (R 0)) (K 5 - K (R 0)) u = 0 := by rw [hu]; simp [R, hK, pts, det3]; ring
    have z0 : det3 (K (R 1) - K (R 0)) (K 5 - K (R 0)) z = -(c * f + d * k - ((1 - J) * f - (1 - i) * k)) := by rw [hz]; simp [R, hK, pts, det3]; ring
    have u1 : det3 (K (R 2) - K (R 1)) (K 5 - K (R 1)) u = 0 := by rw [hu]; simp [R, hK, pts, det3]; ring
    have z1 : det3 (K (R 2) - K (R 1)) (K 5 - K (R 1)) z = -(g * (b * f - d * m) + (f * (1 - g) - (1 - i) * (m * g))) := by rw [hz]; simp [R, hK, pts, det3]; ring
    have u2 : det3 (K (R 3) - K (R 2)) (K 5 - K (R 2)) u = -(g * (b * f - d * m)) := by rw [hu]; simp [R, hK, pts, det3]; ring
    have u3 : det3 (K (R 4) - K (R 3)) (K 5 - K (R 3)) u = -f := by rw [hu]; simp [R, hK, pts, det3]
    have u4 : det3 (K (R 0) - K (R 4)) (K 5 - K (R 4)) u = -(c * f + d * k - ((1 - J) * f - (1 - i) * k)) := by rw [hu]; simp [R, hK, pts, det3]; ring
    have C1 : (1 - i) * (m * g) < f * (1 - g) := by
      have h1 : (1 - i) * m < f * (a - 1) := by
        have h2 := mul_le_mul_of_nonneg_left Kn f0.le
        have h3 := mul_lt_mul_of_pos_left L0 (sub_pos.2 i1)
        have h4 : d * ((1 - i) * m) < d * (f * (a - 1)) := by linear_combination h3 + h2
        exact lt_of_mul_lt_mul_left h4 d0.le
      linear_combination (mul_lt_mul_of_pos_left h1 g0) + f * ga
    intro q
    fin_cases q
    · refine Or.inr ⟨u0, Or.inl (show det3 (K (R 1) - K (R 0)) (K 5 - K (R 0)) z < 0 from ?_)⟩
      rw [z0]; linarith
    · refine Or.inr ⟨u1, Or.inl (show det3 (K (R 2) - K (R 1)) (K 5 - K (R 1)) z < 0 from ?_)⟩
      rw [z1]; linarith
    · refine NegLex.of_neg (show det3 (K (R 3) - K (R 2)) (K 5 - K (R 2)) u < 0 from ?_)
      rw [u2]; linarith
    · refine NegLex.of_neg (show det3 (K (R 4) - K (R 3)) (K 5 - K (R 3)) u < 0 from ?_)
      rw [u3]; linarith
    · refine NegLex.of_neg (show det3 (K (R 0) - K (R 4)) (K 5 - K (R 4)) u < 0 from ?_)
      rw [u4]; linarith
  have RB : ∀ q, NegLex (det3 (K (R (q + 1)) - K (R q)) (K 6 - K (R q)) u) (det3 (K (R (q + 1)) - K (R q)) (K 6 - K (R q)) z)
      (det3 (K (R (q + 1)) - K (R q)) (K 6 - K (R q)) z) := by
    have u0 : det3 (K (R 1) - K (R 0)) (K 6 - K (R 0)) u = -(c * f + d * k - (c * (1 - i) + d * (1 - J))) := by rw [hu]; simp [R, hK, pts, det3]; ring
    have u1 : det3 (K (R 2) - K (R 1)) (K 6 - K (R 1)) u = -(g * (b * f - d * m) + (d * (1 - g) - g * (b * (1 - i)))) := by rw [hu]; simp [R, hK, pts, det3]; ring
    have u2 : det3 (K (R 3) - K (R 2)) (K 6 - K (R 2)) u = -(g * (b * (1 - i) + d)) := by rw [hu]; simp [R, hK, pts, det3]; ring
    have u3 : det3 (K (R 4) - K (R 3)) (K 6 - K (R 3)) u = -(1 - i) := by rw [hu]; simp [R, hK, pts, det3]
    have u4 : det3 (K (R 0) - K (R 4)) (K 6 - K (R 4)) u = -(J * (f - d) - (1 - i) * (1 - c - k)) := by rw [hu]; simp [R, hK, pts, det3]; ring
    intro q
    refine NegLex.of_neg ?_
    fin_cases q
    · show det3 (K (R 1) - K (R 0)) (K 6 - K (R 0)) u < 0
      rw [u0]; linarith
    · show det3 (K (R 2) - K (R 1)) (K 6 - K (R 1)) u < 0
      rw [u1]; linarith
    · show det3 (K (R 3) - K (R 2)) (K 6 - K (R 2)) u < 0
      rw [u2, neg_lt_zero]; exact mul_pos g0 (add_pos (mul_pos b0 (sub_pos.2 i1)) d0)
    · show det3 (K (R 4) - K (R 3)) (K 6 - K (R 3)) u < 0
      rw [u3]; linarith
    · show det3 (K (R 0) - K (R 4)) (K 6 - K (R 4)) u < 0
      rw [u4]; linarith
  have gi : g < i := by
    have h1 : 1 < a * i := by
      have h2 : (1 - i) * d < (a - 1) * i * d := by
        have h3 := mul_le_mul_of_nonneg_left Kn i0.le
        have h4 := mul_lt_mul_of_pos_left iq (sub_pos.2 i1)
        linear_combination h3 + h4
      have := lt_of_mul_lt_mul_right h2 d0.le
      linarith
    have := mul_lt_mul_of_pos_left h1 g0
    linear_combination this + i * ga
  obtain ⟨Vg, hVg⟩ : ∃ t, t = J * b * f * g - J * b * g - J * d * g * m + J * d - b * g * i * k + b * g * i + c * f * g - c * g * i * m - c * g + c * i
      + d * g * k - d * g := ⟨_, rfl⟩
  have Vg0 : 0 < Vg := by
    have e : face K 6 1 0 = Vg := by rw [hVg]; simp [face, R, hK, pts, det3]; ring
    exact e ▸ Q 1 0 (by decide) (by decide) (by decide)
  have Hw : ∀ q, 0 ≤ -1 * turn (k := 2) K R q w := by
    have t0 : det3 (K 1 - K 0) (K 2 - K 1) w = -((i - g) * Vg) := by rw [hw, hVg, hX, hY]; simp [hK, pts, det3]; ring
    have t1 : det3 (K 2 - K 1) (K 3 - K 2) w = -(g * ((i - g) * X)) := by rw [hw, hX, hY]; simp [hK, pts, det3]; ring
    have t2 : det3 (K 3 - K 2) (K 4 - K 3) w = -(g * Y) := by rw [hw, hX, hY]; simp [hK, pts, det3]
    have t3 : det3 (K 4 - K 3) (K 0 - K 4) w = -(J * Y) := by rw [hw, hX, hY]; simp [hK, pts, det3]
    have t4 : det3 (K 0 - K 4) (K 1 - K 0) w ≤ 0 := by
      obtain ⟨T, hT⟩ : ∃ T, T = det3 (K 0 - K 4) (K 1 - K 0) w := ⟨_, rfl⟩
      rw [← hT]
      obtain ⟨D1, hD1⟩ : ∃ t, t = c * f + d * k := ⟨_, rfl⟩
      obtain ⟨D0, hD0⟩ : ∃ t, t = J * d + c * i := ⟨_, rfl⟩
      obtain ⟨Q1, hQ1⟩ : ∃ t, t = c * (1 - i) + d * (1 - J) := ⟨_, rfl⟩
      obtain ⟨P1, hP1⟩ : ∃ t, t = (1 - J) * f - (1 - i) * k := ⟨_, rfl⟩
      obtain ⟨P0, hP0⟩ : ∃ t, t = i * (1 - k) - J * (1 - f) := ⟨_, rfl⟩
      have main : T * (D1 - Q1) = -(g * X * (P0 * D1 - P1 * D0) + Y * (D0 * (D1 - Q1) + P0 * Q1 - P1 * D0)) := by
        rw [hT, hw, hX, hY, hD1, hQ1, hD0, hP1, hP0]; simp [hK, pts, det3]; ring
      have rD : 0 < D1 - Q1 := by
        have e : face K 5 0 6 = -(D1 - Q1) := by rw [hD1, hQ1]; simp [face, R, hK, pts, det3]; ring
        have := P 0 6 (by decide) (by decide) (by decide)
        rwa [e, neg_lt_zero] at this
      have s01 : P1 * D0 < P0 * Q1 := by rw [hP1, hD0, hP0, hQ1]; exact S01
      have Q1p : 0 < Q1 := hQ1 ▸ Q10
      have D00 : 0 ≤ D0 := by rw [hD0]; have := mul_pos J0 d0; have := mul_pos c0 i0; linarith
      have P1n : 0 ≤ P1 := hP1 ▸ P10
      have P00 : 0 ≤ P0 := nonneg_of_mul_nonneg_left ((mul_nonneg P1n D00).trans s01.le) Q1p
      have h1 : 0 ≤ P0 * D1 - P1 * D0 := by
        have := mul_le_mul_of_nonneg_left (show Q1 ≤ D1 by linarith) P00
        linarith
      have h2 : 0 ≤ D0 * (D1 - Q1) + P0 * Q1 - P1 * D0 := by
        have := mul_nonneg D00 rD.le
        linarith
      have : T * (D1 - Q1) ≤ 0 := by
        rw [main, neg_nonpos]; exact add_nonneg (mul_nonneg (mul_nonneg g0.le X0.le) h1) (mul_nonneg Yp.le h2)
      exact nonpos_of_mul_nonpos_left this rD
    have ig : 0 < i - g := sub_pos.2 gi
    intro q
    rw [neg_one_mul, neg_nonneg]
    fin_cases q
    · show det3 (K 1 - K 0) (K 2 - K 1) w ≤ 0
      rw [t0, neg_nonpos]; exact mul_nonneg ig.le Vg0.le
    · show det3 (K 2 - K 1) (K 3 - K 2) w ≤ 0
      rw [t1, neg_nonpos]; exact mul_nonneg g0.le (mul_nonneg ig.le X0.le)
    · show det3 (K 3 - K 2) (K 4 - K 3) w ≤ 0
      rw [t2, neg_nonpos]; exact mul_nonneg g0.le Yp.le
    · show det3 (K 4 - K 3) (K 0 - K 4) w ≤ 0
      rw [t3, neg_nonpos]; exact mul_nonneg J0.le Yp.le
    · exact t4
  have Hq : ∀ q, -1 * turn (k := 1) K ![4, 5, 1, 6] q u < 0 ∨ -1 * turn (k := 1) K ![4, 5, 1, 6] q u = 0 ∧ -1 * turn (k := 1) K ![4, 5, 1, 6] q z ≤ 0 := by
    have u0 : turn (k := 1) K ![4, 5, 1, 6] 0 u = 0 := by rw [hu]; simp [turn, hK, pts, det3]; ring
    have z0 : turn (k := 1) K ![4, 5, 1, 6] 0 z = 0 := by rw [hz]; simp [turn, hK, pts, det3]; ring
    have u1 : turn (k := 1) K ![4, 5, 1, 6] 1 u = 0 := by rw [hu]; simp [turn, hK, pts, det3]; ring
    have z1 : turn (k := 1) K ![4, 5, 1, 6] 1 z = 1 - i + d - f := by rw [hz]; simp [turn, hK, pts, det3]; ring
    have u2 : turn (k := 1) K ![4, 5, 1, 6] 2 u = 1 - i + d - f := by rw [hu]; simp [turn, hK, pts, det3]; ring
    have u3 : turn (k := 1) K ![4, 5, 1, 6] 3 u = 1 - i + d - f := by rw [hu]; simp [turn, hK, pts, det3]; ring
    intro q
    simp only [neg_one_mul, neg_lt_zero, neg_eq_zero, neg_nonpos]
    fin_cases q
    · exact Or.inr ⟨u0, z0.ge⟩
    · exact Or.inr ⟨u1, show 0 ≤ turn (k := 1) K ![4, 5, 1, 6] 1 z by rw [z1]; exact tj.le⟩
    · exact Or.inl (show 0 < turn (k := 1) K ![4, 5, 1, 6] 2 u by rw [u2]; exact tj)
    · exact Or.inl (show 0 < turn (k := 1) K ![4, 5, 1, 6] 3 u by rw [u3]; exact tj)
  have Wq : ∀ᶠ s in 𝓝[>] (0:ℝ), Strict K ![4, 5, 1, 6] (-1) (w + s • !₂[0, 0, -1] + s ^ 2 • !₂[1, 0, 0]) := by
    have a0w : det3 (K 5 - K 4) (K 3 - K 4) w = -Y := by rw [hw]; simp [hK, pts, det3]
    have b0w : det3 (K 5 - K 4) (K 0 - K 4) w = (J + c - 1) * Y - g * (k * X) := by rw [hw]; simp [hK, pts, det3]; ring
    have b0y : det3 (K 5 - K 4) (K 0 - K 4) !₂[0, 0, -1] = -(J + c - 1) := by simp [hK, pts, det3]; ring
    have b0p : det3 (K 5 - K 4) (K 0 - K 4) !₂[1, 0, 0] = -k := by simp [hK, pts, det3]
    have a1w : det3 (K 1 - K 5) (K 0 - K 5) w = -(g * X * ((1 - J) * f - (1 - i) * k) + Y * (c * (1 - i) + d * (1 - J))) := by
      rw [hw]; simp [hK, pts, det3]; ring
    have b1w : det3 (K 1 - K 5) (K 2 - K 5) w = -((i - g) * (g * (b * f - d * m) + (d * (1 - g) - g * (b * (1 - i))))) := by
      rw [hw, hX, hY]; simp [hK, pts, det3]; ring
    have a2w : det3 (K 6 - K 1) (K 0 - K 1) w = -(i * Vg) := by rw [hw, hVg, hX, hY]; simp [hK, pts, det3]; ring
    have b2w : det3 (K 6 - K 1) (K 2 - K 1) w = 0 := by rw [hw, hX, hY]; simp [hK, pts, det3]; ring
    have b2y : det3 (K 6 - K 1) (K 2 - K 1) !₂[0, 0, -1] = -(g * X) := by rw [hX]; simp [hK, pts, det3]; ring
    have a3w : det3 (K 4 - K 6) (K 3 - K 6) w = 0 := by rw [hw]; simp [hK, pts, det3]
    have a3y : det3 (K 4 - K 6) (K 3 - K 6) !₂[0, 0, -1] = 0 := by simp [hK, pts, det3]
    have a3p : det3 (K 4 - K 6) (K 3 - K 6) !₂[1, 0, 0] = -1 := by simp [hK, pts, det3]
    have b3w : det3 (K 4 - K 6) (K 0 - K 6) w = -(J * (g * X + Y)) := by rw [hw]; simp [hK, pts, det3]; ring
    have gX : 0 < g * X := mul_pos g0 X0
    refine quadStrict FS ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact NegLex.of_neg (by rw [a0w]; linarith)
    · have h : (J + c - 1) * Y - g * (k * X) ≤ 0 := by linarith
      rw [NegLex, b0w, b0y, b0p]
      rcases h.lt_or_eq with h | h
      · exact Or.inl h
      have h1 : 0 < (J + c - 1) * Y := by have := mul_pos g0 (mul_pos k0 X0); linarith
      have h2 := pos_of_mul_pos_left h1 Yp.le
      exact Or.inr ⟨h, Or.inl (by linarith)⟩
    · refine NegLex.of_neg ?_
      rw [a1w, neg_lt_zero]; exact add_pos_of_nonneg_of_pos (mul_nonneg gX.le P10) (mul_pos Yp Q10)
    · refine NegLex.of_neg ?_
      rw [b1w, neg_lt_zero]; exact mul_pos (sub_pos.2 gi) (by linarith)
    · refine NegLex.of_neg ?_
      rw [a2w, neg_lt_zero]; exact mul_pos i0 Vg0
    · exact Or.inr ⟨b2w, Or.inl (by rw [b2y]; linarith)⟩
    · exact Or.inr ⟨a3w, Or.inr ⟨a3y, by rw [a3p]; norm_num⟩⟩
    · refine NegLex.of_neg ?_
      rw [b3w, neg_lt_zero]; exact mul_pos J0 (add_pos gX Yp)
  -- the first view
  have Ev : ∀ᶠ δ in 𝓝[>] (0:ℝ), Strict K R (-1) (u + δ • z) ∧ ∀ q, -1 * turn (k := 1) K ![4, 5, 1, 6] q (u + δ • z) ≤ 0 := by
    refine (ringStrict FS RA RB).and (eventually_all.2 fun q => (ev_le (Hq q)).mono fun δ h => ?_)
    simp only [turn, det3_add] at h ⊢; linear_combination h
  obtain ⟨δ, ⟨hv, hq⟩, (δ0 : 0 < δ)⟩ := (Ev.and self_mem_nhdsWithin).exists
  have hW : Tendsto (fun s : ℝ => w + s • !₂[0, 0, -1] + s ^ 2 • !₂[1, 0, 0]) (𝓝 0) (𝓝 w) := by
    have e : Continuous fun s : ℝ => w + s • (!₂[0, 0, -1] : ℝ³) + s ^ 2 • !₂[1, 0, 0] := by fun_prop
    simpa using e.tendsto 0
  refine two (k := 2) (l := 1) (r := R) (r' := ![4, 5, 1, 6]) hx hL (by decide) (by decide) (fun h => ?_) (fun h => ?_)
    hv Hw hq hW Wq
  · have := congrArg (fun u : ℝ³ => u 0) h
    simp [hu, hz] at this
    have := mul_pos δ0 i0
    linarith
  · have := congrArg (fun u : ℝ³ => u 1) h
    simp [hw, g0.ne', X0.ne'] at this

/-! ### The ring and the quadrilateral `0 5 3 6` -/

set_option maxHeartbeats 1000000 in
theorem ringAndApexes {x : Fin 7 → ℝ³} {σ a b m i d f J c k : ℝ} {v : ℝ³}
    (h5 : x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3))
    (h0 : x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3))
    (h1 : x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3))
    (hΔ : det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0) (F : HasBipyramidFaces x σ) (O : HasOutline x v ![0, 5, 3, 6])
    (a0 : 0 < a) (b0 : 0 < b) (m0 : 0 < m) (i0 : 0 < i) (d0 : 0 < d) (f0 : 0 < f) (J0 : 0 < J) (c0 : 0 < c) (k0 : 0 < k) (iJ : i < J) (J1 : J < 1)
    (S1 : (1 - i) * k < (1 - J) * f)
    (S01 : ((1 - J) * f - (1 - i) * k) * (J * d + c * i) < (i * (1 - k) - J * (1 - f)) * (c * (1 - i) + d * (1 - J)))
    (N0 : b * ((1 - J) * f - (1 - i) * k) < m * (c * (1 - i) + d * (1 - J)))
    (T0 : (m - a + 1) * (c * (1 - i) + d * (1 - J)) < b * ((1 - J) * f - (1 - i) * k))
    (B1 : (1 - b) * k + m * (1 - J - c) < 0) (B2 : 1 - c - k + J * (m - b) < 0)
    (B3 : b * (i * (1 - k) - J * (1 - f)) ≤ (1 - k) * d + c * (1 - f) + m * (J * d + c * i))
    (Kn : b * (1 - i) ≤ d * (a - 1)) (Jm : J * m ≤ k) (E : J * (f - d) ≤ (1 - i) * (1 - c - k)) :
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => A (x i)) := by
  obtain ⟨L, hx, hL⟩ := coords a0.ne' h5 h0 h1 hΔ
  obtain ⟨g, hg⟩ : ∃ g, g = a⁻¹ := ⟨_, rfl⟩
  rw [← hg] at hx
  have g0 : 0 < g := hg ▸ inv_pos.2 a0
  have ga : g * a = 1 := hg ▸ inv_mul_cancel₀ a0.ne'
  set K := pts g b m i d f J c k with hK
  have n03 : face K 5 0 3 = -(c * f + d * k) := by simp [face, R, hK, pts, det3]; ring
  have FS : FaceSigns K := faceSigns hx F (by rw [n03]; have := mul_pos c0 f0; have := mul_pos d0 k0; linarith)
  have P := FS.P
  have Q := FS.Q
  -- the abbreviations
  obtain ⟨D1, hD1⟩ : ∃ t, t = c * f + d * k := ⟨_, rfl⟩
  obtain ⟨D0, hD0⟩ : ∃ t, t = J * d + c * i := ⟨_, rfl⟩
  obtain ⟨Q1, hQ1⟩ : ∃ t, t = c * (1 - i) + d * (1 - J) := ⟨_, rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ t, t = (1 - J) * f - (1 - i) * k := ⟨_, rfl⟩
  obtain ⟨P0, hP0⟩ : ∃ t, t = i * (1 - k) - J * (1 - f) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ t, t = (1 - k) * d + c * (1 - f) := ⟨_, rfl⟩
  have i1 : i < 1 := iJ.trans J1
  have j0 : 0 < 1 - i := sub_pos.2 i1
  have J1' : 0 < 1 - J := sub_pos.2 J1
  have Q10 : 0 < Q1 := by rw [hQ1]; have := mul_pos c0 j0; have := mul_pos d0 J1'; linarith
  have D00 : 0 < D0 := by rw [hD0]; have := mul_pos J0 d0; have := mul_pos c0 i0; linarith
  have P10 : 0 < P1 := by rw [hP1]; linarith
  -- `R > 1`
  have F3 := P 0 6 (by decide) (by decide) (by decide)
  have F502 := P 0 2 (by decide) (by decide) (by decide)
  have F610 := Q 1 0 (by decide) (by decide) (by decide)
  have F513 := P 1 3 (by decide) (by decide) (by decide)
  have F621 := Q 2 1 (by decide) (by decide) (by decide)
  have F541 := P 4 1 (by decide) (by decide) (by decide)
  have rD : 0 < D1 - Q1 := by
    have e : face K 5 0 6 = -(D1 - Q1) := by rw [hD1, hQ1]; simp [face, R, hK, pts, det3]; ring
    rwa [e, neg_lt_zero] at F3
  have iq : d < b * i := by
    have e : face K 6 2 1 = g * (b * i - d) := by simp [face, R, hK, pts, det3]; ring
    rw [e] at F621
    have := pos_of_mul_pos_right F621 g0.le
    linarith
  have L0 : d * m < b * f := by
    have e : face K 5 1 3 = -(g * (b * f - d * m)) := by simp [face, R, hK, pts, det3]; ring
    rw [e, neg_lt_zero] at F513
    have := pos_of_mul_pos_right F513 g0.le
    linarith
  have a1 : 0 < a - 1 := pos_of_mul_pos_right ((mul_pos b0 j0).trans_le Kn) d0.le
  have g1 : g < 1 := by
    have : g * 1 < g * a := mul_lt_mul_of_pos_left (by linarith) g0
    linarith
  have Kn' : g * (b * (1 - i)) ≤ d * (1 - g) := by linear_combination (mul_le_mul_of_nonneg_left Kn g0.le) + d * ga
  have s01 : P1 * D0 < P0 * Q1 := by rw [hP1, hD0, hP0, hQ1]; exact S01
  have P00 : 0 < P0 := pos_of_mul_pos_left ((mul_pos P10 D00).trans s01) Q10.le
  have B3' : b * P0 ≤ H + m * D0 := by rw [hP0, hH, hD0]; exact B3
  have HQ : D0 - H = D1 - Q1 := by rw [hD0, hH, hD1, hQ1]; ring
  have kQ : k * Q1 = (1 - J) * D1 - c * P1 := by rw [hQ1, hD1, hP1]; ring
  have N0' : b * P1 < m * Q1 := by rw [hP1, hQ1]; exact N0
  have T0' : (m - a + 1) * Q1 < b * P1 := by rw [hP1, hQ1]; exact T0
  have mD : m * D0 < D1 := by
    have h1 : J * (m * Q1) ≤ (1 - J) * D1 := by
      have := mul_le_mul_of_nonneg_right Jm Q10.le
      have := mul_pos c0 P10
      rw [← mul_assoc]; linarith
    have h2 : (1 - J) * D0 < J * Q1 := by
      have e : J * Q1 - (1 - J) * D0 = c * (J - i) := by rw [hQ1, hD0]; ring
      have := mul_pos c0 (sub_pos.2 iJ)
      linarith
    have h3 : (1 - J) * (m * D0) < J * (m * Q1) := by linear_combination mul_lt_mul_of_pos_left h2 m0
    exact lt_of_mul_lt_mul_left (h3.trans_le h1) J1'.le
  have D0P : 0 < D0 - P0 := by
    have e : face K 6 0 4 = D0 - P0 := by rw [hD0, hP0]; simp [face, R, hK, pts, det3]; ring
    exact e ▸ Q 0 4 (by decide) (by decide) (by decide)
  have s1lt : P1 < Q1 := by
    have : P1 * D0 < D0 * Q1 := s01.trans (mul_lt_mul_of_pos_right (by linarith) Q10)
    exact lt_of_mul_lt_mul_left (by linarith) D00.le
  have cj : c * (1 - i) < d * J := by
    have e : J * (f - d - 0) * Q1 - (1 - i) * (1 - c - k) * Q1 = (1 - i) * (D1 - Q1) + (c * (1 - i) - d * J) * (Q1 - P1) := by
      rw [hQ1, hD1, hP1]; ring
    have h1 := mul_le_mul_of_nonneg_right E Q10.le
    have h2 := mul_pos j0 rD
    by_contra h
    push Not at h
    have := mul_nonneg (sub_nonneg.2 h) (sub_pos.2 s1lt).le
    linarith
  -- the views
  obtain ⟨u, hu⟩ : ∃ u : ℝ³, u = !₂[-(J * Q1), -(c * Q1), D1 - k * Q1] := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ³, z = !₂[0, 0, -1] := ⟨_, rfl⟩
  have fjk : (1 - i) * k < f := by
    have := mul_pos J0 f0
    linarith
  have a3 : 0 < c * (f - (1 - i) * k) + J * d * k := add_pos (mul_pos c0 (sub_pos.2 fjk)) (mul_pos (mul_pos J0 d0) k0)
  have a2 : c * m * Q1 < b * (c * (f - (1 - i) * k) + J * d * k) := by
    have e : c * (f - (1 - i) * k) + J * d * k = J * D1 + c * P1 := by rw [hD1, hP1]; ring
    have dn : d * (m * Q1 - b * P1) < b * ((1 - i) * D1) := by
      have e2 : b * ((1 - i) * D1) - d * (m * Q1 - b * P1) = Q1 * (b * f - d * m) := by rw [hD1, hQ1, hP1]; ring
      have := mul_pos Q10 (sub_pos.2 L0)
      linarith
    have n0 : 0 < m * Q1 - b * P1 := sub_pos.2 N0'
    have h1 : (1 - i) * (c * (m * Q1 - b * P1)) < (1 - i) * (J * (b * D1)) := by
      linear_combination (mul_lt_mul_of_pos_right cj n0) + mul_lt_mul_of_pos_left dn J0
    have h2 := lt_of_mul_lt_mul_left h1 j0.le
    rw [e]; linear_combination h2
  have D1k : 0 < D1 - P1 := by linarith
  have h610 : face K 6 1 0 = g * (J * a * d + J * b * f - J * b - J * d * m + a * c * i - b * i * k + b * i + c * f - c * i * m - c + d * k - d) := by
    have e : g = a⁻¹ := hg
    have a0' := a0.ne'
    simp [face, R, hK, pts, det3, e]; field_simp; ring
  obtain ⟨V, hV⟩ : ∃ V, V = J * a * d + J * b * f - J * b - J * d * m + a * c * i - b * i * k + b * i + c * f - c * i * m - c + d * k - d := ⟨_, rfl⟩
  have V0 : 0 < V := by rw [h610, ← hV] at F610; exact pos_of_mul_pos_right F610 g0.le
  have RA : ∀ q, NegLex (det3 (K (R (q + 1)) - K (R q)) (K 5 - K (R q)) u) (det3 (K (R (q + 1)) - K (R q)) (K 5 - K (R q)) z)
      (det3 (K (R (q + 1)) - K (R q)) (K 5 - K (R q)) z) := by
    have e0 : det3 (K (R 1) - K (R 0)) (K 5 - K (R 0)) u = 0 := by rw [hu, hD1, hQ1]; simp [R, hK, pts, det3]; ring
    have z0 : det3 (K (R 1) - K (R 0)) (K 5 - K (R 0)) z = -Q1 := by rw [hz, hQ1]; simp [R, hK, pts, det3]; ring
    have e1 : det3 (K (R 2) - K (R 1)) (K 5 - K (R 1)) u = face K 5 0 2 * (J * d - c * (1 - i)) := by rw [hu, hD1, hQ1]; simp [face, R, hK, pts, det3]; ring
    have e2 : det3 (K (R 3) - K (R 2)) (K 5 - K (R 2)) u = -(g * (b * (c * (f - (1 - i) * k) + J * d * k) - c * m * Q1)) := by rw [hu, hD1, hQ1]; simp [R, hK, pts, det3]; ring
    have e3 : det3 (K (R 4) - K (R 3)) (K 5 - K (R 3)) u = -(c * (f - (1 - i) * k) + J * d * k) := by rw [hu, hD1, hQ1]; simp [R, hK, pts, det3]; ring
    have e4 : det3 (K (R 0) - K (R 4)) (K 5 - K (R 4)) u = -(c * (D1 - P1)) := by rw [hu, hD1, hQ1, hP1]; simp [R, hK, pts, det3]; ring
    intro q
    fin_cases q
    · exact Or.inr ⟨e0, Or.inl (show det3 (K (R 1) - K (R 0)) (K 5 - K (R 0)) z < 0 by rw [z0]; linarith)⟩
    · refine NegLex.of_neg (show det3 (K (R 2) - K (R 1)) (K 5 - K (R 1)) u < 0 from ?_)
      rw [e1]; exact mul_neg_of_neg_of_pos F502 (by linarith)
    · refine NegLex.of_neg (show det3 (K (R 3) - K (R 2)) (K 5 - K (R 2)) u < 0 from ?_)
      rw [e2, neg_lt_zero]; exact mul_pos g0 (sub_pos.2 a2)
    · refine NegLex.of_neg (show det3 (K (R 4) - K (R 3)) (K 5 - K (R 3)) u < 0 from ?_)
      rw [e3]; linarith
    · refine NegLex.of_neg (show det3 (K (R 0) - K (R 4)) (K 5 - K (R 4)) u < 0 from ?_)
      rw [e4, neg_lt_zero]; exact mul_pos c0 D1k
  have RB : ∀ q, NegLex (det3 (K (R (q + 1)) - K (R q)) (K 6 - K (R q)) u) (det3 (K (R (q + 1)) - K (R q)) (K 6 - K (R q)) z)
      (det3 (K (R (q + 1)) - K (R q)) (K 6 - K (R q)) z) := by
    have e0 : det3 (K (R 1) - K (R 0)) (K 6 - K (R 0)) u = -(D0 * (D1 - Q1)) := by rw [hu, hD1, hQ1, hD0]; simp [R, hK, pts, det3]; ring
    have e1 : det3 (K (R 2) - K (R 1)) (K 6 - K (R 1)) u = -(g * (Q1 * V + (b * i - d) * (D1 - Q1))) := by
      have e : g = a⁻¹ := hg
      have a0' := a0.ne'
      rw [hu, hD1, hQ1, hV]; simp [R, hK, pts, det3, e]; field_simp; ring
    have e2 : det3 (K (R 3) - K (R 2)) (K 6 - K (R 2)) u = -(g * ((J * b + c) * Q1)) := by rw [hu, hD1, hQ1]; simp [R, hK, pts, det3]; ring
    have e3 : det3 (K (R 4) - K (R 3)) (K 6 - K (R 3)) u = -(J * Q1) := by rw [hu, hD1, hQ1]; simp [R, hK, pts, det3]
    have e4 : det3 (K (R 0) - K (R 4)) (K 6 - K (R 4)) u = -(J * (D1 - Q1)) := by rw [hu, hD1, hQ1]; simp [R, hK, pts, det3]; ring
    intro q
    refine NegLex.of_neg ?_
    fin_cases q
    · show det3 (K (R 1) - K (R 0)) (K 6 - K (R 0)) u < 0
      rw [e0, neg_lt_zero]; exact mul_pos D00 rD
    · show det3 (K (R 2) - K (R 1)) (K 6 - K (R 1)) u < 0
      rw [e1, neg_lt_zero]; exact mul_pos g0 (add_pos (mul_pos Q10 V0) (mul_pos (sub_pos.2 iq) rD))
    · show det3 (K (R 3) - K (R 2)) (K 6 - K (R 2)) u < 0
      rw [e2, neg_lt_zero]; exact mul_pos g0 (mul_pos (add_pos (mul_pos J0 b0) c0) Q10)
    · show det3 (K (R 4) - K (R 3)) (K 6 - K (R 3)) u < 0
      rw [e3, neg_lt_zero]; exact mul_pos J0 Q10
    · show det3 (K (R 0) - K (R 4)) (K 6 - K (R 4)) u < 0
      rw [e4, neg_lt_zero]; exact mul_pos J0 rD
  -- the number `l` of the second view
  have Hb : 0 < D0 - H := HQ ▸ rD
  obtain ⟨l, l0, l1, lm, lU, lcase⟩ : ∃ l, 0 ≤ l ∧ b * P0 ≤ H + l * D0 ∧ l ≤ m ∧ (1 - b) * k + l * (1 - J - c) ≤ 0 ∧
      (b * P0 = H + l * D0 ∨ (l = 0 ∧ 1 ≤ b) ∨ (b < 1 ∧ (1 - b) * k + l * (1 - J - c) = 0 ∧ 1 < J + c)) := by
    obtain ⟨l2, hl2⟩ : ∃ t, t = (b * P0 - H) / D0 := ⟨_, rfl⟩
    have e2 : l2 * D0 = b * P0 - H := by rw [hl2, div_mul_cancel₀ _ D00.ne']
    have l2m : l2 ≤ m := le_of_mul_le_mul_right (by linarith) D00
    have mono : ∀ t, l2 ≤ t → b * P0 ≤ H + t * D0 := fun t h => by
      have := mul_le_mul_of_nonneg_right h D00.le
      linarith
    rcases le_or_gt 1 b with b1 | b1
    · have U : ∀ t, 0 ≤ t → t ≤ m → (1 - b) * k + t * (1 - J - c) ≤ 0 := by
        intro t t0 tm
        have h1 : (1 - b) * k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) k0.le
        rcases le_or_gt (1 - J - c) 0 with h | h
        · have := mul_nonpos_of_nonneg_of_nonpos t0 h
          linarith
        · have := mul_le_mul_of_nonneg_right tm h.le
          linarith
      rcases le_total l2 0 with h | h
      · exact ⟨0, le_rfl, mono 0 h, m0.le, U 0 le_rfl m0.le, Or.inr (Or.inl ⟨rfl, b1⟩)⟩
      · exact ⟨l2, h, mono l2 le_rfl, l2m, U l2 h l2m, Or.inl (by linarith)⟩
    · have h1 : 0 < (1 - b) * k := mul_pos (sub_pos.2 b1) k0
      have Jc : 1 < J + c := by
        by_contra h
        push Not at h
        have := mul_nonneg m0.le (show 0 ≤ 1 - J - c by linarith)
        linarith
      have Jc0 : 0 < J + c - 1 := by linarith
      obtain ⟨l3, hl3⟩ : ∃ t, t = (1 - b) * k / (J + c - 1) := ⟨_, rfl⟩
      have e3 : l3 * (J + c - 1) = (1 - b) * k := by rw [hl3, div_mul_cancel₀ _ Jc0.ne']
      have l30 : 0 ≤ l3 := hl3 ▸ div_nonneg h1.le Jc0.le
      have l3m : l3 ≤ m := le_of_mul_le_mul_right (by linarith) Jc0
      have U : ∀ t, l3 ≤ t → (1 - b) * k + t * (1 - J - c) ≤ 0 := fun t h => by
        have := mul_le_mul_of_nonneg_right h Jc0.le
        linarith
      rcases le_total l2 l3 with h | h
      · exact ⟨l3, l30, mono l3 h, l3m, U l3 le_rfl, Or.inr (Or.inr ⟨b1, by linarith, Jc⟩)⟩
      · exact ⟨l2, l30.trans h, mono l2 le_rfl, l2m, U l2 h, Or.inl (by linarith)⟩
  -- the two forms at `W`
  obtain ⟨EV, hEV⟩ : ∃ t, t = H - b * P0 + l * D0 := ⟨_, rfl⟩
  obtain ⟨EU, hEU⟩ : ∃ t, t = D1 - b * P1 + l * Q1 := ⟨_, rfl⟩
  have EV0 : 0 ≤ EV := by linarith
  have EU0 : 0 < EU := by
    have h3 : (b * P1) * D0 ≤ ((1 + l) * Q1) * D0 := by
      have h4 := mul_le_mul_of_nonneg_left s01.le b0.le
      have h5 := mul_le_mul_of_nonneg_right (show b * P0 ≤ D0 + l * D0 by linarith) Q10.le
      linear_combination h4 + h5
    have h6 := le_of_mul_le_mul_right h3 D00
    linarith
  have lk : J * l ≤ k := (mul_le_mul_of_nonneg_left lm J0.le).trans Jm
  -- the turns of the ring at `-W`
  have T401 : det3 (K 0 - K 4) (K 1 - K 0) !₂[-1, b, -l] ≤ 0 := by
    obtain ⟨T, hT⟩ : ∃ T, T = det3 (K 0 - K 4) (K 1 - K 0) !₂[-1, b, -l] := ⟨_, rfl⟩
    rw [← hT]
    have main : T * (D1 - Q1) = (D1 - P1) * EV - (D0 - P0) * EU := by
      rw [hT, hEV, hEU, hD1, hQ1, hD0, hP1, hP0, hH]; simp [hK, pts, det3]; ring
    suffices T * (D1 - Q1) ≤ 0 from nonpos_of_mul_nonpos_left this rD
    rcases lcase with h | ⟨h, b1⟩ | ⟨b1, h, Jc⟩
    · have : EV = 0 := by rw [hEV]; linarith
      rw [main, this, mul_zero, zero_sub, neg_nonpos]; exact mul_nonneg D0P.le EU0.le
    · have e : (D1 - P1) * EV - (D0 - P0) * EU = -((D1 - P1) * (D0 - H) + (b - 1) * (P0 * D1 - P1 * D0)) - (D0 - H - (D1 - Q1)) * 0 := by
        rw [hEV, hEU, h]; ring
      have h2 : 0 ≤ P0 * D1 - P1 * D0 := by
        have := mul_le_mul_of_nonneg_left (show Q1 ≤ D1 by linarith) P00.le
        linarith
      rw [main, e, mul_zero, sub_zero, neg_nonpos]
      exact add_nonneg (mul_nonneg D1k.le Hb.le) (mul_nonneg (sub_nonneg.2 b1) h2)
    · have key : T * (J + c + k - 1) = (k * (1 - i + d) - (1 - J - c) * f) * (1 - c - k + J * (l - b))
          - (J * (1 + d - f) - (1 - c - k) * i) * ((1 - b) * k + l * (1 - J - c)) := by
        rw [hT]; simp [hK, pts, det3]; ring
      have F : 0 < k * (1 - i + d) - (1 - J - c) * f := by
        have e : face K 5 4 1 = -(k * (1 - i + d) - (1 - J - c) * f) := by simp [face, R, hK, pts, det3]; ring
        rwa [e, neg_lt_zero] at F541
      have G : 1 - c - k + J * (l - b) ≤ 0 := by
        have := mul_le_mul_of_nonneg_left lm J0.le
        linarith
      have : T * (J + c + k - 1) ≤ 0 := by
        rw [key, h, mul_zero, sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos F.le G
      have T0 : T ≤ 0 := nonpos_of_mul_nonpos_left this (by linarith)
      exact mul_nonpos_of_nonpos_of_nonneg T0 rD.le
  have T012 : det3 (K 1 - K 0) (K 2 - K 1) !₂[-1, b, -l] ≤ 0 := by
    obtain ⟨A1, hA1⟩ : ∃ t, t = (a - 1) * D1 - m * Q1 + b * P1 := ⟨_, rfl⟩
    obtain ⟨A0, hA0⟩ : ∃ t, t = (a - m) * D0 - H + b * P0 := ⟨_, rfl⟩
    have main : ∀ t, det3 (K 1 - K 0) (K 2 - K 1) !₂[-1, b, -t] * (D1 - Q1) = g * (A1 * (H - b * P0 + t * D0) - A0 * (D1 - b * P1 + t * Q1)) := by
      intro t
      have e : g = a⁻¹ := hg
      have a0' := a0.ne'
      rw [hA1, hA0, hD1, hQ1, hD0, hP1, hP0, hH]; simp [hK, pts, det3, e]; field_simp; ring
    have am : H - b * P0 < (a - m) * D0 := by
      have h1 : 0 < (a - 1 - m) * Q1 + b * P1 := by linarith
      have h2 : (b * P1) * D0 ≤ (b * P0) * Q1 := by linear_combination mul_le_mul_of_nonneg_left s01.le b0.le
      have h3 : Q1 * (D0 - H) > 0 := mul_pos Q10 Hb
      have h4 := mul_pos h1 D00
      have h5 : 0 < ((a - m) * D0 - H + b * P0) * Q1 := by linear_combination h4 + h2 + h3
      have := pos_of_mul_pos_left h5 Q10.le
      linarith
    have A00 : 0 < A0 := by linarith
    have end1 : ∀ t, H + t * D0 = b * P0 → t ≤ m → A1 * (H - b * P0 + t * D0) - A0 * (D1 - b * P1 + t * Q1) ≤ 0 := by
      intro t h _
      have : H - b * P0 + t * D0 = 0 := by linarith
      have U : 0 ≤ D1 - b * P1 + t * Q1 := by
        have e : (D1 - b * P1 + t * Q1) * D0 = D0 * D1 - b * (P1 * D0 - P0 * Q1) - H * Q1 := by
          linear_combination Q1 * h
        have h2 : 0 ≤ b * (P0 * Q1 - P1 * D0) := mul_nonneg b0.le (by linarith)
        have h3 : H * Q1 ≤ D0 * D1 := by
          have := mul_le_mul (show H ≤ D0 by linarith) (show Q1 ≤ D1 by linarith) Q10.le D00.le
          linarith
        exact nonneg_of_mul_nonneg_left (show 0 ≤ (D1 - b * P1 + t * Q1) * D0 by linarith) D00
      rw [this, mul_zero, zero_sub, neg_nonpos]; exact mul_nonneg A00.le U
    have endm : A1 * (H - b * P0 + m * D0) - A0 * (D1 - b * P1 + m * Q1) ≤ 0 := by
      have e : A1 * (H - b * P0 + m * D0) - A0 * (D1 - b * P1 + m * Q1)
          = -(a * ((D1 - Q1) * (D1 - D0 * m) + b * (P0 * D1 - P1 * D0))) := by
        have h : H = D0 - (D1 - Q1) := by linarith
        rw [hA1, hA0, h]; ring
      have h1 : 0 ≤ (D1 - Q1) * (D1 - D0 * m) := mul_nonneg rD.le (by linarith)
      have h2 : 0 ≤ P0 * D1 - P1 * D0 := by
        have := mul_le_mul_of_nonneg_left (show Q1 ≤ D1 by linarith) P00.le
        linarith
      rw [e, neg_nonpos]; exact mul_nonneg a0.le (add_nonneg h1 (mul_nonneg b0.le h2))
    have low : ∃ lo, lo ≤ l ∧ A1 * (H - b * P0 + lo * D0) - A0 * (D1 - b * P1 + lo * Q1) ≤ 0 := by
      rcases le_total (b * P0) H with h | h
      · refine ⟨0, l0, ?_⟩
        rw [zero_mul, zero_mul, add_zero, add_zero]
        have e : A1 * (H - b * P0) - A0 * (D1 - b * P1)
            = -((D1 - Q1) * ((a - m) * D1 - m * (H - b * P0)) + (a - m) * b * (P0 * D1 - P1 * D0)) := by
          have h : H = D0 - (D1 - Q1) := by linarith
          rw [hA1, hA0, h]; ring
        have am0 : 0 < a - m := pos_of_mul_pos_left (show 0 < (a - m) * D0 by linarith) D00.le
        have h1 : m * (H - b * P0) ≤ (a - m) * D1 := by
          have h3 := mul_le_mul_of_nonneg_left am.le m0.le
          have h4 := mul_le_mul_of_nonneg_left mD.le am0.le
          linear_combination h3 + h4
        have h2 : 0 ≤ P0 * D1 - P1 * D0 := by
          have := mul_le_mul_of_nonneg_left (show Q1 ≤ D1 by linarith) P00.le
          linarith
        rw [e, neg_nonpos]
        exact add_nonneg (mul_nonneg rD.le (by linarith)) (mul_nonneg (mul_nonneg am0.le b0.le) h2)
      · obtain ⟨t, ht⟩ : ∃ t, t = (b * P0 - H) / D0 := ⟨_, rfl⟩
        have e2 : t * D0 = b * P0 - H := by rw [ht, div_mul_cancel₀ _ D00.ne']
        have tl : t ≤ l := le_of_mul_le_mul_right (by linarith) D00
        exact ⟨t, tl, end1 t (by linarith) (tl.trans lm)⟩
    have all : A1 * (H - b * P0 + l * D0) - A0 * (D1 - b * P1 + l * Q1) ≤ 0 := by
      obtain ⟨lo, lol, hlo⟩ := low
      rcases le_total 0 (A1 * D0 - A0 * Q1) with h | h
      · have := mul_le_mul_of_nonneg_right lm h
        linear_combination this + endm
      · have := mul_le_mul_of_nonpos_right lol h
        linear_combination this + hlo
    have h := main l
    have : det3 (K 1 - K 0) (K 2 - K 1) !₂[-1, b, -l] * (D1 - Q1) ≤ 0 := h ▸ mul_nonpos_of_nonneg_of_nonpos g0.le all
    exact nonpos_of_mul_nonpos_left this rD
  obtain ⟨w, hw⟩ : ∃ w : ℝ³, w = !₂[-1, b, -l] := ⟨_, rfl⟩
  have Hw : ∀ q, 0 ≤ -1 * turn (k := 2) K R q w := by
    intro q
    have t1 : det3 (K 2 - K 1) (K 3 - K 2) w ≤ 0 := by
      have e : det3 (K 2 - K 1) (K 3 - K 2) w = -(g * ((m - l) * (b * i - d))) := by rw [hw]; simp [hK, pts, det3]; ring
      rw [e, neg_nonpos]; exact mul_nonneg g0.le (mul_nonneg (by linarith) (by linarith))
    have t2 : det3 (K 3 - K 2) (K 4 - K 3) w ≤ 0 := by
      have e : det3 (K 3 - K 2) (K 4 - K 3) w = -(g * (m - l)) := by rw [hw]; simp [hK, pts, det3]; ring
      rw [e, neg_nonpos]; exact mul_nonneg g0.le (by linarith)
    have t3 : det3 (K 4 - K 3) (K 0 - K 4) w ≤ 0 := by
      have e : det3 (K 4 - K 3) (K 0 - K 4) w = -(k - J * l) := by rw [hw]; simp [hK, pts, det3]; ring
      rw [e, neg_nonpos]; linarith
    rw [neg_one_mul, neg_nonneg]
    fin_cases q
    · show det3 (K 1 - K 0) (K 2 - K 1) w ≤ 0
      exact hw ▸ T012
    · exact t1
    · exact t2
    · exact t3
    · show det3 (K 0 - K 4) (K 1 - K 0) w ≤ 0
      exact hw ▸ T401
  -- the second outline
  have closed : ∀ q j, 0 ≤ det3 (K ((![0, 5, 3, 6] : Fin 4 → Fin 7) (q + 1)) - K ((![0, 5, 3, 6] : Fin 4 → Fin 7) q)) (K j - K ((![0, 5, 3, 6] : Fin 4 → Fin 7) q)) w := by
    have lJ : J * l ≤ J * m := mul_le_mul_of_nonneg_left lm J0.le
    refine apexClosed FS ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have e : det3 (K 5 - K 0) (K 1 - K 0) w = EU := by rw [hw, hEU, hD1, hP1, hQ1]; simp [hK, pts, det3]; ring
      rw [e]; exact EU0.le
    · have e : det3 (K 5 - K 0) (K 4 - K 0) w = -((1 - b) * k + l * (1 - J - c)) := by rw [hw]; simp [hK, pts, det3]; ring
      rw [e]; linarith
    · have e : det3 (K 3 - K 5) (K 2 - K 5) w = g * (b * (m - l)) := by rw [hw]; simp [hK, pts, det3]; ring
      rw [e]; exact mul_nonneg g0.le (mul_nonneg b0.le (by linarith))
    · have e : det3 (K 3 - K 5) (K 4 - K 5) w = l := by rw [hw]; simp [hK, pts, det3]
      rw [e]; exact l0
    · have e : det3 (K 6 - K 3) (K 2 - K 3) w = 0 := by rw [hw]; simp [hK, pts, det3]; ring
      rw [e]
    · have e : det3 (K 6 - K 3) (K 4 - K 3) w = 1 := by rw [hw]; simp [hK, pts, det3]
      rw [e]; exact zero_le_one
    · have e : det3 (K 0 - K 6) (K 1 - K 6) w = EV := by rw [hw, hEV, hH, hP0, hD0]; simp [hK, pts, det3]; ring
      rw [e]; exact EV0
    · have e : det3 (K 0 - K 6) (K 4 - K 6) w = J * (b - l) - (1 - c - k) := by rw [hw]; simp [hK, pts, det3]; ring
      rw [e]; linarith
  -- a strict view of the second outline
  have dL : ∀ a b c, det3 (L a) (L b) (L c) = det3 (L !₂[1, 0, 0]) (L !₂[0, 1, 0]) (L !₂[0, 0, 1]) * det3 a b c := fun a b c => det3_map L a b c
  set Δ := det3 (L !₂[1, 0, 0]) (L !₂[0, 1, 0]) (L !₂[0, 0, 1]) with hΔ'
  obtain ⟨z0, hz0⟩ : ∃ z0 : ℝ³, ∀ q j, j ≠ (![0, 5, 3, 6] : Fin 4 → Fin 7) q → j ≠ (![0, 5, 3, 6] : Fin 4 → Fin 7) (q + 1) →
      0 < det3 (K ((![0, 5, 3, 6] : Fin 4 → Fin 7) (q + 1)) - K ((![0, 5, 3, 6] : Fin 4 → Fin 7) q)) (K j - K ((![0, 5, 3, 6] : Fin 4 → Fin 7) q)) z0 := by
    obtain ⟨s, -, hs⟩ := PentagonOutline.turns_of_outline (k := 3) (by norm_num) (by decide) O
    obtain ⟨y, hy⟩ : ∃ y : ℝ³, y = !₂[det3 v (L !₂[0, 1, 0]) (L !₂[0, 0, 1]), det3 (L !₂[1, 0, 0]) v (L !₂[0, 0, 1]), det3 (L !₂[1, 0, 0]) (L !₂[0, 1, 0]) v] := ⟨_, rfl⟩
    have Ly : L y = Δ • v := by
      have e : y = y 0 • !₂[1, 0, 0] + y 1 • !₂[0, 1, 0] + y 2 • !₂[0, 0, 1] := by
        ext n; fin_cases n <;> simp
      rw [e, map_add, map_add, map_smul, map_smul, map_smul, hΔ', hy]
      ext n; fin_cases n <;> simp [det3] <;> ring
    refine ⟨s • y, fun q j h1 h2 => ?_⟩
    have := hs q j h1 h2
    have ex : ∀ p q, x p - x q = L (K p - K q) := fun p q => by rw [hx p, hx q, add_sub_add_left_eq_sub, ← map_sub]
    rw [LeverPentagon.S, ex, ex] at this
    have e : ∀ a b : ℝ³, det3 (L a) (L b) (s • v) = det3 a b (s • y) := by
      intro a b
      have h := dL a b (s • y)
      rw [map_smul, Ly, smul_comm] at h
      have h' : det3 (L a) (L b) (Δ • s • v) = Δ * det3 (L a) (L b) (s • v) := by simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
      rw [h'] at h
      exact mul_left_cancel₀ hL h
    rwa [e] at this
  have hW : Tendsto (fun t : ℝ => w + t • z0) (𝓝 0) (𝓝 w) := by
    have e : Continuous fun t : ℝ => w + t • z0 := by fun_prop
    simpa using e.tendsto 0
  have Wq : ∀ᶠ t in 𝓝[>] (0:ℝ), Strict K ![0, 5, 3, 6] 1 (w + t • z0) := by
    refine strict1 fun q j h1 h2 => ?_
    simp only [one_mul]
    rcases (closed q j).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, hz0 q j h1 h2⟩
  -- the first view
  have Hq : ∀ q, 1 * turn (k := 1) K ![0, 5, 3, 6] q u < 0 ∨ 1 * turn (k := 1) K ![0, 5, 3, 6] q u = 0 ∧ 1 * turn (k := 1) K ![0, 5, 3, 6] q z ≤ 0 := by
    intro q
    have e0 : turn (k := 1) K ![0, 5, 3, 6] 0 u = -(c * D1) := by rw [hu]; simp [turn, hK, pts, det3]; ring
    have e1 : turn (k := 1) K ![0, 5, 3, 6] 1 u = -(c * Q1) := by rw [hu]; simp [turn, hK, pts, det3]
    have e2 : turn (k := 1) K ![0, 5, 3, 6] 2 u = 0 := by rw [hu]; simp [turn, hK, pts, det3]; ring
    have e2' : turn (k := 1) K ![0, 5, 3, 6] 2 z = 0 := by rw [hz]; simp [turn, hK, pts, det3]
    have e3 : turn (k := 1) K ![0, 5, 3, 6] 3 u = -(c * (D1 - Q1)) := by rw [hu, hD1, hQ1]; simp [turn, hK, pts, det3]; ring
    simp only [one_mul]
    fin_cases q
    · exact Or.inl (show turn (k := 1) K ![0, 5, 3, 6] 0 u < 0 by rw [e0, neg_lt_zero]; exact mul_pos c0 (by linarith))
    · exact Or.inl (show turn (k := 1) K ![0, 5, 3, 6] 1 u < 0 by rw [e1, neg_lt_zero]; exact mul_pos c0 Q10)
    · exact Or.inr ⟨e2, e2'.le⟩
    · exact Or.inl (show turn (k := 1) K ![0, 5, 3, 6] 3 u < 0 by rw [e3, neg_lt_zero]; exact mul_pos c0 rD)
  have Ev : ∀ᶠ δ in 𝓝[>] (0:ℝ), Strict K R (-1) (u + δ • z) ∧ ∀ q, 1 * turn (k := 1) K ![0, 5, 3, 6] q (u + δ • z) ≤ 0 := by
    refine (ringStrict FS RA RB).and (eventually_all.2 fun q => (ev_le (Hq q)).mono fun δ h => ?_)
    simp only [turn, det3_add] at h ⊢; linear_combination h
  obtain ⟨δ, ⟨hv, hq⟩, (δ0 : 0 < δ)⟩ := (Ev.and self_mem_nhdsWithin).exists
  refine two (k := 2) (l := 1) (r := R) (r' := ![0, 5, 3, 6]) hx hL (by decide) (by decide) (fun h => ?_) (fun h => ?_)
    hv Hw hq hW Wq
  · have := congrArg (fun u : ℝ³ => u 0) h
    simp [hu, hz, J0.ne', Q10.ne'] at this
  · have := congrArg (fun u : ℝ³ => u 0) h
    simp [hw] at this

/-! ### The tree -/

theorem tree {x : Fin 7 → ℝ³} {σ a b m i d f J c k : ℝ} {v : ℝ³}
    (h5 : x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3))
    (h0 : x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3))
    (h1 : x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3))
    (hΔ : det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0) (F : HasBipyramidFaces x σ) (O : HasOutline x v ![0, 5, 3, 6])
    (a0 : 0 < a) (b0 : 0 < b) (m0 : 0 < m) (i0 : 0 < i) (d0 : 0 < d) (f0 : 0 < f) (J0 : 0 < J) (c0 : 0 < c) (k0 : 0 < k) (iJ : i < J) (J1 : J < 1)
    (S1 : (1 - i) * k < (1 - J) * f)
    (S01 : ((1 - J) * f - (1 - i) * k) * (J * d + c * i) < (i * (1 - k) - J * (1 - f)) * (c * (1 - i) + d * (1 - J)))
    (N0 : b * ((1 - J) * f - (1 - i) * k) < m * (c * (1 - i) + d * (1 - J)))
    (T0 : (m - a + 1) * (c * (1 - i) + d * (1 - J)) < b * ((1 - J) * f - (1 - i) * k))
    (B1 : (1 - b) * k + m * (1 - J - c) < 0) (B2 : 1 - c - k + J * (m - b) < 0)
    (B3 : b * (i * (1 - k) - J * (1 - f)) ≤ (1 - k) * d + c * (1 - f) + m * (J * d + c * i))
    (Kn : b * (1 - i) ≤ d * (a - 1)) (Jm : J * m ≤ k) :
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => A (x i)) := by
  rcases le_or_gt (J * (f - d)) ((1 - i) * (1 - c - k)) with E | E
  · exact ringAndApexes h5 h0 h1 hΔ F O a0 b0 m0 i0 d0 f0 J0 c0 k0 iJ J1 S1 S01 N0 T0 B1 B2 B3 Kn Jm E
  have i1 : i < 1 := iJ.trans J1
  have j0 : 0 < 1 - i := sub_pos.2 i1
  -- what the faces say
  obtain ⟨iq, L0, rD⟩ := faceFacts h5 h0 h1 hΔ F a0 c0 d0 f0 k0
  have a1 : 0 < a - 1 := pos_of_mul_pos_right ((mul_pos b0 j0).trans_le Kn) d0.le
  have ai : 1 < a * i := by
    have h2 : (1 - i) * d < (a - 1) * i * d := by
      have h3 := mul_le_mul_of_nonneg_left Kn i0.le
      have h4 := mul_lt_mul_of_pos_left iq j0
      linear_combination h3 + h4
    have := lt_of_mul_lt_mul_right h2 d0.le
    linarith
  have fim : i * m < f := by
    have h2 : (1 - i) * (J * m) ≤ (1 - i) * k := mul_le_mul_of_nonneg_left Jm j0.le
    have h3 : (1 - J) * (i * m) ≤ (1 - i) * (J * m) := by
      have := mul_nonneg m0.le (sub_nonneg.2 iJ.le)
      linear_combination this
    exact lt_of_mul_lt_mul_left ((h3.trans h2).trans_lt S1) (sub_pos.2 J1).le
  have Y0 : 1 < a * i + f - i * m := by linarith
  have C1 : (1 - i) * m < f * (a - 1) := by
    have h2 := mul_le_mul_of_nonneg_left Kn f0.le
    have h3 := mul_lt_mul_of_pos_left L0 j0
    have h4 : d * ((1 - i) * m) < d * (f * (a - 1)) := by linear_combination h3 + h2
    exact lt_of_mul_lt_mul_left h4 d0.le
  have P0 : (1 - f) * J < i * (1 - k) := by
    have Q10 : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 j0) (mul_pos d0 (sub_pos.2 J1))
    have D00 : 0 < J * d + c * i := add_pos (mul_pos J0 d0) (mul_pos c0 i0)
    have h2 := (mul_pos (sub_pos.2 S1) D00).trans S01
    have := pos_of_mul_pos_left h2 Q10.le
    linarith
  rcases le_or_gt (1 - i + d) f with t | t
  · exact atRingEdge h5 h0 h1 hΔ a0 m0 J0 k0 i0 i1 d0 t (by linarith) P0 C1 (by linarith)
  rcases le_total ((J + c - 1) * (a * i + f - i * m - 1)) (k * (b * i - d)) with V | V
  · exact ringAndQuad h5 h0 h1 hΔ F a0 b0 i0 d0 f0 J0 c0 k0 i1 J1 S1.le S01 Kn Y0 E t V
  have X0 : 0 < k * (b * i - d) := mul_pos k0 (sub_pos.2 iq)
  have Jc : 1 < J + c := by
    have := pos_of_mul_pos_left (X0.trans_le V) (show 0 ≤ a * i + f - i * m - 1 by linarith)
    linarith
  have pbc : k * (b * (1 - i) - d * (a - 1)) ≤ (J + c - 1) * (f * (a - 1) - m * (1 - i)) :=
    (mul_nonpos_of_nonneg_of_nonpos k0.le (by linarith)).trans (mul_nonneg (by linarith) (by linarith))
  exact bipyramidWithAnOutlineNextToTheApexEdge51IsLocallyRupert x a b m i d f J c k h5 h0 h1 hΔ J0 J1 Jc d0 k0 m0 i0 iq L0 (by linarith) E (by linarith) pbc V

/-! ### The theorems -/

theorem _root_.MinimalityExtra.bipyramidWithAQuadrilateralAtARingEdgeIsLocallyRupert : BipyramidWithAQuadrilateralAtARingEdgeIsLocallyRupert :=
  fun _ _ _ _ _ _ _ _ _ _ h5 h0 h1 hΔ a0 m0 J0 k0 i0 i1 d0 fd A1 A2 C1 C2 => atRingEdge h5 h0 h1 hΔ a0 m0 J0 k0 i0 i1 d0 fd A1 A2 C1 C2

theorem _root_.MinimalityExtra.bipyramidWithTheRingAndAQuadrilateralIsLocallyRupert : BipyramidWithTheRingAndAQuadrilateralIsLocallyRupert :=
  fun _ _ _ _ _ _ _ _ _ _ _ h5 h0 h1 hΔ F a0 b0 i0 d0 f0 J0 c0 k0 i1 J1 S1 S01 Kn Y0 E t V =>
    ringAndQuad h5 h0 h1 hΔ F a0 b0 i0 d0 f0 J0 c0 k0 i1 J1 S1 S01 Kn Y0 E t V

theorem _root_.MinimalityExtra.bipyramidWithTheRingAndAnOutlineAtTwoApexesIsLocallyRupert : BipyramidWithTheRingAndAnOutlineAtTwoApexesIsLocallyRupert :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ h5 h0 h1 hΔ F O a0 b0 m0 i0 d0 f0 J0 c0 k0 iJ J1 S1 S01 N0 T0 B1 B2 B3 Kn Jm E =>
    ringAndApexes h5 h0 h1 hΔ F O a0 b0 m0 i0 d0 f0 J0 c0 k0 iJ J1 S1 S01 N0 T0 B1 B2 B3 Kn Jm E

theorem _root_.MinimalityExtra.bipyramidWithAShortFourthCoordinateIsLocallyRupert : BipyramidWithAShortFourthCoordinateIsLocallyRupert :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ h5 h0 h1 hΔ F O a0 b0 m0 i0 d0 f0 J0 c0 k0 iJ J1 S1 S01 N0 T0 B1 B2 B3 Kn Jm =>
    tree h5 h0 h1 hΔ F O a0 b0 m0 i0 d0 f0 J0 c0 k0 iJ J1 S1 S01 N0 T0 B1 B2 B3 Kn Jm

/-! ### Three solids -/

/-- A solid for the edge `34`. -/
theorem exampleAtRingEdge : ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => A (pts (3)⁻¹ 1 1 (1 / 2) (1 / 2) 1 (1 / 2) 1 (1 / 2) i)) := by
  obtain ⟨h5, h0, h1, hΔ⟩ := pts_coords (a := 3) (b := 1) (m := 1) (i := 1 / 2) (d := 1 / 2) (f := 1) (J := 1 / 2) (c := 1) (k := 1 / 2) (by norm_num)
  exact atRingEdge h5 h0 h1 hΔ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem bipyramidFaces {x : Fin 7 → ℝ³} (F : FaceSigns x) : HasBipyramidFaces x (-1) := by
  intro q j h1 h2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := F.P q j h1 h2 h
    simp only [neg_one_mul, neg_pos]; exact this
  · have := F.Q q j h1 h2 h
    simp only [neg_one_mul, neg_neg_iff_pos]; exact this

/-- A solid for the ring and the quadrilateral `4 5 1 6`. -/
theorem exampleRingAndQuad :
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => A (pts (27 / 4)⁻¹ (131 / 20) (9 / 20) (7 / 20) (3 / 2) (3 / 2) (2 / 5) (1 / 2) (9 / 10) i)) := by
  obtain ⟨h5, h0, h1, hΔ⟩ := pts_coords (a := 27 / 4) (b := 131 / 20) (m := 9 / 20) (i := 7 / 20) (d := 3 / 2) (f := 3 / 2) (J := 2 / 5) (c := 1 / 2)
    (k := 9 / 10) (by norm_num)
  have F : FaceSigns (pts (27 / 4)⁻¹ (131 / 20) (9 / 20) (7 / 20) (3 / 2) (3 / 2) (2 / 5) (1 / 2) (9 / 10)) := by
    constructor <;> intro q j <;> fin_cases q <;> fin_cases j <;> intro h1 h2 h3 <;> first
      | exact (h1 rfl).elim
      | exact (h2 rfl).elim
      | exact (h3 rfl).elim
      | (simp [face, R, pts, det3] <;> norm_num)
  exact ringAndQuad h5 h0 h1 hΔ (bipyramidFaces F) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- A solid for the tree (and for the ring and the quadrilateral `0 5 3 6`). -/
theorem exampleTree :
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => A (pts (43 / 8)⁻¹ (71 / 40) (17 / 40) (33 / 40) (3 / 4) (3 / 4) (7 / 8) (7 / 20) (3 / 8) i)) := by
  obtain ⟨h5, h0, h1, hΔ⟩ := pts_coords (a := 43 / 8) (b := 71 / 40) (m := 17 / 40) (i := 33 / 40) (d := 3 / 4) (f := 3 / 4) (J := 7 / 8) (c := 7 / 20)
    (k := 3 / 8) (by norm_num)
  have F : FaceSigns (pts (43 / 8)⁻¹ (71 / 40) (17 / 40) (33 / 40) (3 / 4) (3 / 4) (7 / 8) (7 / 20) (3 / 8)) := by
    constructor <;> intro q j <;> fin_cases q <;> fin_cases j <;> intro h1 h2 h3 <;> first
      | exact (h1 rfl).elim
      | exact (h2 rfl).elim
      | exact (h3 rfl).elim
      | (simp [face, R, pts, det3] <;> norm_num)
  have O : HasOutline (pts (43 / 8)⁻¹ (71 / 40) (17 / 40) (33 / 40) (3 / 4) (3 / 4) (7 / 8) (7 / 20) (3 / 8)) !₂[-16, 29, -4] ![0, 5, 3, 6] := by
    refine EdgeRow.outline_of_sign (σ := 1) (fun h => ?_) fun q j => ?_
    · have := congrArg (fun u : ℝ³ => u 0) h
      norm_num at this
    · fin_cases q <;> fin_cases j <;> intro h1 h2 <;> first
        | exact (h1 rfl).elim
        | exact (h2 rfl).elim
        | (simp [LeverPentagon.S, pts, det3] <;> norm_num)
  exact tree h5 h0 h1 hΔ (bipyramidFaces F) O (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end MinimalityExtra.TreeAtAnApexEdge
