module

public import MinimalityExtra
public import MinimalityExtra.LeverInAnyDirection

/-!
# Along an edge from a neighbor of the tip to the cap

Proof of `EdgeToTheCapIsLocallyRupert`.

- `Face`, `edge`: A side of an outline is the common edge of a visible and a hidden face.
- `quadrilateral`, `pentagon`: The outlines `e 0, q 2, q 0, q 1` and `0, e 1, q 2, q 1, e 2`.
- `rises`: Next to the view `q 2 - e 1`, the pair `0` is in front of `q 1`, or behind it.
- `edgeToTheCap_isLocallyRupert`: An example.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace EdgeToTheCap

open ReciprocalViews (solid E Q equator diagonals side)
open LeverInAnyDirection (exists_cross)

/-! ### Outlines from faces -/

/-- The points of `x` with the numbers in `s` are on the plane `⟪F, ·⟫ = c`, and the others are below. -/
def Face {n : ℕ} (x : Fin n → ℝ³) (F : ℝ³) (c : ℝ) (s : Finset (Fin n)) : Prop :=
  ∀ l, l ∈ s ∧ ⟪F, x l⟫ = c ∨ l ∉ s ∧ ⟪F, x l⟫ < c

/-- The common edge of a visible and a hidden face is a side of the outline. -/
theorem edge {n : ℕ} {x : Fin n → ℝ³} {F G w : ℝ³} {c d : ℝ} {s t : Finset (Fin n)} (hF : Face x F c s) (hG : Face x G d t) (a b : Fin n) (hst : s ∩ t = {a, b})
    (Fw : 0 < ⟪F, w⟫) (Gw : ⟪G, w⟫ < 0) : ∃ m : ℝ³, ⟪m, w⟫ = 0 ∧ ⟪m, x b - x a⟫ = 0 ∧ ∀ j, j ≠ a → j ≠ b → ⟪m, x j - x a⟫ < 0 := by
  have on : ∀ {H k r l}, Face x H k r → l ∈ r → ⟪H, x l⟫ = k := fun h hl => (h _).elim And.right fun h => absurd hl h.1
  have le : ∀ {H k r}, Face x H k r → ∀ l, ⟪H, x l⟫ ≤ k := fun h l => (h l).elim (fun h => h.2.le) fun h => h.2.le
  have ha : a ∈ s ∩ t := by rw [hst]; simp
  have hb : b ∈ s ∩ t := by rw [hst]; simp
  rw [mem_inter] at ha hb
  obtain ⟨m, m1, m2, m3⟩ := side Fw Gw (on hF ha.1) (on hF hb.1) (on hG ha.2) (on hG hb.2)
  refine ⟨m, m1, m2, fun j j1 j2 => m3 _ (le hF j) (le hG j) ?_⟩
  rcases hF j with h | h
  · rcases hG j with h' | h'
    · have : j ∈ s ∩ t := mem_inter.2 ⟨h.1, h'.1⟩
      rw [hst] at this
      simp [j1, j2] at this
    · exact .inr h'.2
  · exact .inl h.2

variable {e q f g : Fin 3 → ℝ³} {h : ℝ³}

/-- The faces `f 1`, `f 2`, `g 0`, `g 1`, `g 2` and `h`. -/
theorem faces (hf : ∀ i, ⟪f i, q i⟫ = 1 ∧ ⟪f i, e i⟫ < 1 ∧ ∀ j ≠ i, ⟪f i, e j⟫ = 1 ∧ ⟪f i, q j⟫ < 1)
    (hg : ∀ i, ⟪g i, e i⟫ = 1 ∧ ⟪g i, q i⟫ < 1 ∧ ∀ j ≠ i, ⟪g i, q j⟫ = 1 ∧ ⟪g i, e j⟫ < 1) (hh : ∀ i, ⟪h, q i⟫ = 1 ∧ ⟪h, e i⟫ < 1) :
    Face (solid e q) (f 1) 1 {0, 2, 4} ∧ Face (solid e q) (f 2) 1 {0, 1, 5} ∧ Face (solid e q) (g 0) 1 {0, 4, 5} ∧ Face (solid e q) (g 1) 1 {1, 3, 5} ∧
      Face (solid e q) (g 2) 1 {2, 3, 4} ∧ Face (solid e q) h 1 {3, 4, 5} := by
  have z : ∀ m : ℝ³, ⟪m, (0 : ℝ³)⟫ < 1 := fun m => by simp
  have F1 := (hf 1).2.2
  have F2 := (hf 2).2.2
  have G0 := (hg 0).2.2
  have G1 := (hg 1).2.2
  have G2 := (hg 2).2.2
  refine ⟨fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_⟩
  · fin_cases l
    exacts [.inl ⟨by decide, (F1 0 (by decide)).1⟩, .inr ⟨by decide, (hf 1).2.1⟩, .inl ⟨by decide, (F1 2 (by decide)).1⟩, .inr ⟨by decide, (F1 0 (by decide)).2⟩,
      .inl ⟨by decide, (hf 1).1⟩, .inr ⟨by decide, (F1 2 (by decide)).2⟩, .inr ⟨by decide, z _⟩]
  · fin_cases l
    exacts [.inl ⟨by decide, (F2 0 (by decide)).1⟩, .inl ⟨by decide, (F2 1 (by decide)).1⟩, .inr ⟨by decide, (hf 2).2.1⟩, .inr ⟨by decide, (F2 0 (by decide)).2⟩,
      .inr ⟨by decide, (F2 1 (by decide)).2⟩, .inl ⟨by decide, (hf 2).1⟩, .inr ⟨by decide, z _⟩]
  · fin_cases l
    exacts [.inl ⟨by decide, (hg 0).1⟩, .inr ⟨by decide, (G0 1 (by decide)).2⟩, .inr ⟨by decide, (G0 2 (by decide)).2⟩, .inr ⟨by decide, (hg 0).2.1⟩,
      .inl ⟨by decide, (G0 1 (by decide)).1⟩, .inl ⟨by decide, (G0 2 (by decide)).1⟩, .inr ⟨by decide, z _⟩]
  · fin_cases l
    exacts [.inr ⟨by decide, (G1 0 (by decide)).2⟩, .inl ⟨by decide, (hg 1).1⟩, .inr ⟨by decide, (G1 2 (by decide)).2⟩, .inl ⟨by decide, (G1 0 (by decide)).1⟩,
      .inr ⟨by decide, (hg 1).2.1⟩, .inl ⟨by decide, (G1 2 (by decide)).1⟩, .inr ⟨by decide, z _⟩]
  · fin_cases l
    exacts [.inr ⟨by decide, (G2 0 (by decide)).2⟩, .inr ⟨by decide, (G2 1 (by decide)).2⟩, .inl ⟨by decide, (hg 2).1⟩, .inl ⟨by decide, (G2 0 (by decide)).1⟩,
      .inl ⟨by decide, (G2 1 (by decide)).1⟩, .inr ⟨by decide, (hg 2).2.1⟩, .inr ⟨by decide, z _⟩]
  · fin_cases l
    exacts [.inr ⟨by decide, (hh 0).2⟩, .inr ⟨by decide, (hh 1).2⟩, .inr ⟨by decide, (hh 2).2⟩, .inl ⟨by decide, (hh 0).1⟩, .inl ⟨by decide, (hh 1).1⟩,
      .inl ⟨by decide, (hh 2).1⟩, .inr ⟨by decide, z _⟩]

/-- The three faces at the tip, with the normals `-c i`, where the `c i` are the coordinates. -/
theorem tip_faces {c0 c1 c2 : ℝ³} (h0 : ⟪c0, e 0⟫ = 1 ∧ ⟪c0, e 1⟫ = 0 ∧ ⟪c0, e 2⟫ = 0) (h1 : ⟪c1, e 0⟫ = 0 ∧ ⟪c1, e 1⟫ = 1 ∧ ⟪c1, e 2⟫ = 0)
    (h2 : ⟪c2, e 0⟫ = 0 ∧ ⟪c2, e 1⟫ = 0 ∧ ⟪c2, e 2⟫ = 1) (q0 : ∀ i, 0 < ⟪c0, q i⟫) (q1 : ∀ i, 0 < ⟪c1, q i⟫) (q2 : ∀ i, 0 < ⟪c2, q i⟫) :
    Face (solid e q) (-c0) 0 {1, 2, 6} ∧ Face (solid e q) (-c1) 0 {0, 2, 6} ∧ Face (solid e q) (-c2) 0 {0, 1, 6} := by
  have on : ∀ {c y : ℝ³}, ⟪c, y⟫ = 0 → ⟪-c, y⟫ = 0 := fun h => by rw [inner_neg_left, h, neg_zero]
  have lt : ∀ {c y : ℝ³}, 0 < ⟪c, y⟫ → ⟪-c, y⟫ < 0 := fun h => by rw [inner_neg_left]; exact neg_neg_of_pos h
  have one : ∀ {c y : ℝ³}, ⟪c, y⟫ = 1 → ⟪-c, y⟫ < 0 := fun h => lt (by rw [h]; exact one_pos)
  have z : ∀ m : ℝ³, ⟪m, (0 : ℝ³)⟫ = 0 := fun m => inner_zero_right m
  refine ⟨fun l => ?_, fun l => ?_, fun l => ?_⟩ <;> fin_cases l
  exacts [.inr ⟨by decide, one h0.1⟩, .inl ⟨by decide, on h0.2.1⟩, .inl ⟨by decide, on h0.2.2⟩, .inr ⟨by decide, lt (q0 0)⟩, .inr ⟨by decide, lt (q0 1)⟩,
    .inr ⟨by decide, lt (q0 2)⟩, .inl ⟨by decide, z _⟩,
    .inl ⟨by decide, on h1.1⟩, .inr ⟨by decide, one h1.2.1⟩, .inl ⟨by decide, on h1.2.2⟩, .inr ⟨by decide, lt (q1 0)⟩, .inr ⟨by decide, lt (q1 1)⟩,
    .inr ⟨by decide, lt (q1 2)⟩, .inl ⟨by decide, z _⟩,
    .inl ⟨by decide, on h2.1⟩, .inl ⟨by decide, on h2.2.1⟩, .inr ⟨by decide, one h2.2.2⟩, .inr ⟨by decide, lt (q2 0)⟩, .inr ⟨by decide, lt (q2 1)⟩,
    .inr ⟨by decide, lt (q2 2)⟩, .inl ⟨by decide, z _⟩]

/-! ### Small steps -/

/-- A sign is still right after a small step in the direction `Z`. If the value is zero, then the step must have the right sign. -/
theorem pos_near {N W Z : ℝ³} (h0 : 0 ≤ ⟪N, W⟫) (h1 : 0 < ⟪N, W⟫ ∨ 0 < ⟪N, Z⟫) : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪N, W + ε • Z⟫ := by
  rcases h1 with h1 | h1
  · have c : Continuous fun ε : ℝ => ⟪N, W + ε • Z⟫ := by fun_prop
    exact nhdsWithin_le_nhds (c.continuousAt.eventually_const_lt (by simpa using h1))
  · refine eventually_mem_nhdsWithin.mono fun ε hε => ?_
    rw [inner_add_right, real_inner_smul_right]
    exact add_pos_of_nonneg_of_pos h0 (mul_pos hε h1)

theorem neg_near {N W Z : ℝ³} (h0 : ⟪N, W⟫ ≤ 0) (h1 : ⟪N, W⟫ < 0 ∨ ⟪N, Z⟫ < 0) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ⟪N, W + ε • Z⟫ < 0 := by
  refine (pos_near (N := -N) (W := W) (Z := Z)
    (by rw [inner_neg_left]; linarith only [h0]) ?_).mono fun ε h => by rw [inner_neg_left] at h; linarith
  rw [inner_neg_left, inner_neg_left, neg_pos, neg_pos]; exact h1

theorem mem_closure_of_near {W Z : ℝ³} {s : Set ℝ³} (h : ∀ᶠ ε : ℝ in 𝓝[>] 0, W + ε • Z ∈ s) : W ∈ closure s := by
  refine mem_closure_of_tendsto (f := fun ε : ℝ => W + ε • Z) ?_ h
  have : Continuous fun ε : ℝ => W + ε • Z := by fun_prop
  simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds

end EdgeToTheCap

open EdgeToTheCap ReciprocalViews LeverInAnyDirection in
theorem edgeToTheCapIsLocallyRupert : EdgeToTheCapIsLocallyRupert := by
  intro e q f g h a he hq ha hf hg hh u g12 f1u g2u o HV
  show IsLocallyRupert (univ.image (solid e q))
  have he' : LinearIndependent ℝ ![e 0, e 1, e 2] := by convert he using 1; ext i; fin_cases i <;> rfl
  obtain ⟨c0, c1, c2, hc0, hc1, hc2, span⟩ := CoveringPair.exists_dual (ContactMirror.det3_ne_zero he')
  have q' : ∀ i, q i = a i 0 • e 0 + a i 1 • e 1 + a i 2 • e 2 := fun i => by rw [hq, Fin.sum_univ_three]
  have cq : (∀ i, ⟪c0, q i⟫ = a i 0) ∧ (∀ i, ⟪c1, q i⟫ = a i 1) ∧ ∀ i, ⟪c2, q i⟫ = a i 2 := by
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
      rw [q', inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    · rw [hc0.1, hc0.2.1, hc0.2.2]; ring
    · rw [hc1.1, hc1.2.1, hc1.2.2]; ring
    · rw [hc2.1, hc2.2.1, hc2.2.2]; ring
  obtain ⟨c0q, c1q, c2q⟩ := cq
  obtain ⟨Ff1, Ff2, Fg0, Fg1, Fg2, Fh⟩ := faces hf hg hh
  obtain ⟨T0, T1, T2⟩ := tip_faces (q := q) hc0 hc1 hc2 (fun i => by rw [c0q]; exact ha _ _) (fun i => by rw [c1q]; exact ha _ _) (fun i => by rw [c2q]; exact ha _ _)
  -- the values at the vertices
  have f01 := (hf 0).2.2 1 (by decide)
  have f02 := (hf 0).2.2 2 (by decide)
  have f10 := (hf 1).2.2 0 (by decide)
  have f20 := (hf 2).2.2 0 (by decide)
  have f21 := (hf 2).2.2 1 (by decide)
  have g01 := (hg 0).2.2 1 (by decide)
  have g02 := (hg 0).2.2 2 (by decide)
  have g10 := (hg 1).2.2 0 (by decide)
  have g12' := (hg 1).2.2 2 (by decide)
  have g20 := (hg 2).2.2 0 (by decide)
  have g21 := (hg 2).2.2 1 (by decide)
  have f1q := (hf 1).1
  have f2q := (hf 2).1
  have g0e := (hg 0).1
  have g1e := (hg 1).1
  have g0q := (hg 0).2.1
  have g1q := (hg 1).2.1
  have h0 := hh 0
  have h1 := hh 1
  have h2 := hh 2
  -- the face `f 2` is negative at `e 2`, since `f 1` is hidden
  have uq : ∀ m, ⟪m, u⟫ = a 2 0 * ⟪m, e 0⟫ + a 2 1 * ⟪m, e 1⟫ + a 2 2 * ⟪m, e 2⟫ - ⟪m, e 1⟫ := fun m => by
    simp only [u, inner_sub_right, q', inner_add_right, real_inner_smul_right]
  have f22 : ⟪f 2, e 2⟫ < 0 := by
    by_contra k
    have c1 := (hf 2).2.1
    have p1 := (hf 1).2.1
    have k1 := uq (f 1)
    have k2 := uq (f 2)
    have k3 : ⟪f 2, u⟫ = 0 := by simp only [u, inner_sub_right]; linarith only [f21, f2q]
    rw [f10.1, ((hf 1).2.2 2 (by decide)).1] at k1
    rw [f20.1, f21.1, k3] at k2
    generalize ⟪f 2, e 2⟫ = c at *
    generalize ⟪f 1, e 1⟫ = p at *
    have w1 : a 2 1 = 1 - a 2 0 - c * a 2 2 := by linarith only [k2]
    rw [w1] at k1
    linarith only [f1u, k1, mul_nonneg (sub_nonneg.2 p1.le) (add_nonneg (ha 2 0).le (mul_nonneg (not_lt.1 k) (ha 2 2).le)),
      mul_pos (ha 2 2) (sub_pos.2 c1)]
  -- the view along the edge
  have f0u : ⟪f 0, u⟫ < 0 := by simp only [u, inner_sub_right]; linarith only [f01, f02]
  have f2u : ⟪f 2, u⟫ = 0 := by simp only [u, inner_sub_right]; linarith only [f21, f2q]
  have g0u : 0 < ⟪g 0, u⟫ := by simp only [u, inner_sub_right]; linarith only [g01, g02]
  have g1u : ⟪g 1, u⟫ = 0 := by simp only [u, inner_sub_right]; linarith only [g12', g1e]
  have hu : 0 < ⟪h, u⟫ := by simp only [u, inner_sub_right]; linarith
  have c2u : 0 < ⟪c2, u⟫ := by simp only [u, inner_sub_right]; rw [c2q, hc2.2.1]; linarith [ha 2 2]
  -- the first kind of views: the pair `0` is in front of the pair `1`
  have A : ∀ F ∈ segment ℝ (e 0) (q 0), ∀ w, ⟪f 0, w⟫ < 0 → ⟪f 1, w⟫ < 0 → 0 < ⟪f 2, w⟫ → 0 < ⟪g 0, w⟫ → 0 < ⟪g 1, w⟫ → ⟪g 2, w⟫ < 0 → 0 < ⟪h, w⟫ → 0 < ⟪c2, w⟫ →
      RisesInView (solid e q) w (F - q 1) := by
    intro F hF w a1 a2 a3 a4 a5 a6 a7 a8
    have O := equator (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) hf hg hh hc2.1 hc2.2.1 (by rw [hc2.2.2]; exact one_pos)
      (fun l => by rw [c2q]; exact ha _ _) a1 a2 a3 a4 a5 a6 a7 a8
    obtain ⟨y, hy, z, hz, t, k, κ, κ0, tκ⟩ := diagonals (by decide) O
    have D : det3 (e 0) (e 1) w = ⟪c2, w⟫ * det3 (e 0) (e 1) (e 2) := by
      conv_lhs => rw [span w]
      simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    refine ⟨_, by decide, O, ⟨y, hy, z, hz, t, nonneg_of_mul_nonneg_left (b := κ) ?_ κ0, k⟩, F, hF, q 1, left_mem_segment _ _ _, 1, one_pos, (one_smul _ _).symm⟩
    rw [tκ, D]
    linarith only [mul_nonneg a8.le o]
  -- the second kind of views: the pair `0` is behind the diagonal from `q 2` to `q 1`
  have B : ∀ F ∈ segment ℝ (e 0) (q 0), ∀ w, ⟪f 1, w⟫ < 0 → ⟪f 2, w⟫ < 0 → 0 < ⟪g 0, w⟫ → ⟪g 1, w⟫ < 0 → ⟪g 2, w⟫ < 0 → 0 < ⟪h, w⟫ →
      RisesInView (solid e q) (-w) (F - q 1) := by
    intro F hF w a1 a2 a3 a4 a5 a6
    have O : HasOutline (solid e q) w ![5, 3, 4, 0] := by
      refine ⟨by rintro rfl; simp at a6, fin4 ?_ ?_ ?_ ?_⟩
      · exact edge Fh Fg1 5 3 (by decide) a6 a4
      · exact edge Fh Fg2 3 4 (by decide) a6 a5
      · exact edge Fg0 Ff1 4 0 (by decide) a3 a1
      · exact edge Fg0 Ff2 0 5 (by decide) a3 a2
    obtain ⟨⟨y, hy, z, hz, t, k⟩, -⟩ := exists_cross (by decide) O
    have t0 : 0 ≤ t := by
      -- the face `h` contains `q 2` and `q 1`
      have y1 : ⟪h, y⟫ = 1 := by
        obtain ⟨b, b', -, -, b1, rfl⟩ := hy
        change ⟪h, b • q 2 + b' • q 1⟫ = 1
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h2.1, h1.1]; linarith only [b1]
      have z1 : ⟪h, z⟫ ≤ 1 := by
        obtain ⟨b, b', b0, b0', b1, rfl⟩ := hz
        change ⟪h, b • q 0 + b' • e 0⟫ ≤ 1
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h0.1]
        linarith only [b1, mul_le_mul_of_nonneg_left h0.2.le b0'.le]
      refine nonneg_of_mul_nonneg_left (b := ⟪h, w⟫) ?_ a6
      rw [← real_inner_smul_right, ← k, inner_sub_right]; linarith
    have R : RisesInView (solid e q) w (q 1 - F) :=
      ⟨_, by decide, O, ⟨y, hy, z, hz, t, t0, k⟩, q 1, right_mem_segment _ _ _, F, segment_symm ℝ (e 0) (q 0) ▸ hF, 1, one_pos, (one_smul _ _).symm⟩
    simpa using R.neg
  -- from the second kind to the first kind
  have key : ∀ F ∈ segment ℝ (e 0) (q 0), ∀ m : ℝ³, (∀ w, RisesInView (solid e q) w (F - q 1) → 0 < ⟪m, w⟫) → ∀ X, 0 < ⟪g 1, X⟫ → 0 < ⟪f 2, X⟫ → 0 < ⟪m, X⟫ := by
    intro F hF m hm X gX fX
    have N : ∀ v : ℝ³, ⟪v, -X⟫ = -⟪v, X⟫ := fun v => inner_neg_right v X
    have a1 := neg_near (Z := X) f0u.le (.inl f0u)
    have a2 := neg_near (Z := X) f1u.le (.inl f1u)
    have a3 := pos_near (Z := X) f2u.ge (.inr fX)
    have a4 := pos_near (Z := X) g0u.le (.inl g0u)
    have a5 := pos_near (Z := X) g1u.ge (.inr gX)
    have a6 := neg_near (Z := X) g2u.le (.inl g2u)
    have a7 := pos_near (Z := X) hu.le (.inl hu)
    have a8 := pos_near (Z := X) c2u.le (.inl c2u)
    have b1 := neg_near (Z := -X) f1u.le (.inl f1u)
    have b2 := neg_near (Z := -X) f2u.le (.inr (by rw [N]; linarith))
    have b3 := pos_near (Z := -X) g0u.le (.inl g0u)
    have b4 := neg_near (Z := -X) g1u.le (.inr (by rw [N]; linarith))
    have b5 := neg_near (Z := -X) g2u.le (.inl g2u)
    have b6 := pos_near (Z := -X) hu.le (.inl hu)
    have a := a1.and (a2.and (a3.and (a4.and (a5.and (a6.and (a7.and a8))))))
    have b := b1.and (b2.and (b3.and (b4.and (b5.and b6))))
    obtain ⟨ε, ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, b1, b2, b3, b4, b5, b6⟩, ε0⟩ := ((a.and b).and self_mem_nhdsWithin).exists
    have p1 := hm _ (A F hF _ a1 a2 a3 a4 a5 a6 a7 a8)
    have p2 := hm _ (B F hF _ b1 b2 b3 b4 b5 b6)
    rw [inner_add_right, real_inner_smul_right] at p1
    rw [inner_neg_right, inner_add_right, real_inner_smul_right, inner_neg_right] at p2
    exact pos_of_mul_pos_right (a := ε) (by linarith only [p1, p2]) (le_of_lt ε0)
  -- three comparisons
  have three : ∀ F ∈ segment ℝ (e 0) (q 0), ∀ m : ℝ³, (∀ w, RisesInView (solid e q) w (F - q 1) → 0 < ⟪m, w⟫) → 0 < ⟪m, e 1⟫ ∧ ⟪m, e 2⟫ < 0 ∧ ⟪m, q 1⟫ < ⟪m, q 2⟫ := by
    intro F hF m hm
    have k := key F hF m hm
    refine ⟨k _ (by linarith) (by linarith), ?_, ?_⟩
    · have := k (-e 2) (by rw [inner_neg_right]; linarith) (by rw [inner_neg_right]; linarith)
      rw [inner_neg_right] at this; linarith only [this]
    · have := k (q 2 - q 1) (by rw [inner_sub_right]; linarith only [g12', g1q]) (by rw [inner_sub_right]; linarith only [f21, f2q])
      rw [inner_sub_right] at this; linarith only [this]
  -- the pentagon
  have P : ∀ w, ⟪c0, w⟫ < 0 → 0 < ⟪c1, w⟫ → 0 < ⟪c2, w⟫ → ⟪f 1, w⟫ < 0 → ⟪f 2, w⟫ < 0 → ⟪g 0, w⟫ < 0 → 0 < ⟪g 1, w⟫ → 0 < ⟪g 2, w⟫ → 0 < ⟪h, w⟫ →
      HasOutline (solid e q) w ![6, 1, 5, 4, 2] := by
    intro w a1 a2 a3 a4 a5 a6 a7 a8 a9
    have v0 : 0 < ⟪-c0, w⟫ := by rw [inner_neg_left]; linarith only [a1]
    have v1 : ⟪-c1, w⟫ < 0 := by rw [inner_neg_left]; linarith only [a2]
    have v2 : ⟪-c2, w⟫ < 0 := by rw [inner_neg_left]; linarith only [a3]
    refine ⟨by rintro rfl; simp at a9, fun i => ?_⟩
    fin_cases i
    · exact edge T0 T2 6 1 (by decide) v0 v2
    · exact edge Fg1 Ff2 1 5 (by decide) a7 a5
    · exact edge Fh Fg0 5 4 (by decide) a9 a6
    · exact edge Fg2 Ff1 4 2 (by decide) a8 a4
    · exact edge T0 T1 2 6 (by decide) v0 v1
  have near : ∀ W Z : ℝ³, (⟪c0, W⟫ ≤ 0 ∧ (⟪c0, W⟫ < 0 ∨ ⟪c0, Z⟫ < 0)) → (0 ≤ ⟪c1, W⟫ ∧ (0 < ⟪c1, W⟫ ∨ 0 < ⟪c1, Z⟫)) → (0 ≤ ⟪c2, W⟫ ∧ (0 < ⟪c2, W⟫ ∨ 0 < ⟪c2, Z⟫)) →
      (⟪f 1, W⟫ ≤ 0 ∧ (⟪f 1, W⟫ < 0 ∨ ⟪f 1, Z⟫ < 0)) → (⟪f 2, W⟫ ≤ 0 ∧ (⟪f 2, W⟫ < 0 ∨ ⟪f 2, Z⟫ < 0)) → (⟪g 0, W⟫ ≤ 0 ∧ (⟪g 0, W⟫ < 0 ∨ ⟪g 0, Z⟫ < 0)) →
      (0 ≤ ⟪g 1, W⟫ ∧ (0 < ⟪g 1, W⟫ ∨ 0 < ⟪g 1, Z⟫)) → (0 ≤ ⟪g 2, W⟫ ∧ (0 < ⟪g 2, W⟫ ∨ 0 < ⟪g 2, Z⟫)) → (0 ≤ ⟪h, W⟫ ∧ (0 < ⟪h, W⟫ ∨ 0 < ⟪h, Z⟫)) →
      W ∈ closure {w | HasOutline (solid e q) w ![6, 1, 5, 4, 2]} := by
    intro W Z a1 a2 a3 a4 a5 a6 a7 a8 a9
    refine mem_closure_of_near (Z := Z) ?_
    filter_upwards [neg_near a1.1 a1.2, pos_near a2.1 a2.2, pos_near a3.1 a3.2, neg_near a4.1 a4.2, neg_near a5.1 a5.2, neg_near a6.1 a6.2, pos_near a7.1 a7.2,
      pos_near a8.1 a8.2, pos_near a9.1 a9.2] with ε b1 b2 b3 b4 b5 b6 b7 b8 b9
    exact P _ b1 b2 b3 b4 b5 b6 b7 b8 b9
  have a11 := ha 1 1
  have a12 := ha 1 2
  rcases HV with ⟨v0, v1, v2, v3⟩ | ⟨v0, v1⟩
  · -- along the edge from `q 1` to `q 0`
    have d0 : q 0 - q 1 ≠ 0 := fun k => by
      have := congrArg (fun y => ⟪c0, y⟫) k
      simp only [inner_sub_right, c0q, inner_zero_right] at this
      linarith only [v0, this]
    refine leverInAnyDirectionIsLocallyRupert 7 _ _ d0 fun m _ hm => ?_
    obtain ⟨m1, m2, m3⟩ := three (q 0) (right_mem_segment _ _ _) m hm
    refine ⟨2, ![6, 1, 5, 4, 2], by decide, near _ (q 1 - e 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, 1, fun i i1 i2 => ?_⟩
    any_goals simp only [inner_sub_right, c0q, c1q, c2q, hc0.1, hc1.1, hc2.1]
    · exact ⟨by linarith only [v0], .inl (by linarith only [v0])⟩
    · exact ⟨by linarith only [v1], .inr (by linarith only [a11])⟩
    · exact ⟨by linarith only [v2], .inr (by linarith only [a12])⟩
    · exact ⟨by linarith only [f10, f1q], .inl (by linarith only [f10, f1q])⟩
    · exact ⟨by linarith only [v3], .inr (by linarith only [f20, f21])⟩
    · exact ⟨by linarith only [g01, g0q], .inl (by linarith only [g01, g0q])⟩
    · exact ⟨by linarith only [g10, g1q], .inl (by linarith only [g10, g1q])⟩
    · exact ⟨by linarith only [g20, g21], .inr (by linarith only [g20, g21])⟩
    · exact ⟨by linarith only [h0, h1], .inr (by linarith only [h0, h1])⟩
    · have m0 : ⟪m, solid e q 6⟫ = 0 := inner_zero_right m
      fin_cases i
      · exact .inr (m0.trans_lt m1)
      · exact absurd rfl i1
      · exact absurd rfl i2
      · exact .inl m3
      · exact .inr (m2.trans_eq m0.symm)
  · -- along the edge from `e 0` to `q 1`
    have d0 : q 1 - e 0 ≠ 0 := fun k => by
      have := congrArg (fun y => ⟪c1, y⟫) k
      simp only [inner_sub_right, c1q, hc1.1, inner_zero_right] at this
      linarith
    refine leverInAnyDirectionIsLocallyRupert 7 _ _ d0 fun m _ hm => ?_
    obtain ⟨m1, m2, m3⟩ := three (e 0) (left_mem_segment _ _ _) (-m) fun w hw => by
      have := hm (-w) (by simpa using hw.neg)
      rwa [inner_neg_left, ← inner_neg_right]
    simp only [inner_neg_left] at m1 m2 m3
    refine ⟨2, ![6, 1, 5, 4, 2], by decide, near _ (q 0 - e 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, 3, fun i i1 i2 => ?_⟩
    any_goals simp only [inner_sub_right, c0q, c1q, c2q, hc0.1, hc1.1, hc2.1]
    · exact ⟨by linarith, .inl (by linarith only [v0])⟩
    · exact ⟨by linarith only [a11], .inl (by linarith only [a11])⟩
    · exact ⟨by linarith only [a12], .inl (by linarith only [a12])⟩
    · exact ⟨by linarith, .inr (by linarith only [f10])⟩
    · exact ⟨by linarith, .inl (by linarith only [f20, f21])⟩
    · exact ⟨by linarith only [g01, g0e], .inr (by linarith only [g0e, g0q])⟩
    · exact ⟨by linarith only [v1], .inr (by linarith only [g10])⟩
    · exact ⟨by linarith, .inl (by linarith)⟩
    · exact ⟨by linarith only [h0, h1], .inl (by linarith only [h0, h1])⟩
    · have m0 : ⟪m, solid e q 6⟫ = 0 := inner_zero_right m
      fin_cases i
      · exact .inl (m0.trans_lt (by linarith only [m2] : 0 < ⟪m, e 2⟫))
      · exact .inl ((by linarith only [m1] : ⟪m, e 1⟫ < 0).trans_eq m0.symm)
      · exact .inr (by linarith only [m3] : ⟪m, q 2⟫ < ⟪m, q 1⟫)
      · exact absurd rfl i1
      · exact absurd rfl i2

/-! ### An example -/

open ReciprocalViews in
/-- **An example.** The three vertices far from the tip have the coordinates `(1, 7, 8)`, `(4, 1, 7)` and `(4, 9, 1)`, divided by `5`, for a basis `e` with any lengths and angles. This solid is locally
Rupert. The edge from `e 1` to `q 2` has the direction `(4, 4, 1)`. -/
theorem edgeToTheCap_isLocallyRupert (e : Fin 3 → ℝ³) (he : LinearIndependent ℝ e) :
    IsLocallyRupert (univ.image ![e 0, e 1, e 2, (1 / 5 : ℝ) • e 0 + (7 / 5 : ℝ) • e 1 + (8 / 5 : ℝ) • e 2, (4 / 5 : ℝ) • e 0 + (1 / 5 : ℝ) • e 1 + (7 / 5 : ℝ) • e 2,
      (4 / 5 : ℝ) • e 0 + (9 / 5 : ℝ) • e 1 + (1 / 5 : ℝ) • e 2, 0]) := by
  have he' : LinearIndependent ℝ ![e 0, e 1, e 2] := by convert he using 1; ext i; fin_cases i <;> rfl
  obtain ⟨a, b, c, ⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, ⟨c0, c1, c2⟩, -⟩ := CoveringPair.exists_dual (ContactMirror.det3_ne_zero he')
  have three : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i, P i := fun h0 h1 h2 i => by fin_cases i; exacts [h0, h1, h2]
  let q : Fin 3 → ℝ³ := ![(1 / 5 : ℝ) • e 0 + (7 / 5 : ℝ) • e 1 + (8 / 5 : ℝ) • e 2, (4 / 5 : ℝ) • e 0 + (1 / 5 : ℝ) • e 1 + (7 / 5 : ℝ) • e 2,
    (4 / 5 : ℝ) • e 0 + (9 / 5 : ℝ) • e 1 + (1 / 5 : ℝ) • e 2]
  let N : ℝ → ℝ → ℝ → ℝ³ := fun x y z => x • a + y • b + z • c
  have Ne : ∀ x y z, ⟪N x y z, e 0⟫ = x ∧ ⟪N x y z, e 1⟫ = y ∧ ⟪N x y z, e 2⟫ = z := fun x y z => by
    simp only [N, inner_add_left, real_inner_smul_left, a0, a1, a2, b0, b1, b2, c0, c1, c2]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  have N0 := fun x y z => (Ne x y z).1
  have N1 := fun x y z => (Ne x y z).2.1
  have N2 := fun x y z => (Ne x y z).2.2
  have q0 : q 0 = (1 / 5 : ℝ) • e 0 + (7 / 5 : ℝ) • e 1 + (8 / 5 : ℝ) • e 2 := rfl
  have q1 : q 1 = (4 / 5 : ℝ) • e 0 + (1 / 5 : ℝ) • e 1 + (7 / 5 : ℝ) • e 2 := rfl
  have q2 : q 2 = (4 / 5 : ℝ) • e 0 + (9 / 5 : ℝ) • e 1 + (1 / 5 : ℝ) • e 2 := rfl
  refine edgeToTheCapIsLocallyRupert e q ![N (-10) 1 1, N 1 (-6) 1, N 1 1 (-8)] ![N 1 (3 / 31) (4 / 31), N (-30 / 31) 1 (-4 / 31), N (-11 / 27) (-10 / 27) 1]
    (N (110 / 181) (45 / 181) (60 / 181)) ![![1 / 5, 7 / 5, 8 / 5], ![4 / 5, 1 / 5, 7 / 5], ![4 / 5, 9 / 5, 1 / 5]] he ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inr ⟨?_, ?_⟩)
  · refine three ?_ ?_ ?_ <;> rw [Fin.sum_univ_three] <;> rfl
  · refine three (three ?_ ?_ ?_) (three ?_ ?_ ?_) (three ?_ ?_ ?_) <;> simp
  · refine three ⟨?_, ?_, three ?_ ?_ ?_⟩ ⟨?_, ?_, three ?_ ?_ ?_⟩ ⟨?_, ?_, three ?_ ?_ ?_⟩ <;>
      simp [q0, q1, q2, inner_add_right, real_inner_smul_right, N0, N1, N2] <;> norm_num
  · refine three ⟨?_, ?_, three ?_ ?_ ?_⟩ ⟨?_, ?_, three ?_ ?_ ?_⟩ ⟨?_, ?_, three ?_ ?_ ?_⟩ <;>
      simp [q0, q1, q2, inner_add_right, real_inner_smul_right, N0, N1, N2] <;> norm_num
  · refine three ?_ ?_ ?_ <;> simp only [q0, q1, q2, inner_add_right, real_inner_smul_right, N0, N1, N2] <;> norm_num
  · show ⟪N _ _ _, e 2⟫ < 0
    rw [N2]; norm_num
  · show ⟪N _ _ _, q 2 - e 1⟫ < 0
    simp only [q2, inner_sub_right, inner_add_right, real_inner_smul_right, N0, N1, N2]; norm_num
  · show ⟪N _ _ _, q 2 - e 1⟫ < 0
    simp only [q2, inner_sub_right, inner_add_right, real_inner_smul_right, N0, N1, N2]; norm_num
  · have D : det3 (q 0 - e 0) (q 1 - e 1) (e 0 - e 1) = 21 / 25 * det3 (e 0) (e 1) (e 2) := by
      simp only [q0, q1, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [D]
    linarith [mul_self_nonneg (det3 (e 0) (e 1) (e 2))]
  · show (4 / 5 : ℝ) < 1
    norm_num
  · show ⟪N _ _ _, e 0⟫ ≤ ⟪N _ _ _, q 1⟫
    simp only [q1, inner_add_right, real_inner_smul_right, N0, N1, N2]; norm_num

end MinimalityExtra
