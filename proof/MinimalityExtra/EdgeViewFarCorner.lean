module

public import MinimalityExtra.EdgeViewLevelLine

/-!
# A corner that sticks out, next to a view along an edge

Proofs of `EdgeViewWithAFarCornerIsLocallyRupert` and `ParallelTrianglesWithPerpendicularSidesAreLocallyRupert`.

The seven points are the tip `x 6`, the ends `x 0`, `x 1`, `x 2` of the three edges at the tip, perpendicular to each other, and three points with the coordinates `q 0`, `q 1`, `q 2` in this basis. The view is `(e, -(1 + t e), 1)`, with a small `e > 0`.

- `of_rows`: the view is free if a motion moves both ends of each side of the pentagon to the inner side. The speeds are written in coordinates (`row`).
- `Shape`: all conditions, for the order `0`, `1`, `2`. `Shape.exists_view`: the shadow is a pentagon with the corners `0`, `4`, `3`, `2`, `6`.
- `Shape.rows_of_lt`: the motion if the corner `4` sticks out. It has a free number `z`, and `Shape.exists_turn` shows that one inequality (`Shape.key`) is enough. `Shape.rows_of_eq`: the motion if two sides are parallel.
- `of_order`, `shape`: the other orders, and the inequalities that follow from the faces.
- `fam_shape`, `family`: the family of solids with two parallel triangles.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.EdgeViewFarCorner

open ThreefoldEdge ThreefoldFace
open TipPiercing hiding comb
open RightAngledTip (cs ip Perp)
open EdgeViewLevelLine (C0 eventually_pos relabel relabel_injective relabel_faces normal_relabel Faces value lt_of face_value face_sum first_convex)

/-! ## A motion that is tested at the ends of the sides -/

/-- The corners of the shadow. -/
def o : ZMod 5 → Fin 7 := (![0, 4, 3, 2, 6] : Fin 5 → Fin 7)

/-- How fast the point `v` moves to the inner side of the line in the direction `e`, for the view `u`. Everything is in coordinates. The turn has the products `w` with the three edges, and `s` is the shift. -/
def row (W : Fin 3 → ℝ) (u w s e v : Fin 3 → ℝ) : ℝ :=
  dt w u * ip (W 0) (W 1) (W 2) v e - dt w e * ip (W 0) (W 1) (W 2) v u + dd e s u

variable {q : Fin 3 → Fin 3 → ℝ} {W : Fin 3 → ℝ} {x : Fin 7 → ℝ³}

theorem det3_turn (e v w s u : ℝ³) : det3 e (cross w v + s) u = ⟪w, u⟫ * ⟪v, e⟫ - ⟪w, e⟫ * ⟪v, u⟫ + det3 e s u := by
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The view is free if a motion moves both ends of each side of the pentagon to the inner side. -/
theorem of_rows (hq : Coordinates x q) (hp : Perp (fun l => ![x 0, x 1, x 2] l - x 6) (W 0) (W 1) (W 2)) (hW : ∀ l, 0 < W l) (u w s : Fin 3 → ℝ)
    (hs : ∀ m l, l ≠ o m → l ≠ o (m + 1) → 0 < dd (cs q (o (m + 1)) - cs q (o m)) (cs q l - cs q (o m)) u)
    (hr : ∀ m, 0 < row W u w s (cs q (o (m + 1)) - cs q (o m)) (cs q (o m)) ∧ 0 < row W u w s (cs q (o (m + 1)) - cs q (o m)) (cs q (o (m + 1)))) :
    IsLocallyRupert (univ.image x) := by
  have pts := RightAngledTip.points hq
  obtain ⟨p, hpp⟩ : ∃ p : Fin 3 → ℝ³, p = fun l => ![x 0, x 1, x 2] l - x 6 := ⟨_, rfl⟩
  rw [← hpp] at pts hp
  have hD := hp.det_ne (hW 0) (hW 1) (hW 2)
  obtain ⟨σ, hσ, hσ2⟩ : ∃ σ : ℝ, 0 < σ * det3 (p 0) (p 1) (p 2) ∧ σ * σ = 1 := by
    rcases hD.lt_or_gt with k | k
    · exact ⟨-1, by linarith, by norm_num⟩
    · exact ⟨1, by linarith, by norm_num⟩
  obtain ⟨D, hDD⟩ : ∃ D, D = det3 (p 0) (p 1) (p 2) := ⟨_, rfl⟩
  rw [← hDD] at hσ hD
  have sub (i j : Fin 7) : x i - x j = comb p (cs q i - cs q j) := by rw [← comb_sub, ← pts i, ← pts j]; abel
  have side (m : ZMod 5) (l : Fin 7) (h1 : l ≠ o m) (h2 : l ≠ o (m + 1)) : 0 < det3 (x (o (m + 1)) - x (o m)) (x l - x (o m)) (comb p (σ • u)) := by
    have e : det3 (x (o (m + 1)) - x (o m)) (x l - x (o m)) (comb p (σ • u)) = σ * D * dd (cs q (o (m + 1)) - cs q (o m)) (cs q l - cs q (o m)) u := by
      rw [sub, sub, det3_comb, hDD]; simp only [dd, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; exact mul_pos hσ (hs m l h1 h2)
  -- the turn and the shift
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ³, ω = comb p fun l => σ * (w l / W l) := ⟨_, rfl⟩
  have hωc (a : Fin 3 → ℝ) : ⟪ω, comb p a⟫ = σ * dt w a := by
    have h0 := (hW 0).ne'
    have h1 := (hW 1).ne'
    have h2 := (hW 2).ne'
    rw [hω, hp.inner]; simp only [ip, dt]; field_simp
  have speed (e v : Fin 3 → ℝ) : det3 (comb p e) (cross ω (x 6 + comb p v) + (comb p ((σ * D)⁻¹ • s) - cross ω (x 6))) (comb p (σ • u)) = row W u w s e v := by
    have h1 : cross ω (x 6 + comb p v) + (comb p ((σ * D)⁻¹ • s) - cross ω (x 6)) = cross ω (comb p v) + comb p ((σ * D)⁻¹ • s) := by
      ext i; fin_cases i <;> simp [cross] <;> ring
    have h2 : σ * D * (σ * D)⁻¹ = 1 := mul_inv_cancel₀ hσ.ne'
    have h3 : dt w (σ • u) = σ * dt w u := by simp only [dt, Pi.smul_apply, smul_eq_mul]; ring
    have h4 : ip (W 0) (W 1) (W 2) v (σ • u) = σ * ip (W 0) (W 1) (W 2) v u := by simp only [ip, Pi.smul_apply, smul_eq_mul]; ring
    have h5 : dd e ((σ * D)⁻¹ • s) (σ • u) = (σ * D)⁻¹ * σ * dd e s u := by simp only [dd, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, det3_turn, hωc, hωc, hp.inner, hp.inner, det3_comb, ← hDD, h3, h4, h5, row]
    linear_combination (dt w u * ip (W 0) (W 1) (W 2) v e - dt w e * ip (W 0) (W 1) (W 2) v u) * hσ2 + dd e s u * h2
  have hK : det3 (x (o 1) - x (o 0)) (x (o 2) - x (o 1)) (comb p (σ • u)) ≠ 0 := by
    have h := side 0 3 (by decide) (by decide)
    have e : det3 (x (o 1) - x (o 0)) (x (o 2) - x (o 1)) (comb p (σ • u)) = det3 (x (o (0 + 1)) - x (o 0)) (x 3 - x (o 0)) (comb p (σ • u)) := by
      change det3 (x 4 - x 0) (x 3 - x 4) _ = det3 (x 4 - x 0) (x 3 - x 0) _
      simp only [det3, PiLp.sub_apply]; ring
    rw [e]; exact h.ne'
  have hu : comb p (σ • u) ≠ 0 := fun h => hK (by rw [h]; simp [det3])
  refine SidePlanes.isLocallyRupert_of_freeAt hu (SlidingSides.freeAt_of_outline (r := fun m => x (o m)) (i := 0) (j := 1) (ω := ω) (τ := comb p ((σ * D)⁻¹ • s) - cross ω (x 6))
    (fun m => mem_image_of_mem x (mem_univ _)) (fun m v hv h1 h2 => ?_) hK fun m => ?_)
  · obtain ⟨l, -, rfl⟩ := mem_image.1 hv
    exact side m l (fun h => h1 (by rw [h])) fun h => h2 (by rw [h])
  · have e1 : cross ω (x (o m)) = cross ω (x 6 + comb p (cs q (o m))) := by rw [pts]
    have e2 : cross ω (x (o (m + 1))) = cross ω (x 6 + comb p (cs q (o (m + 1)))) := by rw [pts]
    beta_reduce
    rw [e1, e2, sub, speed, speed]
    exact hr m

/-! ## The shadow -/

/-- The conditions on the coordinates `q` and the squared lengths `W`, for the order `0`, `1`, `2`. -/
structure Shape (q : Fin 3 → Fin 3 → ℝ) (W : Fin 3 → ℝ) : Prop where
  wpos : ∀ i, 0 < W i
  pos : ∀ i j, 0 < q i j
  r0 : 0 < q 0 0 + q 0 1 + q 0 2 - 1
  /-- The vertices `4` and `5` are inside the face `1 2 3`. -/
  f1 : (1 - q 0 1 - q 0 2) * q 1 0 + (q 1 1 + q 1 2 - 1) * q 0 0 < 0
  f2 : (1 - q 0 1 - q 0 2) * q 2 0 + (q 2 1 + q 2 2 - 1) * q 0 0 < 0
  s : 0 < (q 1 0 - 1) * (q 0 1 + q 0 2) - (q 1 1 + q 1 2) * (q 0 0 - 1)
  x1 : 1 ≤ q 1 0
  xd : q 0 0 < q 1 0
  a : (1 - q 1 0) * (q 2 1 + q 2 2) < (1 - q 2 0) * (q 1 1 + q 1 2)
  b : (q 0 1 + q 0 2 - q 1 1 - q 1 2) * (q 2 0 - q 1 0) < (q 0 0 - q 1 0) * (q 2 1 + q 2 2 - q 1 1 - q 1 2) ∨
    (q 0 1 + q 0 2 - q 1 1 - q 1 2) * (q 2 0 - q 1 0) = (q 0 0 - q 1 0) * (q 2 1 + q 2 2 - q 1 1 - q 1 2) ∧ 0 < dd (q 0) (q 1) (q 2)
  h0 : W 1 * q 0 1 < W 2 * q 0 2
  h1 : W 1 * q 1 1 < W 2 * q 1 2
  key : (W 2 * q 1 2 - W 1 * q 1 1) * (q 1 0 - 1) * (W 0 * q 0 0 ^ 2 + W 1 * q 0 1 * (q 0 1 + q 0 2 - 1)) <
    (W 2 * q 0 2 - W 1 * q 0 1) * q 0 0 * (W 0 * q 1 0 * (q 1 0 - 1) + W 1 * q 1 1 * (q 1 1 + q 1 2))

/-- The factor of `e` in the screen determinant, for the view `(e, -(1 + t e), 1)`. -/
def C1 (t : ℝ) (a b c : Fin 3 → ℝ) : ℝ := (b 1 - a 1) * (c 2 - a 2) - (b 2 - a 2) * (c 1 - a 1) - t * ((b 2 - a 2) * (c 0 - a 0) - (b 0 - a 0) * (c 2 - a 2))

theorem screen (t e : ℝ) (a b c : Fin 3 → ℝ) : dd (b - a) (c - a) ![e, -(1 + t * e), 1] = C0 a b c + e * C1 t a b c := by
  simp [dd, C0, C1]; ring

theorem exists_tilt_number {A B d K : ℝ} (hd : 0 < d) (hK : 0 < K) : ∃ t : ℝ, 0 < A + t * d ∧ 0 < B + t * K := by
  refine ⟨max ((1 - A) / d) ((1 - B) / K), ?_, ?_⟩
  · have := (div_le_iff₀ hd).1 (le_max_left ((1 - A) / d) ((1 - B) / K)); linarith
  · have := (div_le_iff₀ hK).1 (le_max_right ((1 - A) / d) ((1 - B) / K)); linarith

/-- The tip is on the left of the side from `4` to `3`. -/
theorem Shape.tip_left (H : Shape q W) : 0 < q 1 0 * (q 0 1 + q 0 2) - q 0 0 * (q 1 1 + q 1 2) := by
  linarith [H.f1, H.xd]

/-- If the vertices `3`, `4`, `5` are on a line of the screen, then the tilt moves `5` to the inner side. -/
theorem Shape.tie (H : Shape q W) (h : (q 0 1 + q 0 2 - q 1 1 - q 1 2) * (q 2 0 - q 1 0) = (q 0 0 - q 1 0) * (q 2 1 + q 2 2 - q 1 1 - q 1 2)) (hd : 0 < dd (q 0) (q 1) (q 2)) :
    0 < -((q 0 2 - q 1 2) * (q 2 0 - q 1 0) - (q 0 0 - q 1 0) * (q 2 2 - q 1 2)) := by
  have e : -((q 0 2 - q 1 2) * (q 2 0 - q 1 0) - (q 0 0 - q 1 0) * (q 2 2 - q 1 2)) * (q 1 0 * (q 0 1 + q 0 2) - q 0 0 * (q 1 1 + q 1 2)) = dd (q 0) (q 1) (q 2) * (q 1 0 - q 0 0) := by
    simp only [dd]; linear_combination -(q 1 0 * q 0 2 - q 0 0 * q 1 2) * h
  exact pos_of_mul_pos_left (by rw [e]; exact mul_pos hd (sub_pos.2 H.xd)) H.tip_left.le

/-- The shadow is a pentagon with the corners `0`, `4`, `3`, `2`, `6`, for all views with a small `e`. -/
theorem Shape.exists_view (H : Shape q W) : ∃ t : ℝ, ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ m l, l ≠ o m → l ≠ o (m + 1) → 0 < dd (cs q (o (m + 1)) - cs q (o m)) (cs q l - cs q (o m)) ![e, -(1 + t * e), 1] := by
  have p := H.pos
  have p00 := p 0 0
  have p01 := p 0 1
  have p02 := p 0 2
  have p10 := p 1 0
  have p11 := p 1 1
  have p12 := p 1 2
  have p20 := p 2 0
  have p21 := p 2 1
  have p22 := p 2 2
  have r0 := H.r0
  have f1 := H.f1
  have f2 := H.f2
  have s := H.s
  have x1 := H.x1
  have a := H.a
  have h := H.tip_left
  obtain ⟨t, t1, t2⟩ : ∃ t : ℝ, 0 < (q 0 1 + q 0 2 - 1) + t * q 0 0 ∧ (0 < C0 (q 1) (q 0) (q 2) ∨ C0 (q 1) (q 0) (q 2) = 0 ∧ 0 < C1 t (q 1) (q 0) (q 2)) := by
    rcases H.b with b | ⟨b, hd⟩
    · obtain ⟨t, h1, -⟩ := exists_tilt_number (A := q 0 1 + q 0 2 - 1) (B := 0) p00 one_pos
      exact ⟨t, h1, .inl (by simp only [C0]; linarith)⟩
    · obtain ⟨t, h1, h2⟩ := exists_tilt_number (A := q 0 1 + q 0 2 - 1) (B := (q 0 1 - q 1 1) * (q 2 2 - q 1 2) - (q 0 2 - q 1 2) * (q 2 1 - q 1 1)) p00 (H.tie b hd)
      exact ⟨t, h1, .inr ⟨by simp only [C0]; linarith, by simp only [C1]; linarith⟩⟩
  have side : ∀ m l, l ≠ o m → l ≠ o (m + 1) → 0 < C0 (cs q (o m)) (cs q (o (m + 1))) (cs q l) ∨ C0 (cs q (o m)) (cs q (o (m + 1))) (cs q l) = 0 ∧ 0 < C1 t (cs q (o m)) (cs q (o (m + 1))) (cs q l) := by
    refine SlidingSides.forall_five ?_ ?_ ?_ ?_ ?_
    · change ∀ l, l ≠ 0 → l ≠ 4 → 0 < C0 (cs q 0) (cs q 4) (cs q l) ∨ C0 (cs q 0) (cs q 4) (cs q l) = 0 ∧ 0 < C1 t (cs q 0) (cs q 4) (cs q l)
      intro l h1 h2
      fin_cases l <;> first
        | exact absurd rfl h1
        | exact absurd rfl h2
        | (left; simp [C0, cs]; linarith)
    · change ∀ l, l ≠ 4 → l ≠ 3 → 0 < C0 (cs q 4) (cs q 3) (cs q l) ∨ C0 (cs q 4) (cs q 3) (cs q l) = 0 ∧ 0 < C1 t (cs q 4) (cs q 3) (cs q l)
      intro l h1 h2
      fin_cases l <;> first
        | exact absurd rfl h1
        | exact absurd rfl h2
        | exact t2
        | (left; simp [C0, cs]; linarith)
    · change ∀ l, l ≠ 3 → l ≠ 2 → 0 < C0 (cs q 3) (cs q 2) (cs q l) ∨ C0 (cs q 3) (cs q 2) (cs q l) = 0 ∧ 0 < C1 t (cs q 3) (cs q 2) (cs q l)
      intro l h1 h2
      fin_cases l <;> first
        | exact absurd rfl h1
        | exact absurd rfl h2
        | (left; simp [C0, cs]; linarith)
        | (right; constructor <;> simp [C0, C1, cs] <;> linarith)
    · change ∀ l, l ≠ 2 → l ≠ 6 → 0 < C0 (cs q 2) (cs q 6) (cs q l) ∨ C0 (cs q 2) (cs q 6) (cs q l) = 0 ∧ 0 < C1 t (cs q 2) (cs q 6) (cs q l)
      intro l h1 h2
      fin_cases l <;> first
        | exact absurd rfl h1
        | exact absurd rfl h2
        | (left; simp [C0, cs]; done)
        | (left; simp [C0, cs]; linarith)
        | (right; simp [C0, C1, cs])
    · change ∀ l, l ≠ 6 → l ≠ 0 → 0 < C0 (cs q 6) (cs q 0) (cs q l) ∨ C0 (cs q 6) (cs q 0) (cs q l) = 0 ∧ 0 < C1 t (cs q 6) (cs q 0) (cs q l)
      intro l h1 h2
      fin_cases l <;> first
        | exact absurd rfl h1
        | exact absurd rfl h2
        | (left; simp [C0, cs]; done)
        | (left; simp [C0, cs]; linarith)
  refine ⟨t, eventually_all.2 fun m => eventually_all.2 fun l => ?_⟩
  by_cases k1 : l = o m
  · exact .of_forall fun e k => absurd k1 k
  by_cases k2 : l = o (m + 1)
  · exact .of_forall fun e _ k => absurd k2 k
  exact (eventually_pos (side m l k1 k2)).mono fun e he _ _ => by rw [screen]; exact he

/-! ## The motion -/

theorem ev {f : ℝ → ℝ} (hf : Continuous f) (h : 0 < f 0) : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < f e :=
  nhdsWithin_le_nhds (hf.continuousAt.eventually (lt_mem_nhds h))

theorem ev_mul {f g : ℝ → ℝ} (hg : Continuous g) (h : 0 < g 0) (e : ∀ e, f e = e * g e) : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < f e := by
  filter_upwards [ev hg h, self_mem_nhdsWithin] with t h1 h2
  rw [e]; exact mul_pos h2 h1

/-- Writes out the coordinates. -/
local macro "vals" : tactic => `(tactic|
  simp only [row, ip, dd, dt, RightAngledTip.cs0, RightAngledTip.cs1, RightAngledTip.cs2, RightAngledTip.cs3, RightAngledTip.cs4, RightAngledTip.cs5, RightAngledTip.cs6, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])

/-- The number `z` for the turn, if the corner `4` sticks out. -/
theorem Shape.exists_turn (H : Shape q W) (h : 1 < q 1 0) : ∃ z : ℝ, 0 < z ∧
    0 < (q 1 0 - 1) * (W 0 * q 1 0 - z * (W 2 * q 1 2 - W 1 * q 1 1)) + (q 1 1 + q 1 2) * (W 1 * q 1 1) ∧
    0 < (q 0 0 - q 1 0) * (W 0 * q 1 0 - z * (W 2 * q 1 2 - W 1 * q 1 1)) + (q 0 1 + q 0 2 - q 1 1 - q 1 2) * (W 1 * q 1 1) ∧
    0 < (q 0 0 - q 1 0) * (W 0 * q 0 0 - z * (W 2 * q 0 2 - W 1 * q 0 1)) + (q 0 1 + q 0 2 - q 1 1 - q 1 2) * (W 1 * q 0 1) ∧
    0 < -q 0 0 * (W 0 * q 0 0 - z * (W 2 * q 0 2 - W 1 * q 0 1)) + (1 - q 0 1 - q 0 2) * (W 1 * q 0 1) := by
  have w0 := H.wpos 0
  have w1 := H.wpos 1
  have d := H.pos 0 0
  have p01 := H.pos 0 1
  have p11 := H.pos 1 1
  have p12 := H.pos 1 2
  have x0 := H.pos 1 0
  have s := H.s
  have f1 := H.f1
  have key := H.key
  have xd := sub_pos.2 H.xd
  have x1 := sub_pos.2 h
  obtain ⟨E0, e0⟩ : ∃ E, E = W 2 * q 0 2 - W 1 * q 0 1 := ⟨_, rfl⟩
  obtain ⟨E1, e1⟩ : ∃ E, E = W 2 * q 1 2 - W 1 * q 1 1 := ⟨_, rfl⟩
  have h0 : 0 < E0 := by rw [e0]; exact sub_pos.2 H.h0
  have h1 : 0 < E1 := by rw [e1]; exact sub_pos.2 H.h1
  rw [← e0, ← e1] at key ⊢
  obtain ⟨U, hU⟩ : ∃ U, U = W 0 * q 1 0 * (q 1 0 - 1) + W 1 * q 1 1 * (q 1 1 + q 1 2) := ⟨_, rfl⟩
  have U0 : 0 < U := by rw [hU]; positivity
  rw [← hU] at key
  have A := mul_pos w1 p11
  have B := mul_pos w1 p01
  -- the bounds, from below and from above
  obtain ⟨z, z1, z2⟩ : ∃ z, max (max 0 ((W 0 * q 0 0 ^ 2 + W 1 * q 0 1 * (q 0 1 + q 0 2 - 1)) / (q 0 0 * E0)))
      ((W 0 * q 1 0 * (q 1 0 - q 0 0) - (q 0 1 + q 0 2 - q 1 1 - q 1 2) * (W 1 * q 1 1)) / ((q 1 0 - q 0 0) * E1)) < z ∧ z < U / ((q 1 0 - 1) * E1) := by
    refine exists_between (max_lt (max_lt (by positivity) ?_) ?_)
    · rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    · rw [div_lt_div_iff₀ (by positivity) (by positivity), hU]
      have := mul_pos (mul_pos h1 A) s
      linarith
  have z3 := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt z1)
  have z4 := (div_lt_iff₀ (by positivity)).1 ((le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt z1))
  have z5 := (div_lt_iff₀ (by positivity)).1 ((le_max_right _ _).trans_lt z1)
  have z6 := (lt_div_iff₀ (by positivity)).1 z2
  refine ⟨z, z3, by rw [hU] at z6; linarith, by linarith, ?_, by linarith⟩
  -- the bound at the corner `3` for the side to `4` follows from the bound for the side to `2`
  refine pos_of_mul_pos_left (b := q 0 0) ?_ d.le
  have k1 := mul_lt_mul_of_pos_left z4 xd
  have k2 := mul_pos B (neg_pos.2 f1)
  linarith

/-- **The corner `4` sticks out.** -/
theorem Shape.rows_of_lt (H : Shape q W) (h : 1 < q 1 0) (t : ℝ) : ∃ w s : Fin 3 → ℝ, ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ m,
    0 < row W ![e, -(1 + t * e), 1] w s (cs q (o (m + 1)) - cs q (o m)) (cs q (o m)) ∧ 0 < row W ![e, -(1 + t * e), 1] w s (cs q (o (m + 1)) - cs q (o m)) (cs q (o (m + 1))) := by
  obtain ⟨z, z0, z1, z2, z3, z4⟩ := H.exists_turn h
  have w0 := H.wpos 0
  have w2 := H.wpos 2
  have d := H.pos 0 0
  have x1 := sub_pos.2 h
  have y (a b : ℝ) (h : 0 < a) : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < a + y * b := eventually_pos (.inl h)
  have yp : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y := self_mem_nhdsWithin
  obtain ⟨y, y0, y1, y2, y3, y4, y5, y6⟩ := (yp.and ((y _ (q 1 0 - 1 - (q 1 1 + q 1 2)) (mul_pos x1 w0)).and ((y _ (q 1 0 - 1 - (q 1 1 + q 1 2)) z1).and
    ((y _ (q 0 0 - q 1 0 - (q 0 1 + q 0 2 - q 1 1 - q 1 2)) z2).and ((y _ (q 0 0 - q 1 0 - (q 0 1 + q 0 2 - q 1 1 - q 1 2)) z3).and
    ((y _ (-q 0 0 - (1 - q 0 1 - q 0 2)) z4).and (y _ (-q 0 0 - (1 - q 0 1 - q 0 2)) (mul_pos d (mul_pos z0 w2))))))))).exists
  refine ⟨![z, 0, 1], ![y, y, 0], eventually_all.2 fun m => ?_⟩
  revert m
  refine SlidingSides.forall_five ?_ ?_ ?_ ?_ ?_
  · change ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < row W ![e, -(1 + t * e), 1] ![z, 0, 1] ![y, y, 0] (cs q 4 - cs q 0) (cs q 0) ∧ 0 < row W ![e, -(1 + t * e), 1] ![z, 0, 1] ![y, y, 0] (cs q 4 - cs q 0) (cs q 4)
    exact (ev (by vals; fun_prop) (by vals; linarith)).and (ev (by vals; fun_prop) (by vals; linarith))
  · change ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < row W ![e, -(1 + t * e), 1] ![z, 0, 1] ![y, y, 0] (cs q 3 - cs q 4) (cs q 4) ∧ 0 < row W ![e, -(1 + t * e), 1] ![z, 0, 1] ![y, y, 0] (cs q 3 - cs q 4) (cs q 3)
    exact (ev (by vals; fun_prop) (by vals; linarith)).and (ev (by vals; fun_prop) (by vals; linarith))
  · change ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < row W ![e, -(1 + t * e), 1] ![z, 0, 1] ![y, y, 0] (cs q 2 - cs q 3) (cs q 3) ∧ 0 < row W ![e, -(1 + t * e), 1] ![z, 0, 1] ![y, y, 0] (cs q 2 - cs q 3) (cs q 2)
    exact (ev (by vals; fun_prop) (by vals; linarith)).and (ev (by vals; fun_prop) (by vals; linarith))
  · change ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < row W ![e, -(1 + t * e), 1] ![z, 0, 1] ![y, y, 0] (cs q 6 - cs q 2) (cs q 2) ∧ 0 < row W ![e, -(1 + t * e), 1] ![z, 0, 1] ![y, y, 0] (cs q 6 - cs q 2) (cs q 6)
    exact (ev (by vals; fun_prop) (by vals; linarith)).and (ev (by vals; fun_prop) (by vals; linarith))
  · change ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < row W ![e, -(1 + t * e), 1] ![z, 0, 1] ![y, y, 0] (cs q 0 - cs q 6) (cs q 6) ∧ 0 < row W ![e, -(1 + t * e), 1] ![z, 0, 1] ![y, y, 0] (cs q 0 - cs q 6) (cs q 0)
    exact (ev (by vals; fun_prop) (by vals; linarith)).and (ev (by vals; fun_prop) (by vals; linarith))

/-- **Two sides are parallel.** -/
theorem Shape.rows_of_eq (H : Shape q W) (h : q 1 0 = 1) (t : ℝ) : ∃ w s : ℝ → Fin 3 → ℝ, ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ m,
    0 < row W ![e, -(1 + t * e), 1] (w e) (s e) (cs q (o (m + 1)) - cs q (o m)) (cs q (o m)) ∧ 0 < row W ![e, -(1 + t * e), 1] (w e) (s e) (cs q (o (m + 1)) - cs q (o m)) (cs q (o (m + 1))) := by
  have w1 := H.wpos 1
  have w2 := H.wpos 2
  have d := H.pos 0 0
  have d1 : 0 < 1 - q 0 0 := by linarith [H.xd]
  have p11 := H.pos 1 1
  have p12 := H.pos 1 2
  have h0 := sub_pos.2 H.h0
  have h1 := sub_pos.2 H.h1
  have L : 0 < q 1 1 + q 1 2 := add_pos p11 p12
  obtain ⟨y, y0, y1⟩ : ∃ y, 0 < y ∧ 2 * (q 1 1 + q 1 2) * y < min (min (W 2 * q 0 2 - W 1 * q 0 1) (W 2 * q 1 2 - W 1 * q 1 1)) (W 2) := by
    have m : 0 < min (min (W 2 * q 0 2 - W 1 * q 0 1) (W 2 * q 1 2 - W 1 * q 1 1)) (W 2) := lt_min (lt_min h0 h1) w2
    refine ⟨_ / (4 * (q 1 1 + q 1 2)), div_pos m (by positivity), ?_⟩
    have e : ∀ M : ℝ, 2 * (q 1 1 + q 1 2) * (M / (4 * (q 1 1 + q 1 2))) = M / 2 := fun M => by field_simp; ring
    rw [e]; exact half_lt_self m
  obtain ⟨⟨y2, y3⟩, y4⟩ := (lt_min_iff.1 y1).imp_left lt_min_iff.1
  obtain ⟨g, hg⟩ : ∃ g, g * (W 1 * (q 1 1 + q 1 2)) = W 2 * q 1 2 - W 1 * q 1 1 := ⟨_, div_mul_cancel₀ _ (by positivity)⟩
  have m1 := mul_pos y0 p11
  have m2 := mul_pos d1 (sub_pos.2 y3)
  have m3 := mul_pos d1 (sub_pos.2 y2)
  have m4 := mul_pos d (sub_pos.2 y2)
  have m5 := mul_pos d (sub_pos.2 y4)
  have m6 := mul_pos L y0
  refine ⟨fun e => ![1, e, e * g], fun e => ![-(e * (y * (q 1 1 + 2 * q 1 2))), 2 * (q 1 1 + q 1 2) * y, 0], eventually_all.2 fun m => ?_⟩
  revert m
  refine SlidingSides.forall_five ?_ ?_ ?_ ?_ ?_
  · refine Filter.Eventually.and (ev_mul (g := fun e => (g - t * e) * 0 - (q 1 1 + g * q 1 2) * (e * W 0) + q 1 1 * (y * (q 1 1 + 2 * q 1 2)) + q 1 2 * ((1 + t * e) * (y * (q 1 1 + 2 * q 1 2)) - 2 * (q 1 1 + q 1 2) * y)) (by fun_prop) ?_ fun e => ?_)
      (ev_mul (g := fun e => (g - t * e) * (W 1 * q 1 1 ^ 2 + W 2 * q 1 2 ^ 2) - (q 1 1 + g * q 1 2) * (e * W 0 - (1 + t * e) * W 1 * q 1 1 + W 2 * q 1 2) + q 1 1 * (y * (q 1 1 + 2 * q 1 2)) +
        q 1 2 * ((1 + t * e) * (y * (q 1 1 + 2 * q 1 2)) - 2 * (q 1 1 + q 1 2) * y)) (by fun_prop) ?_ fun e => ?_)
    · have := mul_pos L m1; simp only [mul_zero, zero_mul]; linarith
    · change row W _ _ _ (cs q 4 - cs q 0) (cs q 0) = _
      vals; rw [h]; ring
    · have := mul_pos L m1; simp only [mul_zero, zero_mul]; linear_combination this - q 1 1 * hg
    · change row W _ _ _ (cs q 4 - cs q 0) (cs q 4) = _
      vals; rw [h]; ring
  · change ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < row W _ _ _ (cs q 3 - cs q 4) (cs q 4) ∧ 0 < row W _ _ _ (cs q 3 - cs q 4) (cs q 3)
    exact (ev (by vals; fun_prop) (by vals; rw [h]; linarith)).and (ev (by vals; fun_prop) (by vals; rw [h]; linarith))
  · change ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < row W _ _ _ (cs q 2 - cs q 3) (cs q 3) ∧ 0 < row W _ _ _ (cs q 2 - cs q 3) (cs q 2)
    exact (ev (by vals; fun_prop) (by vals; linarith)).and (ev (by vals; fun_prop) (by vals; linarith))
  · refine Filter.Eventually.and (ev_mul (g := fun e => -(g - t * e) * W 2 + g * W 2 - (1 + t * e) * (y * (q 1 1 + 2 * q 1 2)) + 2 * (q 1 1 + q 1 2) * y) (by fun_prop) ?_ fun e => ?_)
      (ev_mul (g := fun e => -(1 + t * e) * (y * (q 1 1 + 2 * q 1 2)) + 2 * (q 1 1 + q 1 2) * y) (by fun_prop) ?_ fun e => ?_)
    · simp only [mul_zero]; linarith
    · change row W _ _ _ (cs q 6 - cs q 2) (cs q 2) = _
      vals; ring
    · simp only [mul_zero]; linarith
    · change row W _ _ _ (cs q 6 - cs q 2) (cs q 6) = _
      vals; ring
  · change ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < row W _ _ _ (cs q 0 - cs q 6) (cs q 6) ∧ 0 < row W _ _ _ (cs q 0 - cs q 6) (cs q 0)
    exact (ev (by vals; fun_prop) (by vals; linarith)).and (ev (by vals; fun_prop) (by vals; linarith))

theorem of_shape (hq : Coordinates x q) (hp : Perp (fun l => ![x 0, x 1, x 2] l - x 6) (W 0) (W 1) (W 2)) (H : Shape q W) : IsLocallyRupert (univ.image x) := by
  obtain ⟨t, ht⟩ := H.exists_view
  rcases H.x1.lt_or_eq with h | h
  · obtain ⟨w, s, hr⟩ := H.rows_of_lt h t
    obtain ⟨e, h1, h2⟩ := (ht.and hr).exists
    exact of_rows hq hp H.wpos _ w s h1 h2
  · obtain ⟨w, s, hr⟩ := H.rows_of_eq h.symm t
    obtain ⟨e, h1, h2⟩ := (ht.and hr).exists
    exact of_rows hq hp H.wpos _ (w e) (s e) h1 h2

/-! ## The orders -/

theorem relabel_basis (x : Fin 7 → ℝ³) (i j k l : Fin 3) : ![(x ∘ relabel i j k) 0, (x ∘ relabel i j k) 1, (x ∘ relabel i j k) 2] l = ![x 0, x 1, x 2] (![i, j, k] l) := by
  have h (l : Fin 3) : x (![0, 1, 2] l) = ![x 0, x 1, x 2] l := by fin_cases l <;> rfl
  fin_cases l
  exacts [h i, h j, h k]

theorem relabel_points (x : Fin 7 → ℝ³) (i j k l : Fin 3) : ![(x ∘ relabel i j k) 3, (x ∘ relabel i j k) 4, (x ∘ relabel i j k) 5] l = ![x 3, x 4, x 5] (![i, j, k] l) := by
  have h (l : Fin 3) : x (![3, 4, 5] l) = ![x 3, x 4, x 5] l := by fin_cases l <;> rfl
  fin_cases l
  exacts [h i, h j, h k]

theorem coordinates_relabel (hq : Coordinates x q) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : Coordinates (x ∘ relabel i j k) (fun m n => q (![i, j, k] m) (![i, j, k] n)) := by
  intro l
  change _ - x 6 = ∑ m, _ • (_ - x 6)
  simp only [relabel_basis, relabel_points]
  obtain ⟨σ, rfl, rfl, rfl⟩ := RightAngledTip.exists_perm i j k hij hjk hik
  have hσ : ∀ m, ![σ 0, σ 1, σ 2] m = σ m := fun m => by fin_cases m <;> rfl
  simp only [hσ]
  exact (hq (σ l)).trans (Equiv.sum_comp σ fun m => q (σ l) m • (![x 0, x 1, x 2] m - x 6)).symm

theorem of_order (hq : Coordinates x q) (hp : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) (hW : ∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (H : Shape (fun m n => q (![i, j, k] m) (![i, j, k] n)) (fun l => W (![i, j, k] l))) : IsLocallyRupert (univ.image x) := by
  have e : univ.image (x ∘ relabel i j k) = univ.image x := by
    rw [← image_image, image_univ_of_surjective (Finite.surjective_of_injective (relabel_injective i j k hij hjk hik))]
  have self (l : Fin 3) : ⟪![x 0, x 1, x 2] l - x 6, ![x 0, x 1, x 2] l - x 6⟫ = W l := by rw [hW, real_inner_self_eq_norm_sq]
  rw [← e]
  refine of_shape (coordinates_relabel hq hij hjk hik) ?_ H
  change Perp (fun l => ![(x ∘ relabel i j k) 0, (x ∘ relabel i j k) 1, (x ∘ relabel i j k) 2] l - x 6) _ _ _
  simp only [relabel_basis]
  exact ⟨self i, self j, self k, hp i j hij, hp i k hik, hp j k hjk⟩

/-- The nine faces give the other inequalities. -/
theorem shape (hF : ∀ s ∈ Faces, ∃ m, IsOuterNormal x s m) (hq : Coordinates x q) (hW : ∀ l, 0 < W l) (x1 : 1 ≤ q 1 0) (xd : q 0 0 < q 1 0)
    (a : (1 - q 1 0) * (q 2 1 + q 2 2) < (1 - q 2 0) * (q 1 1 + q 1 2))
    (b : (q 0 1 + q 0 2 - q 1 1 - q 1 2) * (q 2 0 - q 1 0) < (q 0 0 - q 1 0) * (q 2 1 + q 2 2 - q 1 1 - q 1 2) ∨
      (q 0 1 + q 0 2 - q 1 1 - q 1 2) * (q 2 0 - q 1 0) = (q 0 0 - q 1 0) * (q 2 1 + q 2 2 - q 1 1 - q 1 2) ∧ 0 < dd (q 0) (q 1) (q 2))
    (h0 : W 1 * q 0 1 < W 2 * q 0 2) (h1 : W 1 * q 1 1 < W 2 * q 1 2)
    (key : (W 2 * q 1 2 - W 1 * q 1 1) * (q 1 0 - 1) * (W 0 * q 0 0 ^ 2 + W 1 * q 0 1 * (q 0 1 + q 0 2 - 1)) <
      (W 2 * q 0 2 - W 1 * q 0 1) * q 0 0 * (W 0 * q 1 0 * (q 1 0 - 1) + W 1 * q 1 1 * (q 1 1 + q 1 2))) : Shape q W := by
  obtain ⟨t, f, g, S⟩ := exists_solid hF hq
  obtain ⟨-, ⟨d0, d1, -⟩, -, ⟨k1, k2⟩, ⟨k3, k4⟩, -⟩ := S.toCap.next
  obtain ⟨⟨p00, p01, p02⟩, ⟨p10, p11, p12⟩, p20, p21, p22⟩ := S.toCap.pos
  obtain ⟨⟨r0, r1, -⟩, -⟩ := S.toCap.excess
  have n4 : ⟪g 0, x 4 - x 6⟫ = 1 := (same S.g0 (i := 0) (by decide) (by decide)).trans S.ng0
  have n5 : ⟪g 0, x 5 - x 6⟫ = 1 := (same S.g0 (i := 0) (by decide) (by decide)).trans S.ng0
  have n2 := (less S.g0 (i := 0) (j := 2) (by decide) (by decide)).trans_eq S.ng0
  have n3 := (less S.g0 (i := 0) (j := 3) (by decide) (by decide)).trans_eq S.ng0
  rw [S.a1, TipPiercing.comb] at n4
  rw [S.a2, TipPiercing.comb] at n5
  rw [S.a0, TipPiercing.comb] at n3
  rw [S.ng0] at n3 n4 n5
  exact {
    wpos := hW
    pos := by intro i j; fin_cases i <;> fin_cases j <;> assumption
    r0 := r0
    f1 := by linear_combination q 0 0 * k1 - q 1 0 * d0
    f2 := by linear_combination q 0 0 * k2 - q 2 0 * d0
    s := first_convex one_pos n4 n5 n2 n3 (by linarith) (by linear_combination q 1 1 * k3 - q 0 1 * d1) (by linear_combination q 1 1 * k4 - q 2 1 * d1) a
    x1 := x1
    xd := xd
    a := a
    b := b
    h0 := h0
    h1 := h1
    key := key }

theorem _root_.MinimalityExtra.edgeViewWithAFarCornerIsLocallyRupert : EdgeViewWithAFarCornerIsLocallyRupert := by
  intro x q hF hq hp i j k hij hjk hik W hW x1 xd a b h0 h1 key
  obtain ⟨_, _, _, S⟩ := exists_solid hF hq
  have W0 (l : Fin 3) : 0 < W l := by
    rw [hW]
    refine pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ?_)) 2
    fin_cases l <;> exact S.injective.ne (by decide)
  have hf := relabel_injective i j k hij hjk hik
  have hd : Matrix.det (Matrix.of q) = dd (fun n => q i (![i, j, k] n)) (fun n => q j (![i, j, k] n)) (fun n => q k (![i, j, k] n)) := by
    obtain ⟨σ, rfl, rfl, rfl⟩ := RightAngledTip.exists_perm i j k hij hjk hik
    rw [← Matrix.det_submatrix_equiv_self σ, Matrix.det_fin_three]
    simp only [dd, Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  rw [hd] at b
  refine of_order hq hp hW hij hjk hik (shape (x := x ∘ relabel i j k) (fun s hs => ?_) (coordinates_relabel hq hij hjk hik) (fun l => W0 _) x1 xd a b h0 h1 key)
  obtain ⟨m, hm⟩ := hF _ (relabel_faces i j k hij hjk hik s hs)
  exact ⟨m, normal_relabel hf hm⟩

/-- Checks the outer normal of a face of an explicit solid. -/
local macro "normal" : tactic => `(tactic| (intro i hi j; fin_cases i <;> fin_cases j <;> first
  | exact absurd hi (by decide)
  | exact ⟨fun _ => by simp [PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num, fun h => absurd (by decide) h⟩
  | exact ⟨fun h => absurd h (by decide), fun _ => by simp [PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num⟩))

/-- An example without symmetry, for the order `0`, `1`, `2`. The corner `(31, 11, 21)` sticks out. -/
example : IsLocallyRupert (univ.image ![!₂[(30 : ℝ), 0, 0], !₂[0, 30, 0], !₂[0, 0, 30], !₂[11, 21, 31], !₂[31, 11, 21], !₂[21, 31, 10], !₂[0, 0, 0]]) := by
  refine edgeViewWithAFarCornerIsLocallyRupert _ ![![11 / 30, 21 / 30, 31 / 30], ![31 / 30, 11 / 30, 21 / 30], ![21 / 30, 31 / 30, 10 / 30]] (fun t ht => ?_) (fun i => ?_) (fun i j hij => ?_) 0 1 2 (by decide) (by decide) (by decide)
    ![30 ^ 2, 30 ^ 2, 30 ^ 2] (fun l => ?_) ?_ ?_ ?_ (.inl ?_) ?_ ?_ ?_
  · simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨!₂[-1, 0, 0], by normal⟩
    · exact ⟨!₂[0, -1, 0], by normal⟩
    · exact ⟨!₂[0, 0, -1], by normal⟩
    · exact ⟨!₂[-2, 1, 1], by normal⟩
    · exact ⟨!₂[1, -2, 1], by normal⟩
    · exact ⟨!₂[5, 5, -11], by normal⟩
    · exact ⟨!₂[541, 199, -130], by normal⟩
    · exact ⟨!₂[-121, 541, 200], by normal⟩
    · exact ⟨!₂[20, -13, 53], by normal⟩
  · ext l; fin_cases i <;> fin_cases l <;> simp [Fin.sum_univ_three]
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | simp [PiLp.inner_apply, Fin.sum_univ_three]
  · fin_cases l <;> simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  all_goals norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-! ## The family -/

/-- The coordinates of the three vertices for the order `0`, `1`, `2`. -/
def fam (a b c R l : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![R * a, b * (R + l * a), c * (R + l * (1 - c))], ![a * (R + l * (1 - a)), R * b, c * (R + l * b)], ![a * (R + l * c), b * (R + l * (1 - b)), R * c]]

theorem fam_shape {a b c R l s : ℝ} {W : Fin 3 → ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : a + b + c = 1) (hl : l * (a * b + b * c + c * a) = 1) (hR : 0 < R) (s0 : 0 < s)
    (w0 : a * W 0 = s) (w1 : b * W 1 = s) (w2 : c * W 2 = s) (h : 1 ≤ a * (R + l * (1 - a))) : Shape (fam a b c R l) W := by
  have l0 : 0 < l := pos_of_mul_pos_left (hl ▸ one_pos) (by positivity)
  obtain ⟨X, hX⟩ : ∃ X, X = a * (R + l * (1 - a)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = a * (R + l * c) := ⟨_, rfl⟩
  have ea : 1 - a = b + c := by linarith
  have eb : 1 - b = a + c := by linarith
  have ec : 1 - c = a + b := by linarith
  -- the sums of two coordinates
  have s0' : b * (R + l * a) + c * (R + l * (1 - c)) = R + 1 - R * a := by rw [ec]; linear_combination R * hs + hl
  have s1' : R * b + c * (R + l * b) = R + 1 - X := by rw [hX, ea]; linear_combination R * hs + hl
  have s2' : b * (R + l * (1 - b)) + R * c = R + 1 - Y := by rw [hY, eb]; linear_combination R * hs + hl
  have dX : 0 < X - R * a := by rw [hX, ea]; have : 0 < a * (l * (b + c)) := by positivity
                                linarith
  have dY : 0 < Y - R * a := by rw [hY]; have : 0 < a * (l * c) := by positivity
                                linarith
  have dXY : 0 < X - Y := by rw [hX, hY, ea]; have : 0 < a * (l * b) := by positivity
                             linarith
  have mX := mul_pos hR dX
  have mY := mul_pos hR dY
  have mXY := mul_pos hR dXY
  rw [← hX] at h
  -- the heights of `4` and `3`
  have e0 : W 2 * (c * (R + l * (1 - c))) - W 1 * (b * (R + l * a)) = s * l * b := by rw [ec]; linear_combination (R + l * (a + b)) * w2 - (R + l * a) * w1
  have e1 : W 2 * (c * (R + l * b)) - W 1 * (R * b) = s * l * b := by linear_combination (R + l * b) * w2 - R * w1
  have slb : 0 < s * l * b := by positivity
  have e2 : W 0 * (R * a) ^ 2 + W 1 * (b * (R + l * a)) * (R - R * a) = s * (R ^ 2 * a + (R + l * a) * (R - R * a)) := by linear_combination R ^ 2 * a * w0 + (R + l * a) * (R - R * a) * w1
  have e3 : W 0 * X * (X - 1) + W 1 * (R * b) * (R + 1 - X) = s * ((R + l * (1 - a)) * (X - 1) + R * (R + 1 - X)) := by
    rw [show W 0 * X = s * (R + l * (1 - a)) by rw [hX]; linear_combination (R + l * (1 - a)) * w0]
    linear_combination R * (R + 1 - X) * w1
  have e4 : R * a * ((R + l * (1 - a)) * (X - 1) + R * (R + 1 - X)) - (X - 1) * (R ^ 2 * a + (R + l * a) * (R - R * a)) = R ^ 2 * (l * b * c) := by
    have : l * b * c = 1 - l * a * (1 - a) := by rw [ea]; linear_combination hl
    rw [this, hX]; ring
  exact {
    wpos := by
      intro i
      fin_cases i
      exacts [pos_of_mul_pos_right (w0 ▸ s0) ha.le, pos_of_mul_pos_right (w1 ▸ s0) hb.le, pos_of_mul_pos_right (w2 ▸ s0) hc.le]
    pos := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp only [fam, ea, eb, ec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> positivity
    r0 := by change 0 < R * a + b * (R + l * a) + c * (R + l * (1 - c)) - 1; linarith
    f1 := by change (1 - b * (R + l * a) - c * (R + l * (1 - c))) * (a * (R + l * (1 - a))) + (R * b + c * (R + l * b) - 1) * (R * a) < 0; rw [← hX, s1']; linear_combination mX - X * s0'
    f2 := by change (1 - b * (R + l * a) - c * (R + l * (1 - c))) * (a * (R + l * c)) + (b * (R + l * (1 - b)) + R * c - 1) * (R * a) < 0; rw [← hY, s2']; linear_combination mY - Y * s0'
    s := by change 0 < (a * (R + l * (1 - a)) - 1) * (b * (R + l * a) + c * (R + l * (1 - c))) - (R * b + c * (R + l * b)) * (R * a - 1); rw [← hX, s0', s1']; linear_combination mX
    x1 := by change 1 ≤ a * (R + l * (1 - a)); rw [← hX]; exact h
    xd := by change R * a < a * (R + l * (1 - a)); rw [← hX]; exact sub_pos.1 dX
    a := by change (1 - a * (R + l * (1 - a))) * (b * (R + l * (1 - b)) + R * c) < (1 - a * (R + l * c)) * (R * b + c * (R + l * b)); rw [← hX, ← hY, s1', s2']; linear_combination mXY
    b := by
      refine .inr ⟨?_, ?_⟩
      · change (b * (R + l * a) + c * (R + l * (1 - c)) - R * b - c * (R + l * b)) * (a * (R + l * c) - a * (R + l * (1 - a))) =
          (R * a - a * (R + l * (1 - a))) * (b * (R + l * (1 - b)) + R * c - R * b - c * (R + l * b))
        rw [← hX, ← hY]; linear_combination (Y - X) * s0' + (X - Y) * s1' - (R * a - X) * s2' + (R * a - X) * s1'
      · have : 0 < (1 + R) * (l ^ 2 * (a * b * c)) := by positivity
        have e : dd (fam a b c R l 0) (fam a b c R l 1) (fam a b c R l 2) = (1 + R) * (l ^ 2 * (a * b * c)) := by
          simp only [fam, dd, ea, eb, ec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          obtain rfl : c = 1 - a - b := by linarith
          linear_combination l ^ 2 * (a * b * (1 - a - b)) * hl
        rw [e]; exact this
    h0 := by change W 1 * (b * (R + l * a)) < W 2 * (c * (R + l * (1 - c))); linarith
    h1 := by change W 1 * (R * b) < W 2 * (c * (R + l * b)); linarith
    key := by
      change (W 2 * (c * (R + l * b)) - W 1 * (R * b)) * (a * (R + l * (1 - a)) - 1) * (W 0 * (R * a) ^ 2 + W 1 * (b * (R + l * a)) * (b * (R + l * a) + c * (R + l * (1 - c)) - 1)) <
        (W 2 * (c * (R + l * (1 - c))) - W 1 * (b * (R + l * a))) * (R * a) * (W 0 * (a * (R + l * (1 - a))) * (a * (R + l * (1 - a)) - 1) + W 1 * (R * b) * (R * b + c * (R + l * b)))
      rw [e0, e1, ← hX, s0', s1', show R + 1 - R * a - 1 = R - R * a by ring, e2, e3]
      have : 0 < s * l * b * s * (R ^ 2 * (l * b * c)) := by positivity
      linear_combination this - s * l * b * s * e4 }

/-- The family, for all `R` such that one of the three corners sticks out. -/
theorem family {p : Fin 3 → ℝ³} {c : Fin 3 → ℝ} {s R L : ℝ} (hp : ∀ i j, i ≠ j → ⟪p i, p j⟫ = 0) (hc : ∀ i, 0 < c i) (h1 : c 0 + c 1 + c 2 = 1) (hs : 0 < s) (hW : ∀ i, c i * ‖p i‖ ^ 2 = s) (hR : 0 < R)
    (hL : L * (c 0 * c 1 + c 1 * c 2 + c 2 * c 0) = 1) (h : ∃ i, 1 ≤ c i * (R + L * (1 - c i))) : IsLocallyRupert (tipAndTwoTriangles p (fam (c 0) (c 1) (c 2) R L)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = fam (c 0) (c 1) (c 2) R L := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Fin 7 → ℝ³, x = ![p 0, p 1, p 2, ∑ j, q 0 j • p j, ∑ j, q 1 j • p j, ∑ j, q 2 j • p j, 0] := ⟨_, rfl⟩
  have e : tipAndTwoTriangles p q = univ.image x := by
    rw [hx]; ext y; simp only [tipAndTwoTriangles, mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and, Fin.exists_fin_succ, eq_comm (a := y)]
    simp
    clear * - h; tauto
  have b (l : Fin 3) : ![x 0, x 1, x 2] l - x 6 = p l := by rw [hx]; fin_cases l <;> simp
  have a (l : Fin 3) : ![x 3, x 4, x 5] l - x 6 = ∑ j, q l j • p j := by rw [hx]; fin_cases l <;> simp
  rw [← hq, e]
  have co : Coordinates x q := fun l => by simp only [a, b]
  have pe : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0 := by simpa only [b] using hp
  have we : ∀ l, (fun l => ‖p l‖ ^ 2) l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2 := fun l => by rw [b]
  obtain ⟨i, hi⟩ := h
  fin_cases i
  · refine of_order co pe we (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) ?_
    convert fam_shape (W := fun l => ‖p (![0, 1, 2] l)‖ ^ 2) (hc 0) (hc 1) (hc 2) h1 hL hR hs (hW 0) (hW 1) (hW 2) hi using 1
    rw [hq]; ext m n; fin_cases m <;> fin_cases n <;> rfl
  · refine of_order co pe we (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) ?_
    convert fam_shape (W := fun l => ‖p (![1, 2, 0] l)‖ ^ 2) (hc 1) (hc 2) (hc 0) (by linarith) (by linarith) hR hs (hW 1) (hW 2) (hW 0) hi using 1
    rw [hq]; ext m n; fin_cases m <;> fin_cases n <;> rfl
  · refine of_order co pe we (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) ?_
    convert fam_shape (W := fun l => ‖p (![2, 0, 1] l)‖ ^ 2) (hc 2) (hc 0) (hc 1) (by linarith) (by linarith) hR hs (hW 2) (hW 0) (hW 1) hi using 1
    rw [hq]; ext m n; fin_cases m <;> fin_cases n <;> rfl

theorem _root_.MinimalityExtra.parallelTrianglesWithPerpendicularSidesAreLocallyRupert : ParallelTrianglesWithPerpendicularSidesAreLocallyRupert := by
  intro p c s R hp hc h1 hs hW hR L
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  have hL : L * (c 0 * c 1 + c 1 * c 2 + c 2 * c 0) = 1 := one_div_mul_cancel (by positivity)
  refine family hp hc h1 hs hW (by linarith) hL ?_
  by_contra! hN
  have e : c 0 * (R + L * (1 - c 0)) + c 1 * (R + L * (1 - c 1)) + c 2 * (R + L * (1 - c 2)) = R + 2 := by
    linear_combination 2 * hL + (R - L * (c 0 + c 1 + c 2)) * h1
  linarith [hN 0, hN 1, hN 2]

/-- The example: an integer solid with a third turn. -/
example : IsLocallyRupert {0, !₂[(30 : ℝ), 0, 0], !₂[0, 30, 0], !₂[0, 0, 30], !₂[11, 21, 31], !₂[31, 11, 21], !₂[21, 31, 11]} := by
  have h := parallelTrianglesWithPerpendicularSidesAreLocallyRupert ![!₂[(30 : ℝ), 0, 0], !₂[0, 30, 0], !₂[0, 0, 30]] ![1 / 3, 1 / 3, 1 / 3] 300 (11 / 10)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [PiLp.inner_apply, Fin.sum_univ_three])
    (fun i => by fin_cases i <;> norm_num) (by norm_num) (by norm_num) (fun i => by fin_cases i <;> norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]) (by norm_num)
  convert h using 1
  ext y
  have e0 : !₂[(11 : ℝ), 21, 31] = (11 / 30 : ℝ) • !₂[(30 : ℝ), 0, 0] + (21 / 30 : ℝ) • !₂[(0 : ℝ), 30, 0] + (31 / 30 : ℝ) • !₂[(0 : ℝ), 0, 30] := by ext l; fin_cases l <;> norm_num
  have e1 : !₂[(31 : ℝ), 11, 21] = (31 / 30 : ℝ) • !₂[(30 : ℝ), 0, 0] + (11 / 30 : ℝ) • !₂[(0 : ℝ), 30, 0] + (21 / 30 : ℝ) • !₂[(0 : ℝ), 0, 30] := by ext l; fin_cases l <;> norm_num
  have e2 : !₂[(21 : ℝ), 31, 11] = (21 / 30 : ℝ) • !₂[(30 : ℝ), 0, 0] + (31 / 30 : ℝ) • !₂[(0 : ℝ), 30, 0] + (11 / 30 : ℝ) • !₂[(0 : ℝ), 0, 30] := by ext l; fin_cases l <;> norm_num
  rw [e0, e1, e2]
  simp only [tipAndTwoTriangles, mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and, Fin.exists_fin_succ, Fin.sum_univ_three, eq_comm (a := y)]
  norm_num
  clear * -; tauto

end MinimalityExtra.EdgeViewFarCorner
