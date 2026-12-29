module

public import MinimalityExtra.NarrowParallelFaces
public import MinimalityExtra.TwoParallelFaces
public import MinimalityExtra.FiveWrongOrders

/-!
# Five balanced vertices and two parallel faces

The main theorem is `parallel_faces`. The theorems on two parallel faces apply directly, or after reversing the pentagon,
except in the narrow case `NarrowParallelFaces.narrow_case`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.ParallelFacesReduction

open MinimalityExtra.FiveWrongOrders
open Minimality.TricappedViews (on off off' Side)
open ViewAlongAnApexEdge (Strict)
open EdgeViewOfABipyramid (rename)
open CentersOfABipyramid (τ τ_inj)

variable {x y : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {J c k d f b m t G H s H₁ r₁ G₄ H₄ z : ℝ}

/-- The chart at the vertex `3` in which the faces `125` and `346` are parallel. -/
private abbrev Ch (y : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (J c k d f b m t G H s H₁ r₁ G₄ H₄ : ℝ) : Prop :=
  Chart y U V J c k 1 d f 1 b m t G H s 0 0 H₁ r₁ G₄ H₄

/-- A bipyramid with five balanced vertices whose faces `125` and `346` are parallel has such a chart.
Why: in the chart at the vertex `3` the parallelism makes the two remaining numbers equal to `1`. -/
private theorem exists_chart (F : Five y U V) (z0 : z < 0) (e : V 3 = z • U 1) :
    ∃ J c k d f b m t G H s H₁ r₁ G₄ H₄ : ℝ, Ch y U V J c k d f b m t G H s H₁ r₁ G₄ H₄ := by
  obtain ⟨J, c, k, i, d, f, a, b, m, t, G, H, s, u₁, G₁, H₁, r₁, G₄, H₄, C⟩ := F.chart
  obtain ⟨l, l0, e1, e2, e3⟩ := ratio_of C.v3 C.u1 z0 e
  have hu : u₁ = 0 := (mul_eq_zero.1 e2.symm).resolve_left l0.ne
  have hG : G₁ = 0 := (mul_eq_zero.1 e3.symm).resolve_left l0.ne
  have hi : i = 1 := by have h := C.N.uB₁; rw [hu, hG] at h; linarith
  have ha : a = 1 := by have h := C.N.uC₁; rw [hu, hG] at h; linarith
  subst hu hG hi ha
  exact ⟨J, c, k, d, f, b, m, t, G, H, s, H₁, r₁, G₄, H₄, C⟩

/-- The coordinates in the chart are unique. Why: three faces each see one more coordinate. -/
private theorem unique (C : Ch y U V J c k d f b m t G H s H₁ r₁ G₄ H₄) {α β γ α' β' γ' : ℝ} (h : pt y α β γ = pt y α' β' γ') :
    α = α' ∧ β = β' ∧ γ = γ' := by
  obtain ⟨κ, κ0, h1⟩ := C.u1
  obtain ⟨κ', κ0', h3⟩ := C.u3
  obtain ⟨κ'', κ0'', h2⟩ := C.v2
  have e1 := h1 α β γ
  have e2 := h2 α β γ
  have e3 := h3 α β γ
  rw [h, h1] at e1
  rw [h, h2] at e2
  rw [h, h3] at e3
  have a := mul_left_cancel₀ κ0.ne' e1
  have g := mul_left_cancel₀ κ0'.ne' e3
  have q := mul_left_cancel₀ κ0''.ne' e2
  have a' : α = α' := by linarith
  subst a'
  exact ⟨rfl, by linarith, by linarith⟩

/-- The signs of the numbers of the chart. -/
private structure Facts (J c k d f b m : ℝ) : Prop where
  J0 : 0 < J
  J1 : J < 1
  c0 : 0 < c
  k0 : 0 < k
  d0 : 0 < d
  db : d < b
  df : d < f
  m0 : 0 < m
  mb : m < b
  h : 0 < J + c + k - 1
  bal : 0 < b * (J + k - 1) + c * m

private theorem det_sum (α β γ : ℝ) (y : Fin 7 → ℝ³) :
    det3 (pt y 1 (-1) 0) (pt y 0 (-1) 1) (pt y α β γ) = (α + β + γ) * det3 (y 5 - y 3) (y 6 - y 3) (y 4 - y 3) := by
  simp only [pt, det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The signs follow from the faces and the balance at the vertices `3` and `4`. -/
private theorem facts (F : Five y U V) (C : Ch y U V J c k d f b m t G H s H₁ r₁ G₄ H₄) : Facts J c k d f b m ∧ t < 1 := by
  have N := C.N
  have hf : f * G = d * t := by linear_combination N.uB
  have t0 : 0 < t := by
    have h : m * G < b * t := by linarith [N.uC]
    have h' : m * (d * t) < f * (b * t) := by
      rw [← hf]; linarith [mul_lt_mul_of_pos_left h N.f0]
    have : 0 < t * (b * f - m * d) := by linarith
    exact pos_of_mul_pos_left this (sub_pos.2 N.uB₂).le
  have G0 : 0 < G := pos_of_mul_pos_right (a := f) (by rw [hf]; exact mul_pos N.d0 t0) N.f0.le
  have J1 : J < 1 := by linarith [N.uA, mul_pos N.c0 t0, mul_pos N.k0 G0]
  have hh : 0 < J + c + k - 1 := by
    have : k * G₄ < k * 1 := mul_lt_mul_of_pos_left N.G₄1 N.k0
    linarith [N.uA₄]
  have e40 : y 5 - y 4 = pt y 1 (-1) 0 := by simp only [pt]; module
  have e41 : y 6 - y 4 = pt y 0 (-1) 1 := by simp only [pt]; module
  have eA : y 0 - y 4 = pt y J (c - 1) k := by
    rw [← sub_sub_sub_cancel_right (y 0) (y 4) (y 3), C.hA]; simp only [pt]; module
  have eB : y 1 - y 4 = pt y 1 (-d - 1) f := by
    rw [← sub_sub_sub_cancel_right (y 1) (y 4) (y 3), C.hB]; simp only [pt]; module
  have eC : y 2 - y 4 = pt y 1 (-b - 1) m := by
    have h : y 2 - y 3 = pt y 1 (-b) m := by rw [← C.hC, one_smul]
    rw [← sub_sub_sub_cancel_right (y 2) (y 4) (y 3), h]; simp only [pt]; module
  have eD : y 3 - y 4 = pt y 0 (-1) 0 := by simp only [pt]; module
  have sq : ∀ p q D : ℝ, 0 < p * D * (q * D) → 0 < p * q := fun p q D h => by
    have : 0 < p * q * D ^ 2 := by linear_combination h
    exact pos_of_mul_pos_left this (sq_nonneg D)
  have o1 : 0 < det3 (y 5 - y 4) (y 6 - y 4) (y 0 - y 4) * det3 (y 5 - y 4) (y 6 - y 4) (y 1 - y 4) := F.o1 4
  have o4 : 0 < det3 (y 5 - y 4) (y 6 - y 4) (y 3 - y 4) * det3 (y 5 - y 4) (y 6 - y 4) (y 2 - y 4) := F.o4 4
  rw [e40, e41, eA, eB, det_sum, det_sum] at o1
  rw [e40, e41, eD, eC, det_sum, det_sum] at o4
  have df : d < f := by
    have := pos_of_mul_pos_right (sq _ _ _ o1) (by linarith)
    linarith
  have mb : m < b := by linarith [sq _ _ _ o4]
  have t1 : t < 1 := by
    obtain ⟨κ, κ0, h⟩ := C.u0
    have o := off (F.hU 0) 4 5
    have e : y 4 - y 5 = pt y (-1) 1 0 := by simp only [pt]; module
    rw [e, h] at o
    have := neg_of_mul_neg_right o κ0.le
    linarith
  refine ⟨⟨N.J0, J1, N.c0, N.k0, N.d0, by linarith [N.vB₂], df, N.m0, mb, hh, by linarith [C.bal]⟩, t1⟩

/-! ### Outlines in another numbering -/

private theorem side_down {σ : Fin 7 → Fin 7} (hσ : Function.Injective σ) {u : ℝ³} {a b : Fin 7} (h : Side (fun i => x (σ i)) u a b) :
    Side x u (σ a) (σ b) := by
  obtain ⟨n, h1, h2, h3⟩ := h
  refine ⟨n, h1, h2, fun j ja jb => ?_⟩
  obtain ⟨j, rfl⟩ := (Finite.injective_iff_surjective.1 hσ) j
  exact h3 j (fun h => ja (h ▸ rfl)) (fun h => jb (h ▸ rfl))

private theorem sides_down {σ : Fin 7 → Fin 7} (hσ : Function.Injective σ) {u : ℝ³} {a b c d : Fin 7}
    (h : HasOutline (fun i => x (σ i)) u ![a, b, c, d]) :
    u ≠ 0 ∧ Side x u (σ a) (σ b) ∧ Side x u (σ b) (σ c) ∧ Side x u (σ c) (σ d) ∧ Side x u (σ d) (σ a) :=
  ⟨h.1, side_down hσ (h.2 0), side_down hσ (h.2 1), side_down hσ (h.2 2), side_down hσ (h.2 3)⟩

/-! ### The reversed chart -/

/-- The reversed numbering. -/
private def rv : Fin 7 → Fin 7 := fun i => τ (ν (ς (ς i)))

private theorem rv_inj : Function.Injective rv := τ_inj.comp (ν_inj.comp (ς_inj.comp ς_inj))

private theorem rv_five (F : Five y U V) : Five (fun i => y (rv i)) (fun i => V (1 - (i + 1 + 1))) (fun i => U (1 - (i + 1 + 1))) :=
  F.swap.flip.rot.rot

/-- In the reversed numbering the chart has these numbers. Why: a change of the basis. -/
private theorem rv_eqs (C : Ch y U V J c k d f b m t G H s H₁ r₁ G₄ H₄) {Δ : ℝ} (hΔ : Δ = b * f - d * m) (Δ0 : Δ ≠ 0) :
    y (rv 0) - y (rv 3) = pt (fun i => y (rv i)) (1 - J) ((c * m + b * (J + k - 1)) / Δ)
      (((f - m) * (c + J * b) - (b - d) * (k + J - 1 - J * m)) / Δ) ∧
    y (rv 1) - y (rv 3) = pt (fun i => y (rv i)) 1 (-((b - m) / Δ)) (((b - d) + (f - m)) / Δ) ∧
    y (rv 2) - y (rv 3) = pt (fun i => y (rv i)) 1 (-(b / Δ)) ((b - d) / Δ) := by
  have hC : y 2 - y 3 = pt y 1 (-b) m := by rw [← C.hC, one_smul]
  have co : ∀ α β γ : ℝ, pt (fun i => y (rv i)) α β γ =
      pt y (-α) (α * b + β * (b - d) + γ * b) (α * (1 - m) + β * (f - m) - γ * m) := fun α β γ => by
    have e6 : y 6 - y 2 = pt y (-1) b (1 - m) := by
      rw [← sub_sub_sub_cancel_right (y 6) (y 2) (y 3), hC]; simp only [pt]; module
    have e1 : y 1 - y 2 = pt y 0 (b - d) (f - m) := by
      rw [← sub_sub_sub_cancel_right (y 1) (y 2) (y 3), hC, C.hB]; simp only [pt]; module
    have e5 : y 5 - y 2 = pt y 0 b (-m) := by
      rw [← sub_sub_sub_cancel_right (y 5) (y 2) (y 3), hC]; simp only [pt]; module
    change α • (y 6 - y 2) + β • (y 1 - y 2) + γ • (y 5 - y 2) = _
    rw [e6, e1, e5]; simp only [pt]; module
  refine ⟨?_, ?_, ?_⟩
  · change y 0 - y 2 = _
    rw [co, ← sub_sub_sub_cancel_right (y 0) (y 2) (y 3), hC, C.hA]
    have q1 : J - 1 = -(1 - J) := by ring
    have q2 : c + b = (1 - J) * b + (c * m + b * (J + k - 1)) / Δ * (b - d) +
        ((f - m) * (c + J * b) - (b - d) * (k + J - 1 - J * m)) / Δ * b := by field_simp; rw [hΔ]; ring
    have q3 : k - m = (1 - J) * (1 - m) + (c * m + b * (J + k - 1)) / Δ * (f - m) -
        ((f - m) * (c + J * b) - (b - d) * (k + J - 1 - J * m)) / Δ * m := by field_simp; rw [hΔ]; ring
    rw [← q1, ← q2, ← q3]; simp only [pt]; module
  · change y 4 - y 2 = _
    rw [co, ← sub_sub_sub_cancel_right (y 4) (y 2) (y 3), hC]
    have q2 : 1 + b = 1 * b + -((b - m) / Δ) * (b - d) + ((b - d) + (f - m)) / Δ * b := by field_simp; rw [hΔ]; ring
    have q3 : -m = 1 * (1 - m) + -((b - m) / Δ) * (f - m) - ((b - d) + (f - m)) / Δ * m := by field_simp; rw [hΔ]; ring
    rw [← q2, ← q3]; simp only [pt]; module
  · change y 3 - y 2 = _
    rw [co, ← neg_sub (y 2), hC]
    have q2 : b = 1 * b + -(b / Δ) * (b - d) + (b - d) / Δ * b := by field_simp; ring
    have q3 : -m = 1 * (1 - m) + -(b / Δ) * (f - m) - (b - d) / Δ * m := by field_simp; rw [hΔ]; ring
    rw [← q2, ← q3]; simp only [pt]; module

/-- The reversed numbering has a chart with these numbers. -/
private theorem rv_chart (F : Five y U V) (z0 : z < 0) (e : V 3 = z • U 1) (C : Ch y U V J c k d f b m t G H s H₁ r₁ G₄ H₄)
    {Δ : ℝ} (hΔ : Δ = b * f - d * m) (Δ0 : Δ ≠ 0) :
    ∃ t G H s H₁ r₁ G₄ H₄ : ℝ, Ch (fun i => y (rv i)) (fun i => V (1 - (i + 1 + 1))) (fun i => U (1 - (i + 1 + 1)))
      (1 - J) ((c * m + b * (J + k - 1)) / Δ) (((f - m) * (c + J * b) - (b - d) * (k + J - 1 - J * m)) / Δ)
      ((b - m) / Δ) (((b - d) + (f - m)) / Δ) (b / Δ) ((b - d) / Δ) t G H s H₁ r₁ G₄ H₄ := by
  have e' : U 1 = z⁻¹ • V 3 := by rw [e, smul_smul, inv_mul_cancel₀ z0.ne, one_smul]
  obtain ⟨J', c', k', d', f', b', m', t, G, H, s, H₁, r₁, G₄, H₄, C'⟩ :=
    exists_chart (rv_five F) (inv_lt_zero.2 z0) e'
  obtain ⟨hA, hB, hC⟩ := rv_eqs C hΔ Δ0
  obtain ⟨a1, a2, a3⟩ := unique C' (C'.hA.symm.trans hA)
  obtain ⟨-, b2, b3⟩ := unique C' (C'.hB.symm.trans hB)
  obtain ⟨-, c2, c3⟩ := unique C' (((one_smul ℝ _).symm.trans C'.hC).symm.trans hC)
  have d' := neg_injective b2
  have b' := neg_injective c2
  subst a1 a2 a3 d' b3 b' c3
  exact ⟨t, G, H, s, H₁, r₁, G₄, H₄, C'⟩

/-! ### The test for the vertex `1` -/

/-- With `f > m` and `1 - J - k + J f ≤ 0`, if no view has the outline `0 5 2 6`, then `c ≤ 1 - J b`.
Why: otherwise a view near `(1, -h, r)` with `h = max d ((1 - c) / J)` has the signs of such an outline. -/
private theorem c_le (F : Five y U V) (C : Ch y U V J c k d f b m t G H s H₁ r₁ G₄ H₄) (fm : m < f) (s0 : 1 - J - k + J * f ≤ 0)
    (B : ¬ ∃ u, HasOutline y u ![0, 5, 2, 6]) : c ≤ 1 - J * b := by
  by_contra! hc
  obtain ⟨E, t1⟩ := facts F C
  have N := C.N
  have J0 := E.J0
  have J1 := E.J1
  have f0 := N.f0
  have b0 := N.b0
  have hf : f * G = d * t := by linear_combination N.uB
  have t0 : 0 < t := by
    have h : m * G < b * t := by linarith [N.uC]
    have h' : m * (d * t) < f * (b * t) := by
      rw [← hf]; linarith [mul_lt_mul_of_pos_left h N.f0]
    exact pos_of_mul_pos_left (a := t) (b := b * f - m * d) (by linarith) (sub_pos.2 N.uB₂).le
  have sle : s ≤ 0 := by
    have e : s * (c + J * d) = 1 - J - k + J * f := by linear_combination N.vA - J * N.vB
    exact nonpos_of_mul_nonpos_left (e.trans_le s0) (add_pos N.c0 (mul_pos J0 N.d0))
  have r0 : r₁ < 0 := by
    have e : r₁ * (b - d) = -(f - m) := by linear_combination N.vB₁ - N.vC₁
    exact neg_of_mul_neg_left (e.trans_lt (by linarith)) (sub_pos.2 E.db).le
  obtain ⟨h0, hh0⟩ : ∃ h0, h0 = (1 - c) / J := ⟨_, rfl⟩
  have Jh : J * h0 = 1 - c := by rw [hh0]; field_simp
  have h0b : h0 < b := lt_of_mul_lt_mul_left (by rw [Jh]; linarith) J0.le
  obtain ⟨h, hh⟩ : ∃ h, h = max d h0 := ⟨_, rfl⟩
  have hb : h < b := hh ▸ max_lt E.db h0b
  have dh : d ≤ h := hh ▸ le_max_left _ _
  have h0h : h0 ≤ h := hh ▸ le_max_right _ _
  obtain ⟨r, hr⟩ : ∃ r, r = h - H₄ := ⟨_, rfl⟩
  have H4 : J * H₄ = 1 - c - k := by linear_combination N.vA₄
  have fr : f < r := by
    refine lt_of_mul_lt_mul_left (a := J) ?_ J0.le
    have := mul_le_mul_of_nonneg_left h0h J0.le
    have e : J * r = J * h - (1 - c - k) := by rw [hr, mul_sub, H4]
    linarith
  have U4 : 1 - h + r * G₄ ≤ 0 := by
    have G4 : k * G₄ = 1 - J - c := by linear_combination N.uA₄
    have e : J * k * (1 - h + r * G₄) = (J + c + k - 1) * (J * (h0 - h)) := by
      have : J * k * (1 - h + r * G₄) = J * k * (1 - h) + (J * r) * (k * G₄) := by ring
      have er : J * r = J * h - (1 - c - k) := by rw [hr, mul_sub, H4]
      have e0 : J * (h0 - h) = 1 - c - J * h := by rw [mul_sub, Jh]
      rw [this, er, G4, e0]; ring
    have : J * k * (1 - h + r * G₄) ≤ 0 := by
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos E.h.le (mul_nonpos_of_nonneg_of_nonpos J0.le (sub_nonpos.2 h0h))
    exact nonpos_of_mul_nonpos_right this (mul_pos J0 N.k0)
  have U0 : 0 < 1 - h * t + r * G := by
    rcases max_cases d h0 with ⟨e, -⟩ | ⟨e, -⟩
    · have hd : h = d := hh.trans e
      have q : f * (1 - d * t + r * G) = f + d * t * (r - f) := by linear_combination r * hf
      have : 0 < f * (1 - d * t + r * G) := by
        rw [q]; linarith [mul_pos (mul_pos N.d0 t0) (sub_pos.2 fr)]
      rw [hd]; exact pos_of_mul_pos_right this f0.le
    · have hd : h = h0 := hh.trans e
      have q : J * (1 - h0 * t + r * G) = 1 - t := by
        have er : J * r = J * h0 - (1 - c - k) := by rw [hr, hd, mul_sub, H4]
        have : J * (1 - h0 * t + r * G) = J - (J * h0) * t + (J * r) * G := by ring
        rw [this, er, Jh]; linear_combination N.uA
      have : 0 < J * (1 - h0 * t + r * G) := by rw [q]; linarith
      rw [hd]; exact pos_of_mul_pos_right this J0.le
  have V0 : 0 < H - h * s + r := by
    have e : H - h * s + r = (r - f) + 1 + -s * (h - d) := by linear_combination N.vB
    have := mul_nonneg (neg_nonneg.2 sle) (sub_nonneg.2 dh)
    linarith
  have V1 : 0 < H₁ - h * r₁ + r := by
    have e : H₁ - h * r₁ + r = (r - f) + 1 + -r₁ * (h - d) := by linear_combination N.vB₁
    have := mul_nonneg (neg_nonneg.2 r0.le) (sub_nonneg.2 dh)
    linarith
  have U2 : m * h - b * r < 0 := by
    have := mul_lt_mul_of_pos_left hb N.m0
    have := mul_lt_mul_of_pos_left (fm.trans fr) b0
    linarith
  -- push the view off the two walls
  have ev : ∀ {g : ℝ → ℝ}, Continuous g → 0 < g 0 → ∀ᶠ e in 𝓝 (0 : ℝ), 0 < g e := fun hg h =>
    hg.continuousAt.eventually_const_lt h
  have all : ∀ᶠ e in 𝓝 (0 : ℝ),
      0 < 1 - (h + 2 * e) * t + (r + e) * G ∧ 0 < H - (h + 2 * e) * s + (r + e) ∧ 0 < H₁ - (h + 2 * e) * r₁ + (r + e) ∧
      0 < -(m * (h + 2 * e) - b * (r + e)) ∧ 0 < b - (h + 2 * e) := by
    refine (ev (by fun_prop) ?_).and ((ev (by fun_prop) ?_).and ((ev (by fun_prop) ?_).and
      ((ev (by fun_prop) ?_).and (ev (by fun_prop) ?_)))) <;> simp only [mul_zero, add_zero] <;> linarith
  obtain ⟨e, ⟨p0, q0, q1, p2, q2⟩, e0⟩ := ((all.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have e0 : 0 < e := e0
  have p4 : 1 - (h + 2 * e) + (r + e) * G₄ < 0 := by
    have := mul_pos e0 (show 0 < 2 - G₄ by linarith [N.G₄1])
    linarith
  have q4 : H₄ - (h + 2 * e) + (r + e) < 0 := by linarith
  obtain ⟨w, hw⟩ : ∃ w, w = pt y (-1) (h + 2 * e) (-(r + e)) := ⟨_, rfl⟩
  have o : (1 : ℝ) • w = pt y (-1) (h + 2 * e) (-(r + e)) := by rw [one_smul, hw]
  have S : Strict U V 0 1 4 2 w :=
    ⟨(C.u0.neg one_pos o).2 (by linarith), (C.v0.neg one_pos o).2 (by linarith), (C.u1.neg one_pos o).2 (by linarith),
      (C.v1.neg one_pos o).2 (by linarith), (C.u4.pos one_pos o).2 (by linarith), (C.v4.pos one_pos o).2 (by linarith),
      (C.u2.pos one_pos o).2 (by linarith), (C.v2.pos one_pos o).2 (by linarith)⟩
  have hs : (fun i => y (ς (ς (ς (ς i))))) = fun i => y (![4, 0, 1, 2, 3, 5, 6] i) := by
    funext i; congr 1; revert i; decide
  have W := F.rot.rot.rot.rot.bal
  have S' : Strict (fun i => U (i + 1 + 1 + 1 + 1)) (fun i => V (i + 1 + 1 + 1 + 1)) 1 2 0 3 w :=
    ⟨S.ui, S.vi, S.uj, S.vj, S.uk, S.vk, S.ul, S.vl⟩
  have o := outline_2 W S'
  rw [hs] at o
  have o := sides_down (σ := ![4, 0, 1, 2, 3, 5, 6]) (by decide) o
  exact B ⟨w, Minimality.QuadOutline.outline4 o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2⟩

/-! ### The theorems on two parallel faces, in the chart -/

/-- `1 - J - k + J f > 0`. -/
private theorem loc_pos (F : Five y U V) (C : Ch y U V J c k d f b m t G H s H₁ r₁ G₄ H₄) (fm : m < f) (s0 : J + k < 1 + J * f) : Loc y := by
  obtain ⟨E, -⟩ := facts F C
  exact bipyramidWithParallelFacesIsLocallyRupert y U V J c k d f b m
    (rename (F.hU 0) id (by decide)) (rename (F.hU 1) id (by decide)) (rename (F.hU 2) id (by decide)) (rename (F.hU 3) id (by decide))
    (rename (F.hU 4) id (by decide)) (rename (F.hV 0) id (by decide)) (rename (F.hV 1) id (by decide)) (rename (F.hV 2) id (by decide))
    (rename (F.hV 3) id (by decide)) (rename (F.hV 4) id (by decide)) C.hA
    (C.hB.trans (by simp only [pt]; module)) (((one_smul ℝ _).symm.trans C.hC).trans (by simp only [pt]; module))
    E.c0 E.d0 E.db E.df E.mb fm s0

/-- `1 - J - k + J f = 0` with far apart faces. -/
private theorem loc_far (F : Five y U V) (C : Ch y U V J c k d f b m t G H s H₁ r₁ G₄ H₄) (fm : m < f) (far : 1 + d * m / b < f)
    (s0 : J + k ≤ 1 + J * f) : Loc y := by
  obtain ⟨E, -⟩ := facts F C
  exact bipyramidWithTwoFarParallelFacesIsLocallyRupert y U V J c k d f b m
    (rename (F.hU 0) id (by decide)) (rename (F.hU 1) id (by decide)) (rename (F.hU 2) id (by decide)) (rename (F.hU 3) id (by decide))
    (rename (F.hU 4) id (by decide)) (rename (F.hV 0) id (by decide)) (rename (F.hV 1) id (by decide)) (rename (F.hV 2) id (by decide))
    (rename (F.hV 3) id (by decide)) (rename (F.hV 4) id (by decide)) C.hA
    (C.hB.trans (by simp only [pt]; module)) (((one_smul ℝ _).symm.trans C.hC).trans (by simp only [pt]; module))
    E.c0 E.d0 E.db E.df fm far s0

/-! ### The reversal, in numbers -/

private theorem delta_pos (E : Facts J c k d f b m) (fm : m < f) : 0 < b * f - d * m := by
  have := mul_lt_mul_of_pos_right E.db E.m0
  have := mul_lt_mul_of_pos_left fm (E.d0.trans E.db)
  linarith

private theorem rv_fm (fm : m < f) {Δ : ℝ} (Δ0 : 0 < Δ) : (b - d) / Δ < ((b - d) + (f - m)) / Δ :=
  div_lt_div_of_pos_right (by linarith) Δ0

/-- The sign of `1 - J - k + J f` after the reversal. -/
private theorem rv_s {Δ : ℝ} (hΔ : Δ = b * f - d * m) (Δ0 : Δ ≠ 0) :
    1 - (1 - J) - ((f - m) * (c + J * b) - (b - d) * (k + J - 1 - J * m)) / Δ + (1 - J) * (((b - d) + (f - m)) / Δ)
      = ((b - d) * k + (1 - J - c) * (f - m)) / Δ := by
  field_simp; rw [hΔ]; ring

/-- The reversal twice gives back the sign. -/
private theorem rv_rv_s {Δ : ℝ} (hΔ : Δ = b * f - d * m) (Δ0 : Δ ≠ 0) :
    (b / Δ - (b - m) / Δ) * (((f - m) * (c + J * b) - (b - d) * (k + J - 1 - J * m)) / Δ) +
      (1 - (1 - J) - (c * m + b * (J + k - 1)) / Δ) * (((b - d) + (f - m)) / Δ - (b - d) / Δ)
      = (1 - J - k + J * f) / Δ := by
  field_simp; rw [hΔ]; ring

/-- If the vertex `4` has no outline and both signs are not positive, then the faces are far apart. -/
private theorem far_of (F : Five y U V) (z0 : z < 0) (e : V 3 = z • U 1) (C : Ch y U V J c k d f b m t G H s H₁ r₁ G₄ H₄) (fm : m < f)
    (s0 : 1 - J - k + J * f ≤ 0) (s1 : (b - d) * k + (1 - J - c) * (f - m) ≤ 0)
    (B : ¬ ∃ u, HasOutline (fun i => y (rv i)) u ![0, 5, 2, 6]) : 1 + d * m / b < f := by
  obtain ⟨E, -⟩ := facts F C
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = b * f - d * m := ⟨_, rfl⟩
  have Δ0 : 0 < Δ := hΔ ▸ delta_pos E fm
  obtain ⟨t', G', H', s', H₁', r₁', G₄', H₄', C'⟩ := rv_chart F z0 e C hΔ Δ0.ne'
  have h := c_le (rv_five F) C' (rv_fm fm Δ0) (by rw [rv_s hΔ Δ0.ne']; exact div_nonpos_of_nonpos_of_nonneg s1 Δ0.le) B
  have h : c * m + b * (J + k - 1) ≤ Δ - (1 - J) * b := by
    have := mul_le_mul_of_nonneg_right h Δ0.le
    have e1 : (c * m + b * (J + k - 1)) / Δ * Δ = c * m + b * (J + k - 1) := div_mul_cancel₀ _ Δ0.ne'
    have e2 : (1 - (1 - J) * (b / Δ)) * Δ = Δ - (1 - J) * b := by field_simp
    rwa [e1, e2] at this
  have b0 := C.N.b0
  have key : b * k + c * m + d * m ≤ b * f := by rw [hΔ] at h; linarith
  have h1 : (c + d) * m ≤ (1 - J) * (b * (f - 1)) := by
    have := mul_le_mul_of_nonneg_left (show 1 - J + J * f ≤ k by linarith) b0.le
    linarith
  have J1 : 0 < 1 - J := sub_pos.2 E.J1
  have f1 : 0 < b * (f - 1) := by
    have := mul_pos (add_pos E.c0 E.d0) E.m0
    exact pos_of_mul_pos_right (this.trans_le h1) J1.le
  have h2 : d * m < b * (f - 1) := by
    have := mul_pos E.c0 E.m0
    have := mul_pos E.J0 f1
    linarith
  have : d * m / b < f - 1 := by rw [div_lt_iff₀ b0]; linarith
  linarith

/-! ### The reduction in the chart -/

/-- With `f > m` and no outline at the vertex `1`, the narrow case suffices, if `1 - J - k + J f < 0` or the vertex `4` has no
outline either. -/
private theorem loc_chart (F : Five y U V) (z0 : z < 0) (e : V 3 = z • U 1)
    (C : Ch y U V J c k d f b m t G H s H₁ r₁ G₄ H₄) (fm : m < f) (B : ¬ ∃ u, HasOutline y u ![0, 5, 2, 6])
    (E4 : 1 - J - k + J * f < 0 ∨ ¬ ∃ u, HasOutline (fun i => y (rv i)) u ![0, 5, 2, 6]) : Loc y := by
  obtain ⟨E, -⟩ := facts F C
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = b * f - d * m := ⟨_, rfl⟩
  have Δ0 : 0 < Δ := hΔ ▸ delta_pos E fm
  have r := rv_s (J := J) (c := c) (k := k) hΔ Δ0.ne'
  rcases lt_or_ge (J + k) (1 + J * f) with s0 | s0
  · exact loc_pos F C fm s0
  obtain ⟨t', G', H', s', H₁', r₁', G₄', H₄', C'⟩ := rv_chart F z0 e C hΔ Δ0.ne'
  have F' := rv_five F
  have fm' := rv_fm (b := b) (d := d) fm Δ0
  rcases lt_or_ge 0 ((b - d) * k + (1 - J - c) * (f - m)) with s1 | s1
  · refine Loc.of_comp rv_inj (loc_pos F' C' fm' ?_)
    have := div_pos s1 Δ0
    linarith
  have e' : U 1 = z⁻¹ • V 3 := by rw [e, smul_smul, inv_mul_cancel₀ z0.ne, one_smul]
  rcases s1.lt_or_eq with s1 | s1
  swap
  · -- the reversed chart is on its wall
    have h : ¬ ∃ u, HasOutline (fun i => y (rv (rv i))) u ![0, 5, 2, 6] := by
      have q : (fun i => y (rv (rv i))) = y := by funext i; congr 1; revert i; decide
      rwa [q]
    have far := far_of F' (inv_lt_zero.2 z0) e' C' fm' (by rw [r, s1, zero_div])
      (by rw [rv_rv_s hΔ Δ0.ne']; exact div_nonpos_of_nonpos_of_nonneg (by linarith) Δ0.le) h
    refine Loc.of_comp rv_inj (loc_far F' C' fm' far ?_)
    rw [s1, zero_div] at r
    linarith
  rcases s0.lt_or_eq with s0 | s0
  swap
  · have B4 := E4.resolve_left (by linarith)
    exact loc_far F C fm (far_of F z0 e C fm (by linarith) s1.le B4) s0.ge
  exact NarrowParallelFaces.narrow_case y U V J c k d f b m
    (rename (F.hU 0) id (by decide)) (rename (F.hU 1) id (by decide)) (rename (F.hU 2) id (by decide)) (rename (F.hU 3) id (by decide))
    (rename (F.hU 4) id (by decide)) (rename (F.hV 0) id (by decide)) (rename (F.hV 1) id (by decide)) (rename (F.hV 2) id (by decide))
    (rename (F.hV 3) id (by decide)) (rename (F.hV 4) id (by decide)) C.hA
    (C.hB.trans (by simp only [pt]; module)) (((one_smul ℝ _).symm.trans C.hC).trans (by simp only [pt]; module))
    (by
      have o := F.o1 3
      change 0 < det3 (y 5 - y 3) (y 6 - y 3) (y 4 - y 3) * det3 (y 5 - y 3) (y 6 - y 3) (y 0 - y 3) at o
      have q : det3 (y 5 - y 3) (y 4 - y 3) (y 6 - y 3) = -det3 (y 5 - y 3) (y 6 - y 3) (y 4 - y 3) := by
        simp only [det3]; ring
      rw [q]; exact neg_ne_zero.2 (left_ne_zero_of_mul o.ne'))
    E.J0 E.J1 E.c0 E.k0 E.d0 E.db E.df E.m0 E.mb fm (by linarith) s1 B

/-! ### The three pairs of parallel faces -/

/-- If the face `016` is hidden along `4 - 3`, then `1 - J - k + J f < 0` and `m < f`, and the narrow case applies. -/
private theorem loc_sign (F : Five y U V) (z0 : z < 0) (e : V 3 = z • U 1) (B : ¬ ∃ u, HasOutline y u ![0, 5, 2, 6])
    (w : ⟪V 0, y 4 - y 3⟫ < 0) : Loc y := by
  obtain ⟨J, c, k, d, f, b, m, t, G, H, s, H₁, r₁, G₄, H₄, C⟩ := exists_chart F z0 e
  have N := C.N
  have J0 := N.J0
  have s0 : s < 0 := by
    have e4 : (1 : ℝ) • (y 4 - y 3) = pt y 0 1 0 := by simp only [pt]; module
    have := (C.v0.neg one_pos e4).1 w
    linarith
  have s1 : 1 - J - k + J * f < 0 := by
    have e : s * (c + J * d) = 1 - J - k + J * f := by linear_combination N.vA - J * N.vB
    exact e ▸ mul_neg_of_neg_of_pos s0 (add_pos N.c0 (mul_pos J0 N.d0))
  have db : d < b := by linarith [N.vB₂]
  have fm : m < f := by
    have := mul_neg_of_pos_of_neg (sub_pos.2 db) s0
    have e : (b - d) * s = -(H - b * s + m - 1) - (f - m) := by linear_combination N.vB
    linarith [N.vC]
  exact loc_chart F z0 e C fm B (.inl s1)

/-- Parallel faces `125` and `346` in the third numbering: the sides of the plane of `3`, `0`, `1` give `f > m`. -/
private theorem loc_sides (F : Five y U V) (z0 : z < 0) (e : V 3 = z • U 1) (B : ¬ ∃ u, HasOutline y u ![0, 5, 2, 6])
    (E4 : ¬ ∃ u, HasOutline (fun i => y (rv i)) u ![0, 5, 2, 6])
    (S : ⟪U 0, y 2 - y 0⟫ * ⟪V 0, y 3 - y 0⟫ < ⟪V 0, y 2 - y 0⟫ * ⟪U 0, y 3 - y 0⟫)
    (S' : ⟪U 4, y 2 - y 0⟫ * ⟪V 4, y 3 - y 0⟫ < ⟪V 4, y 2 - y 0⟫ * ⟪U 4, y 3 - y 0⟫) : Loc y := by
  obtain ⟨J, c, k, d, f, b, m, t, G, H, s, H₁, r₁, G₄, H₄, C⟩ := exists_chart F z0 e
  obtain ⟨E, -⟩ := facts F C
  have N := C.N
  have J0 := E.J0
  have CA : y 2 - y 0 = pt y (1 - J) (-b - c) (m - k) := by
    have h : y 2 - y 3 = pt y 1 (-b) m := by rw [← C.hC, one_smul]
    rw [← sub_sub_sub_cancel_right (y 2) (y 0) (y 3), h, C.hA]; simp only [pt]; module
  have DA : y 3 - y 0 = pt y (-J) (-c) (-k) := by
    rw [← neg_sub (y 0), C.hA]; simp only [pt]; module
  have key : ∀ {n n' : ℝ³} {X Y Z X' Y' Z' : ℝ}, Ev y n X Y Z → Ev y n' X' Y' Z' → J * X + c * Y + k * Z = 1 →
      J * X' + c * Y' + k * Z' = 1 → ⟪n, y 2 - y 0⟫ * ⟪n', y 3 - y 0⟫ < ⟪n', y 2 - y 0⟫ * ⟪n, y 3 - y 0⟫ →
      X' - b * Y' + m * Z' < X - b * Y + m * Z := fun {n n' X Y Z X' Y' Z'} h h' a a' g => by
    obtain ⟨κ, κ0, h⟩ := h
    obtain ⟨κ', κ0', h'⟩ := h'
    rw [CA, DA, h, h, h', h'] at g
    have e1 : -J * X + -c * Y + -k * Z = -1 := by linear_combination -a
    have e2 : -J * X' + -c * Y' + -k * Z' = -1 := by linear_combination -a'
    have e3 : (1 - J) * X + (-b - c) * Y + (m - k) * Z = X - b * Y + m * Z - 1 := by linear_combination -a
    have e4 : (1 - J) * X' + (-b - c) * Y' + (m - k) * Z' = X' - b * Y' + m * Z' - 1 := by linear_combination -a'
    rw [e1, e2, e3, e4] at g
    have g : κ * κ' * ((X' - b * Y' + m * Z') - 1) < κ * κ' * ((X - b * Y + m * Z) - 1) := by linear_combination g
    linarith [lt_of_mul_lt_mul_left g (mul_pos κ0 κ0').le]
  have h0 := key C.u0 C.v0 (by linear_combination N.uA) (by linear_combination N.vA) S
  have h4 := key C.u4 C.v4 (by linear_combination N.uA₄) (by linear_combination N.vA₄) S'
  -- `k > J m`
  have G4 : k * G₄ = 1 - J - c := by linear_combination N.uA₄
  have H4 : J * H₄ = 1 - c - k := by linear_combination N.vA₄
  have km : J * m < k := by
    have h : (1 - G₄) * (J * m) < (1 - G₄) * k := by
      have h' := mul_lt_mul_of_pos_left h4 J0
      have e : (1 - G₄) * k = J * (1 - H₄) := by linear_combination -G4 + H4
      rw [e]; linear_combination h'
    exact lt_of_mul_lt_mul_left h (sub_pos.2 N.G₄1).le
  -- `f > m`
  have fm : m < f := by
    have hf : f * G = d * t := by linear_combination N.uB
    have q : (c + J * d) * ((f - m) + (b - d) * s + (m * G - b * t)) = (1 - G) * ((f - m) * (c + J * d) - (b - d) * (k - J * f)) := by
      have vs : s * (c + J * d) = 1 - J - k + J * f := by linear_combination N.vA - J * N.vB
      linear_combination (b - d) * vs + (-(b - d)) * N.uA + ((c + J * d) + J * (b - d)) * hf
    have h' : 0 < (f - m) + (b - d) * s + (m * G - b * t) := by
      have vH : H = 1 - f + d * s := by linear_combination N.vB
      rw [vH] at h0; linarith
    have cd : 0 < c + J * d := add_pos E.c0 (mul_pos J0 E.d0)
    have p := mul_pos cd h'
    rw [q] at p
    have p := pos_of_mul_pos_right p (sub_pos.2 N.G1).le
    have p' : 0 < (f - m) * (c + J * b) := by
      have := mul_pos (sub_pos.2 E.db) (sub_pos.2 km)
      linarith
    exact sub_pos.1 (pos_of_mul_pos_left p' (add_pos E.c0 (mul_pos J0 N.b0)).le)
  exact loc_chart F z0 e C fm B (.inr E4)

/-- **Two parallel faces with no common vertex.** The vertices are balanced, the vertices `2`, `3`,
`4` have no outline, the plane of `3 0 1` separates the two sides, one of two signs at `3` is strictly wrong, and one of three
pairs of faces is parallel. -/
theorem parallel_faces (F : Five x U V)
    (n2 : ¬ ∃ u, HasOutline x u ![1, 5, 3, 6]) (n3 : ¬ ∃ u, HasOutline x u ![2, 5, 4, 6]) (n4 : ¬ ∃ u, HasOutline x u ![3, 5, 0, 6])
    (S : Sides x U V) (w : 0 < ⟪V 2, x 0 - x 1⟫ ∨ ⟪U 3, x 0 - x 1⟫ < 0)
    (par : ∃ z : ℝ, z < 0 ∧ (V 0 = z • U 3 ∨ U 0 = z • V 2 ∨ U 1 = z • V 4)) : Loc x := by
  obtain ⟨z, z0, par⟩ := par
  have zero : ∀ {n n' : ℝ³} {v : ℝ³}, n = z • n' → ⟪n, v⟫ = 0 → ⟪n', v⟫ = 0 := fun h g => by
    rw [h, real_inner_smul_left] at g
    exact (mul_eq_zero.1 g).resolve_left z0.ne
  have neg : ∀ (n : ℝ³) (a b : Fin 7), ⟪n, x a - x b⟫ = -⟪n, x b - x a⟫ := fun n a b => by rw [← inner_neg_right, neg_sub]
  rcases par with par | par | par
  · -- `016` and `345`
    let σ : Fin 7 → Fin 7 := fun i => ς (ς i)
    have hσ : Function.Injective σ := ς_inj.comp ς_inj
    have G : Five (fun i => x (σ i)) (fun i => U (i + 1 + 1)) (fun i => V (i + 1 + 1)) := F.rot.rot
    refine Loc.of_comp hσ (loc_sign (z := z) G z0 par ?_ ?_)
    · rintro ⟨u, h⟩
      have o := sides_down (σ := σ) hσ h
      exact n3 ⟨u, Minimality.QuadOutline.outline4 o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2⟩
    · have q : ⟪U 3, x 0 - x 1⟫ = 0 := zero par (on (F.hV 0) 0 1)
      rcases w with w | w
      · change ⟪V 2, x 1 - x 0⟫ < 0
        rw [neg]; linarith
      · exact absurd q w.ne
  · -- `015` and `236`
    let σ : Fin 7 → Fin 7 := fun i => τ (ν (ς (ς (ς i))))
    have hσ : Function.Injective σ := τ_inj.comp (ν_inj.comp (ς_inj.comp (ς_inj.comp ς_inj)))
    have G : Five (fun i => x (σ i)) (fun i => V (1 - (i + 1 + 1 + 1))) (fun i => U (1 - (i + 1 + 1 + 1))) := F.swap.flip.rot.rot.rot
    refine Loc.of_comp hσ (loc_sign (z := z) G z0 par ?_ ?_)
    · rintro ⟨u, h⟩
      have o := sides_down (σ := σ) hσ h
      exact n3 ⟨u, Minimality.QuadOutline.outline4 o.1 o.2.2.2.1 o.2.2.2.2 o.2.1 o.2.2.1⟩
    · have q : ⟪V 2, x 1 - x 0⟫ = 0 := zero par (on (F.hU 0) 1 0)
      rcases w with w | w
      · rw [neg] at w; linarith
      · change ⟪U 3, x 0 - x 1⟫ < 0
        exact w
  · -- `125` and `046`
    let σ : Fin 7 → Fin 7 := fun i => τ (ς (ς (ς i)))
    have hσ : Function.Injective σ := τ_inj.comp (ς_inj.comp (ς_inj.comp ς_inj))
    have G : Five (fun i => x (σ i)) (fun i => V (i + 1 + 1 + 1)) (fun i => U (i + 1 + 1 + 1)) := F.swap.rot.rot.rot
    refine Loc.of_comp hσ (loc_sides (z := z) G z0 par ?_ ?_ S.1 S.2)
    · rintro ⟨u, h⟩
      have o := sides_down (σ := σ) hσ h
      exact n4 ⟨u, Minimality.QuadOutline.outline4 o.1 o.2.2.2.2.symm o.2.2.2.1.symm o.2.2.1.symm o.2.1.symm⟩
    · rintro ⟨u, h⟩
      have o := sides_down (σ := fun i => σ (rv i)) (hσ.comp rv_inj) h
      exact n2 ⟨u, Minimality.QuadOutline.outline4 o.1 o.2.2.1.symm o.2.1.symm o.2.2.2.2.symm o.2.2.2.1.symm⟩

/-- info: 'MinimalityExtra.ParallelFacesReduction.parallel_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms parallel_faces

end MinimalityExtra.ParallelFacesReduction
