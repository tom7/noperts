module

public import Minimality.Type24OffOB1Spine6

/-!
# Type 24 off-`OB1`: the X2 side of B1T / C1T by one face-chord view (job B1TX2)

nopert229 notes/B1TX2-SPEC.md, sections 3-4.  View `B1TX2-FC7`: facet 236 at the slide
`u_mu = (x6 - x2) + mu (x3 - x6)`, `mu → 0+`, rim `6 3 5 0 1`, chord `6 → 3`, vertex 2 on the chord, vertex 4 hidden.
* derived letters `b1tx2_H3c`, `b1tx2_z35`, `b1tx2_z50`, `b1tx2_f50`, `b1tx2_mid`, `b1tx2_facets`;
* `B1TX2Let` (Z1 = vertex 1 not a local depth maximum along `x6 - x2`, still SAMPLED, and special-position letters);
* `b1tx2_faceChordView`, `B1TX2Cut`, `b1tx2Cut_of_hole` (both `F` and `Sym.sym24 F`).
-/

@[expose] public section


/-! B1TX2 (job B1TX2-LEAN): the X2 side of spine B1T by one face chord view on facet 236. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter Topology Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT
  Minimality.T24.Q45 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- The slide view `u_mu = (x6 - x2) + mu (x3 - x6)`. -/
noncomputable def b1tx2U (x : Fin 7 → ℝ³) (μ : ℝ) : ℝ³ := (x 6 - x 2) + μ • (x 3 - x 6)

theorem b1tx2_inner (x : Fin 7 → ℝ³) (μ : ℝ) (w : ℝ³) :
    ⟪w, b1tx2U x μ⟫ = ⟪w, x 6 - x 2⟫ + μ * ⟪w, x 3 - x 6⟫ := by
  unfold b1tx2U; rw [inner_add_right, real_inner_smul_right]

/-- `H3 > c` (cone at vertex 4; no `X6`/`X2` needed, no `hd`). -/
theorem b1tx2_H3c (F : S0xFac 9 s0x_S24 x) (hnH : ¬ HlexB1 x) (hT : Q45TieLocusB1 x) :
    ⟪x 4 - x 0, x 5 - x 0⟫ < ⟪x 3 - x 0, x 5 - x 0⟫ := by
  have hc := sp4_c_pos F hnH
  have hx6 := (sp4_x6x4 hnH hT).1
  have hT1 := hT.1
  have f8_0 := F.neg 8 0 (by decide)
  have f8_2 := F.neg 8 2 (by decide)
  have f4_3 := F.neg 4 3 (by decide)
  have f4_2 := F.neg 4 2 (by decide)
  have hI : ∀ a b : Fin 7, ⟪x a - x b, x 5 - x 0⟫ = ⟪x a, x 5 - x 0⟫ - ⟪x b, x 5 - x 0⟫ :=
    fun a b => inner_sub_left _ _ _
  have d2 := sp5_dec4 F 2
  have dh := congrArg (fun v => ⟪v, x 5 - x 0⟫) d2
  simp only [inner_add_left, real_inner_smul_left, hI] at dh
  have hx6' : ⟪x 6, x 5 - x 0⟫ = ⟪x 4, x 5 - x 0⟫ := by
    have := hI 6 4; rw [hx6] at this; linarith
  have hcI : ⟪x 4 - x 0, x 5 - x 0⟫ = ⟪x 4, x 5 - x 0⟫ - ⟪x 0, x 5 - x 0⟫ := hI 4 0
  have hHI : ⟪x 3 - x 0, x 5 - x 0⟫ = ⟪x 3, x 5 - x 0⟫ - ⟪x 0, x 5 - x 0⟫ := hI 3 0
  set al := F.f 8 (x 2) / F.f 8 (x 0) with hal
  set ga := F.f 4 (x 2) / F.f 4 (x 3) with hga
  have pal : 0 < al := div_pos_of_neg_of_neg f8_2 f8_0
  have pga : 0 < ga := div_pos_of_neg_of_neg f4_2 f4_3
  set c := ⟪x 4 - x 0, x 5 - x 0⟫ with hcdef
  set H := ⟪x 3 - x 0, x 5 - x 0⟫ with hHdef
  have E2 : ga * (H - c) = al * c := by
    have h2 : ⟪x 2, x 5 - x 0⟫ = ⟪x 4, x 5 - x 0⟫ := hT1
    have h6 := hx6'
    have h0 : ⟪x 0, x 5 - x 0⟫ = ⟪x 4, x 5 - x 0⟫ - c := by linarith
    have h3 : ⟪x 3, x 5 - x 0⟫ = H + ⟪x 4, x 5 - x 0⟫ - c := by linarith
    rw [h2, h6, h0, h3] at dh
    linarith
  have : 0 < ga * (H - c) := by rw [E2]; exact mul_pos pal hc
  have := pos_of_mul_pos_right this pga.le
  linarith

/-- The tie gives `<e5, x6 - x2> = 0`. -/
theorem b1tx2_e5 (hT : Q45TieLocusB1 x) : ⟪x 5 - x 0, x 6 - x 2⟫ = 0 := by
  rw [real_inner_comm, inner_sub_left]; linarith [hT.1, hT.2]

/-- `z3 - z5` at `u0`. -/
theorem b1tx2_z35 {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hT : Q45TieLocusB1 x) :
    ⟪x 3 - x 5, x 6 - x 2⟫ = -s * ⟪x 2 - x 6, x 4 - x 0⟫ := by
  have h35 : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    have : x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
    rw [this, hd]; module
  have h26 : x 6 - x 2 = -(x 2 - x 6) := by abel
  rw [h35, inner_add_left, real_inner_smul_left, real_inner_smul_left, b1tx2_e5 hT, h26,
    inner_neg_right, real_inner_comm]
  ring

theorem b1tx2_z50 (hT : Q45TieLocusB1 x) (μ : ℝ) :
    ⟪x 5 - x 0, b1tx2U x μ⟫ = μ * (⟪x 3 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫) := by
  rw [b1tx2_inner, b1tx2_e5 hT]
  have h1 : ⟪x 5 - x 0, x 3 - x 6⟫ = ⟪x 3 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [real_inner_comm, inner_sub_left, inner_sub_left, inner_sub_left]
    linarith [hT.1, hT.2]
  rw [h1]; ring

theorem b1tx2_f50 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) :
    F.f 7 (x 0) < F.f 7 (x 5) := by
  have hs := sp4_s_pos F hd
  have ht := sp4_t_pos F hd
  have h := congrArg (fun v => ⟪F.N 7, v⟫) hd
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub, F.zero 7 3 (by decide)] at h
  have a0 := F.neg 7 0 (by decide)
  have b4 := F.neg 7 4 (by decide)
  have : 0 < t * (F.f 7 (x 5) - F.f 7 (x 0)) := by nlinarith
  exact sub_pos.mp (pos_of_mul_pos_right this ht.le)

theorem b1tx2_mid (μ : ℝ) : x 2 = x 6 + μ • (x 3 - x 6) + (-1 : ℝ) • b1tx2U x μ := by
  unfold b1tx2U; module

theorem b1tx2_facets (F : S0xFac 9 s0x_S24 x) (hX2 : F.f 3 (x 2) < F.f 3 (x 6)) :
    ⟪F.N 0, x 6 - x 2⟫ < 0 ∧ 0 < ⟪F.N 1, x 6 - x 2⟫ ∧ ⟪F.N 2, x 6 - x 2⟫ < 0 ∧
    0 < ⟪F.N 3, x 6 - x 2⟫ ∧ 0 < ⟪F.N 4, x 6 - x 2⟫ ∧ ⟪F.N 5, x 6 - x 2⟫ = 0 ∧
    ⟪F.N 5, x 3 - x 6⟫ < 0 ∧ ⟪F.N 6, x 6 - x 2⟫ < 0 ∧ ⟪F.N 7, x 6 - x 2⟫ = 0 ∧
    ⟪F.N 7, x 3 - x 6⟫ = 0 ∧ 0 < ⟪F.N 8, x 6 - x 2⟫ := by
  simp only [F.inner_sub]
  have a0 := F.neg 0 6 (by decide)
  have a1 := F.neg 1 2 (by decide)
  have a2 := F.neg 2 6 (by decide)
  have a4 := F.neg 4 2 (by decide)
  have a5 := F.neg 5 3 (by decide)
  have a6 := F.neg 6 6 (by decide)
  have a8 := F.neg 8 2 (by decide)
  have z0 := F.zero 0 2 (by decide)
  have z1 := F.zero 1 6 (by decide)
  have z2 := F.zero 2 2 (by decide)
  have z4 := F.zero 4 6 (by decide)
  have z5a := F.zero 5 6 (by decide)
  have z5b := F.zero 5 2 (by decide)
  have z6 := F.zero 6 2 (by decide)
  have z7a := F.zero 7 6 (by decide)
  have z7b := F.zero 7 2 (by decide)
  have z7c := F.zero 7 3 (by decide)
  have z8 := F.zero 8 6 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The letters left open by the derivation.  `Z1` (first conjunct) is SAMPLED only; the rest are
special-position letters. -/
def B1TX2Let {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  (⟪x 1 - x 0, x 6 - x 2⟫ < 0 ∨ ⟪x 1 - x 6, x 6 - x 2⟫ < 0) ∧
  ⟪x 1 - x 0, x 6 - x 2⟫ ≠ 0 ∧ ⟪x 1 - x 3, x 6 - x 2⟫ ≠ 0 ∧ ⟪x 1 - x 6, x 6 - x 2⟫ ≠ 0 ∧
  ⟪x 6 - x 3, x 6 - x 2⟫ ≠ 0 ∧ ⟪x 6 - x 0, x 6 - x 2⟫ ≠ 0 ∧ ⟪x 2 - x 6, x 4 - x 0⟫ ≠ 0 ∧
  F.f 7 (x 0) ≠ F.f 7 (x 1) ∧
  (∀ w ∈ ({0, 1} : Finset (Fin 7)),
    (∀ m ∈ ({0, 1, 5} : Finset (Fin 7)), m ≠ w → F.f 7 (x w) < F.f 7 (x m)) →
      ⟪F.N 7, cross (x 3 - x 6) (x w - x 6)⟫ ≠ 0 ∨ ⟪x w - x 6, x 3 - x 6⟫ < 0 ∨
        ⟪x w - x 3, x 6 - x 3⟫ < 0)

/-! ### Eventual signs -/

theorem b1tx2_ev_neg {A B : ℝ} (h : A < 0) : ∀ᶠ μ in 𝓝[>] (0 : ℝ), A + μ * B < 0 := by
  filter_upwards [eventually_pos_affine (A := -A) (B := -B) (Or.inl (by linarith))] with μ hμ
  linarith

theorem b1tx2_ev_pos {A B : ℝ} (h : 0 < A) : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < A + μ * B :=
  eventually_pos_affine (Or.inl h)

theorem b1tx2_ev_pair (x : Fin 7 → ℝ³) (a b : Fin 7) (h : ⟪x a - x b, x 6 - x 2⟫ ≠ 0) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ),
      (⟪x a - x b, x 6 - x 2⟫ < 0 → ⟪x a, b1tx2U x μ⟫ < ⟪x b, b1tx2U x μ⟫) ∧
      (0 < ⟪x a - x b, x 6 - x 2⟫ → ⟪x b, b1tx2U x μ⟫ < ⟪x a, b1tx2U x μ⟫) := by
  have e : ∀ μ : ℝ, ⟪x a, b1tx2U x μ⟫ - ⟪x b, b1tx2U x μ⟫ =
      ⟪x a - x b, x 6 - x 2⟫ + μ * ⟪x a - x b, x 3 - x 6⟫ := fun μ => by
    rw [← inner_sub_left, b1tx2_inner]
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [b1tx2_ev_neg (B := ⟪x a - x b, x 3 - x 6⟫) h] with μ hμ
    exact ⟨fun _ => by linarith [e μ], fun h' => absurd h' (by linarith)⟩
  · filter_upwards [b1tx2_ev_pos (B := ⟪x a - x b, x 3 - x 6⟫) h] with μ hμ
    exact ⟨fun h' => absurd h' (by linarith), fun _ => by linarith [e μ]⟩

/-- Strict unimodality of the rim `6 3 5 0 1` from `z0 < z5 < z3`, `Z1` and the adjacent/`1`-ties. -/
theorem b1tx2_su5 (z : ZMod 5 → ℝ) (hdc : z 3 < z 2) (hcb : z 2 < z 1) (hab : z 0 ≠ z 1)
    (hae : z 0 ≠ z 4) (hde : z 3 ≠ z 4) (hZ : z 4 < z 3 ∨ z 4 < z 0) : StrictUnimodal z := by
  have c5 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  have e00 : (0 : ZMod 5) - 1 = 4 := by decide
  have e10 : (1 : ZMod 5) - 1 = 0 := by decide
  have e20 : (2 : ZMod 5) - 1 = 1 := by decide
  have e30 : (3 : ZMod 5) - 1 = 2 := by decide
  have e40 : (4 : ZMod 5) - 1 = 3 := by decide
  have f00 : (0 : ZMod 5) + 1 = 1 := by decide
  have f10 : (1 : ZMod 5) + 1 = 2 := by decide
  have f20 : (2 : ZMod 5) + 1 = 3 := by decide
  have f30 : (3 : ZMod 5) + 1 = 4 := by decide
  have f40 : (4 : ZMod 5) + 1 = 0 := by decide
  refine ⟨?_, ?_⟩
  · intro i
    rcases c5 i with rfl | rfl | rfl | rfl | rfl
    · rw [f00]; exact hab
    · rw [f10]; exact hcb.ne'
    · rw [f20]; exact hdc.ne'
    · rw [f30]; exact hde
    · rw [f40]; exact hae.symm
  · have key : ∀ p : ZMod 5, (z (p - 1) < z p ∧ z (p + 1) < z p) →
        (∀ i, i ≠ p → ¬ (z (i - 1) < z i ∧ z (i + 1) < z i)) →
        (univ.filter fun i : ZMod 5 => z (i - 1) < z i ∧ z (i + 1) < z i).card = 1 := by
      intro p hp hoth
      have : (univ.filter fun i : ZMod 5 => z (i - 1) < z i ∧ z (i + 1) < z i) = {p} := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun h => by_contra fun hne => hoth i hne h, fun h => h ▸ hp⟩
      rw [this]; rfl
    by_cases h1 : z 0 < z 1
    · refine key 1 (by rw [e10, f10]; exact ⟨h1, hcb⟩) ?_
      intro i hi
      rcases c5 i with rfl | rfl | rfl | rfl | rfl
      · rw [e00, f00]; exact fun h => absurd h.2 (not_lt.mpr h1.le)
      · exact absurd rfl hi
      · rw [e20, f20]; exact fun h => absurd h.1 (not_lt.mpr hcb.le)
      · rw [e30, f30]; exact fun h => absurd h.1 (not_lt.mpr hdc.le)
      · rw [e40, f40]
        rcases hZ with h | h
        · exact fun h' => absurd h'.1 (not_lt.mpr h.le)
        · exact fun h' => absurd h'.2 (not_lt.mpr h.le)
    · have h1' : z 1 < z 0 := lt_of_le_of_ne (not_lt.mp h1) hab.symm
      rcases lt_or_gt_of_ne hae with h4 | h4
      · refine key 4 (by rw [e40, f40]; exact ⟨by linarith, h4⟩) ?_
        intro i hi
        rcases c5 i with rfl | rfl | rfl | rfl | rfl
        · rw [e00, f00]; exact fun h => absurd h.1 (not_lt.mpr h4.le)
        · rw [e10, f10]; exact fun h => absurd h.1 (not_lt.mpr h1'.le)
        · rw [e20, f20]; exact fun h => absurd h.1 (not_lt.mpr hcb.le)
        · rw [e30, f30]; exact fun h => absurd h.1 (not_lt.mpr hdc.le)
        · exact absurd rfl hi
      · refine key 0 (by rw [e00, f00]; exact ⟨h4, h1'⟩) ?_
        intro i hi
        rcases c5 i with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hi
        · rw [e10, f10]; exact fun h => absurd h.1 (not_lt.mpr h1'.le)
        · rw [e20, f20]; exact fun h => absurd h.1 (not_lt.mpr hcb.le)
        · rw [e30, f30]; exact fun h => absurd h.1 (not_lt.mpr hdc.le)
        · rw [e40, f40]; exact fun h => absurd h.2 (not_lt.mpr h4.le)

/-- Rim `6 3 5 0 1` on facet `236`, chord `6 -> 3`. -/
def b1tx2Rim : ZMod 5 → Fin 7 := ![6, 3, 5, 0, 1]
def b1tx2Tn : ZMod 5 → Fin 9 := ![7, 6, 2, 0, 5]
def b1tx2Tp : ZMod 5 → Fin 9 := ![8, 3, 3, 1, 1]
def b1tx2Sp : ZMod 5 → Fin 9 := ![1, 8, 6, 2, 0]

set_option synthInstance.maxSize 1024 in
theorem b1tx2_cert : Minimality.T24.Mer.RimCert 7 b1tx2Rim 0 b1tx2Tn b1tx2Tp b1tx2Sp := by decide

set_option maxHeartbeats 1000000 in
/-- **B1TX2: the `X2` side of `B1T` closes by one face chord view on facet `236`.** -/
theorem b1tx2_faceChordView (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) (hnH : ¬ HlexB1 x)
    (hT : Q45TieLocusB1 x) (hX2 : F.f 3 (x 2) < F.f 3 (x 6)) (hL : B1TX2Let F) :
    FaceChordView F 7 := by
  obtain ⟨hZ1, l10, l13, l16, l63, l60, lx2, hf01, hfoot⟩ := hL
  have hs := sp4_s_pos F hd
  have hH3c := b1tx2_H3c F hnH hT
  have hf50 := b1tx2_f50 F hd hs1
  have hz35 := b1tx2_z35 hd hT
  have h5u0 := b1tx2_e5 hT
  obtain ⟨fN0, fN1, fN2, fN3, fN4, fN5, fN5b, fN6, fN7, fN7b, fN8⟩ := b1tx2_facets F hX2
  -- sign of z3 - z5 at u0
  have hx2e4 : ⟪x 2 - x 6, x 4 - x 0⟫ < 0 := by
    refine lt_of_le_of_ne ?_ lx2
    by_contra hcon
    have hcon := not_le.mp hcon
    apply hnH
    refine ⟨2, by simp, 6, by simp, Or.inr ⟨?_, hcon⟩⟩
    rw [inner_sub_left]; linarith [hT.1, hT.2]
  have hA35 : 0 < ⟪x 3 - x 5, x 6 - x 2⟫ := by rw [hz35]; nlinarith
  have l65 : ⟪x 6 - x 5, x 6 - x 2⟫ ≠ 0 := by
    have : x 6 - x 5 = (x 6 - x 0) - (x 5 - x 0) := by abel
    rw [this, inner_sub_left, h5u0, sub_zero]; exact l60
  have l15 : ⟪x 1 - x 5, x 6 - x 2⟫ ≠ 0 := by
    have : x 1 - x 5 = (x 1 - x 0) - (x 5 - x 0) := by abel
    rw [this, inner_sub_left, h5u0, sub_zero]; exact l10
  have hev : ∀ᶠ μ in 𝓝[>] (0 : ℝ), μ ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have e35 := b1tx2_ev_pos (B := ⟪x 3 - x 5, x 3 - x 6⟫) hA35
  have eN0 := b1tx2_ev_neg (B := ⟪F.N 0, x 3 - x 6⟫) fN0
  have eN1 := b1tx2_ev_pos (B := ⟪F.N 1, x 3 - x 6⟫) fN1
  have eN2 := b1tx2_ev_neg (B := ⟪F.N 2, x 3 - x 6⟫) fN2
  have eN3 := b1tx2_ev_pos (B := ⟪F.N 3, x 3 - x 6⟫) fN3
  have eN4 := b1tx2_ev_pos (B := ⟪F.N 4, x 3 - x 6⟫) fN4
  have eN6 := b1tx2_ev_neg (B := ⟪F.N 6, x 3 - x 6⟫) fN6
  have eN8 := b1tx2_ev_pos (B := ⟪F.N 8, x 3 - x 6⟫) fN8
  obtain ⟨_, hfin⟩ := (show ∀ᶠ μ in 𝓝[>] (0 : ℝ), FaceChordView F 7 from by
    filter_upwards [hev, b1tx2_ev_pair x 6 3 l63, b1tx2_ev_pair x 6 0 l60, b1tx2_ev_pair x 1 0 l10,
      b1tx2_ev_pair x 1 3 l13, b1tx2_ev_pair x 1 6 l16, b1tx2_ev_pair x 6 5 l65,
      b1tx2_ev_pair x 1 5 l15, e35, eN0, eN1, eN2, eN3, eN4, eN6, eN8] with μ hμ p63 p60 p10 p13 p16
      p65 p15 p35 q0 q1 q2 q3 q4 q6 q8
    obtain ⟨hμ0, hμ1⟩ := hμ
    set u := b1tx2U x μ with hu
    have iN : ∀ (n : ℝ³), ⟪n, u⟫ = ⟪n, x 6 - x 2⟫ + μ * ⟪n, x 3 - x 6⟫ := fun n => b1tx2_inner x μ n
    have hN0 : ⟪F.N 0, u⟫ < 0 := by rw [iN]; exact q0
    have hN1 : 0 < ⟪F.N 1, u⟫ := by rw [iN]; exact q1
    have hN2 : ⟪F.N 2, u⟫ < 0 := by rw [iN]; exact q2
    have hN3 : 0 < ⟪F.N 3, u⟫ := by rw [iN]; exact q3
    have hN4 : 0 < ⟪F.N 4, u⟫ := by rw [iN]; exact q4
    have hN5 : ⟪F.N 5, u⟫ < 0 := by rw [iN, fN5]; nlinarith
    have hN6 : ⟪F.N 6, u⟫ < 0 := by rw [iN]; exact q6
    have hN7 : ⟪F.N 7, u⟫ = 0 := by rw [iN, fN7, fN7b]; ring
    have hN8 : 0 < ⟪F.N 8, u⟫ := by rw [iN]; exact q8
    -- depths
    have hz50 : ⟪x 0, u⟫ < ⟪x 5, u⟫ := by
      have := b1tx2_z50 hT μ
      rw [inner_sub_left] at this
      nlinarith
    have hz35' : ⟪x 5, u⟫ < ⟪x 3, u⟫ := by
      have e : ⟪x 3, u⟫ - ⟪x 5, u⟫ = ⟪x 3 - x 5, x 6 - x 2⟫ + μ * ⟪x 3 - x 5, x 3 - x 6⟫ := by
        rw [← inner_sub_left, iN]
      linarith
    have d63 : ⟪x 3, u⟫ < ⟪x 6, u⟫ ∨ ⟪x 6, u⟫ < ⟪x 3, u⟫ := by
      rcases lt_or_gt_of_ne l63 with h | h
      · exact Or.inr (p63.1 h)
      · exact Or.inl (p63.2 h)
    have d60 : ⟪x 0, u⟫ < ⟪x 6, u⟫ ∨ ⟪x 6, u⟫ < ⟪x 0, u⟫ := by
      rcases lt_or_gt_of_ne l60 with h | h
      · exact Or.inr (p60.1 h)
      · exact Or.inl (p60.2 h)
    have d65 : ⟪x 5, u⟫ < ⟪x 6, u⟫ ∨ ⟪x 6, u⟫ < ⟪x 5, u⟫ := by
      rcases lt_or_gt_of_ne l65 with h | h
      · exact Or.inr (p65.1 h)
      · exact Or.inl (p65.2 h)
    have d10 : ⟪x 0, u⟫ < ⟪x 1, u⟫ ∨ ⟪x 1, u⟫ < ⟪x 0, u⟫ := by
      rcases lt_or_gt_of_ne l10 with h | h
      · exact Or.inr (p10.1 h)
      · exact Or.inl (p10.2 h)
    have d13 : ⟪x 3, u⟫ < ⟪x 1, u⟫ ∨ ⟪x 1, u⟫ < ⟪x 3, u⟫ := by
      rcases lt_or_gt_of_ne l13 with h | h
      · exact Or.inr (p13.1 h)
      · exact Or.inl (p13.2 h)
    have d16 : ⟪x 6, u⟫ < ⟪x 1, u⟫ ∨ ⟪x 1, u⟫ < ⟪x 6, u⟫ := by
      rcases lt_or_gt_of_ne l16 with h | h
      · exact Or.inr (p16.1 h)
      · exact Or.inl (p16.2 h)
    have d15 : ⟪x 5, u⟫ < ⟪x 1, u⟫ ∨ ⟪x 1, u⟫ < ⟪x 5, u⟫ := by
      rcases lt_or_gt_of_ne l15 with h | h
      · exact Or.inr (p15.1 h)
      · exact Or.inl (p15.2 h)
    have hZ : ⟪x 1, u⟫ < ⟪x 0, u⟫ ∨ ⟪x 1, u⟫ < ⟪x 6, u⟫ := hZ1.imp p10.1 p16.1
    have r0 : b1tx2Rim 0 = 6 := rfl
    have r1 : b1tx2Rim 1 = 3 := rfl
    have r2 : b1tx2Rim 2 = 5 := rfl
    have r3 : b1tx2Rim 3 = 0 := rfl
    have r4 : b1tx2Rim 4 = 1 := rfl
    have a01 : (0 : ZMod 5) + 1 = 1 := rfl
    have n63 : ⟪x 6, u⟫ ≠ ⟪x 3, u⟫ := d63.elim (fun h => h.ne') (fun h => h.ne)
    have n60 : ⟪x 6, u⟫ ≠ ⟪x 0, u⟫ := d60.elim (fun h => h.ne') (fun h => h.ne)
    have n65 : ⟪x 6, u⟫ ≠ ⟪x 5, u⟫ := d65.elim (fun h => h.ne') (fun h => h.ne)
    have n10 : ⟪x 1, u⟫ ≠ ⟪x 0, u⟫ := d10.elim (fun h => h.ne') (fun h => h.ne)
    have n13 : ⟪x 1, u⟫ ≠ ⟪x 3, u⟫ := d13.elim (fun h => h.ne') (fun h => h.ne)
    have n16 : ⟪x 1, u⟫ ≠ ⟪x 6, u⟫ := d16.elim (fun h => h.ne') (fun h => h.ne)
    have n15 : ⟪x 1, u⟫ ≠ ⟪x 5, u⟫ := d15.elim (fun h => h.ne') (fun h => h.ne)
    have c5 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    have hinj : Function.Injective fun i : ZMod 5 => ⟪x (b1tx2Rim i), u⟫ := by
      intro i j hij
      simp only at hij
      rcases c5 i with rfl | rfl | rfl | rfl | rfl <;> rcases c5 j with rfl | rfl | rfl | rfl | rfl
      all_goals simp only [r0, r1, r2, r3, r4] at hij
      all_goals first | rfl | (exfalso; linarith) | exact absurd hij n63 | exact absurd hij.symm n63 |
        exact absurd hij n60 | exact absurd hij.symm n60 | exact absurd hij n65 |
        exact absurd hij.symm n65 | exact absurd hij n10 | exact absurd hij.symm n10 |
        exact absurd hij n13 | exact absurd hij.symm n13 | exact absurd hij n16 |
        exact absurd hij.symm n16 | exact absurd hij n15 | exact absurd hij.symm n15
    have hz : UniOrSep (fun i : ZMod 5 => x (b1tx2Rim i)) u := by
      refine Or.inl (b1tx2_su5 _ ?_ ?_ ?_ ?_ ?_ ?_)
      · exact hz50
      · exact hz35'
      · exact n63
      · exact n16.symm
      · exact n10.symm
      · exact hZ
    have hcr : cross u (x (b1tx2Rim (0 + 1)) - x (b1tx2Rim 0)) ≠ 0 := by
      rw [a01, r0, r1]
      exact cross_ne_zero_of_facet_signs F u 1 3 6 3 (by decide) (by decide) (by decide)
        (by decide) (mul_pos hN1 hN3)
    refine faceChordView_of_rimCert_cr (k := 5) (by norm_num) F 7 u b1tx2Rim 0 b1tx2Tn b1tx2Tp
      b1tx2Sp b1tx2_cert hN7 ?_ hcr ?_ hinj hz ?_
    · intro i hi
      rcases c5 i with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hi
      · exact ⟨hN6, hN3⟩
      · exact ⟨hN2, hN3⟩
      · exact ⟨hN0, hN1⟩
      · exact ⟨hN5, hN1⟩
    · intro q hq hqr
      rw [a01, r0, r1]
      fin_cases q <;> first
        | exact absurd hq (by decide)
        | exact absurd rfl (hqr 0)
        | exact absurd rfl (hqr 1)
        | exact ⟨μ, -1, hμ0, hμ1, by norm_num, b1tx2_mid μ⟩
    · rcases lt_or_gt_of_ne hf01 with hf | hf
      · refine ⟨3, by rw [r3]; decide, fun m hm hmT => ?_, ?_⟩
        · fin_cases m <;> first | exact absurd rfl hm | exact absurd hmT (by decide) | exact hf50 | exact hf
        · rw [a01, r0, r1, r3]
          refine hfoot 0 (by simp) (fun m hm hne => ?_)
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact absurd rfl hne
          · exact hf
          · exact hf50
      · refine ⟨4, by rw [r4]; decide, fun m hm hmT => ?_, ?_⟩
        · fin_cases m <;> first | exact absurd rfl hm | exact absurd hmT (by decide) | exact hf.trans hf50 | exact hf
        · rw [a01, r0, r1, r4]
          refine hfoot 1 (by simp) (fun m hm hne => ?_)
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact hf
          · exact absurd rfl hne
          · exact hf.trans hf50).exists
  exact hfin

/-- **`B1TX2Cut`**: the letters `B1TX2Let` fail on `B1T` with `X2`. -/
def B1TX2Cut {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∀ s t : ℝ, x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) → s < 1 → ¬ HlexB1 x → Q45TieLocusB1 x →
    F.f 3 (x 2) < F.f 3 (x 6) → ¬ B1TX2Let F

/-- **On the hole, `B1TX2Cut` holds on both sides** (`C1T` is the `sym24` mirror). -/
theorem b1tx2Cut_of_hole {F : S0xFac 9 s0x_S24 x} (hF : Minimality.T24.Stmt.HoleFull x F) :
    B1TX2Cut F ∧ B1TX2Cut (Sym.sym24 F) := by
  have hA : ¬ Gen.AnyFaceChord F := hF.1.2.2.1
  refine ⟨fun s t hd hs hnH hT hX hL => hA ⟨7, b1tx2_faceChordView F hd hs hnH hT hX hL⟩, ?_⟩
  intro s t hd hs hnH hT hX hL
  exact hA ⟨_, faceChordView_sym F (b1tx2_faceChordView (Sym.sym24 F) hd hs hnH hT hX hL)⟩

end Minimality.T24.OSpec
