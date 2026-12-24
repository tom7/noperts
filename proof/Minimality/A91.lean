module

public import Minimality.A54
public import Minimality.A80
public import Minimality.A79
public import Minimality.A85

@[expose] public section

set_option autoImplicit false

/-!
# A91: sign lemma for affine functions on a convex region of views

`g_nonneg`: let `f`, `g` be affine with `f g >= 0` on an open convex region, both positive at one of its points, and
`g` not a multiple of `f`.  Then `g >= 0` on the region.  `Tp x (X, Y)`: the views `-A + X B + Y C` in the frame at `x1`; inner products with them are
affine in `(X, Y)`.  `Hneg`: the open half plane `f < 0`.  `robUniLex_four`, `robUniLex_five`: depth orders on a
rim that suffice for unimodality, stable under perturbation.
-/

namespace Minimality.A91

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

private theorem key_mid (A B C D : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hne : A * D ≠ B * C) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (A - t * (A + B)) * (C - t * (C + D)) < 0 := by
  have hAB : 0 < A + B := by linarith
  have hCD : 0 < C + D := by linarith
  set tf := A / (A + B) with htf
  set tg := C / (C + D) with htg
  have e1 : tf * (A + B) = A := by rw [htf]; field_simp
  have e2 : tg * (C + D) = C := by rw [htg]; field_simp
  have h1 : 0 < tf := div_pos hA hAB
  have h2 : tg < 1 := by rw [htg, div_lt_one hCD]; linarith
  have h3 : 0 < tg := div_pos hC hCD
  have h4 : tf < 1 := by rw [htf, div_lt_one hAB]; linarith
  have hne' : tf ≠ tg := by
    intro h
    apply hne
    have : A * (C + D) - C * (A + B) = (tf - tg) * ((A + B) * (C + D)) := by
      linear_combination (-(C + D)) * e1 + (A + B) * e2
    rw [h] at this
    linarith only [this]
  refine ⟨(tf + tg) / 2, by linarith only [h1, h3, h2, h4], by linarith only [h1, h3, h2, h4], ?_⟩
  have f1 : A - (tf + tg) / 2 * (A + B) = (A + B) * ((tf - tg) / 2) := by linear_combination (-1) * e1
  have g1 : C - (tf + tg) / 2 * (C + D) = (C + D) * ((tg - tf) / 2) := by linear_combination (-1) * e2
  rw [f1, g1]
  have : 0 < (tf - tg) ^ 2 := by positivity
  nlinarith only [mul_pos hAB hCD, mul_pos (mul_pos hAB hCD) this, hAB, hCD, this]

/-- affine functions on the plane -/
def IsAff (f : ℝ × ℝ → ℝ) : Prop := ∃ a b c : ℝ, ∀ p, f p = a + b * p.1 + c * p.2

theorem IsAff.cont {f : ℝ × ℝ → ℝ} (h : IsAff f) : Continuous f := by
  obtain ⟨a, b, c, hf⟩ := h
  have : f = fun p => a + b * p.1 + c * p.2 := funext hf
  rw [this]; fun_prop

private theorem IsAff.seg {f : ℝ × ℝ → ℝ} (h : IsAff f) (p q : ℝ × ℝ) (t : ℝ) :
    f ((1 - t) • p + t • q) = (1 - t) * f p + t * f q := by
  obtain ⟨a, b, c, hf⟩ := h
  simp only [hf, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- on a nbhd where both are negative, `g r f p0 = g p0 f r` (otherwise a segment to `p0` has opposite signs) -/
private theorem prop_on {Ω : Set (ℝ × ℝ)} (hC : Convex ℝ Ω) {f g : ℝ × ℝ → ℝ} (hf : IsAff f) (hg : IsAff g)
    (hprod : ∀ p ∈ Ω, 0 ≤ f p * g p) {p0 r : ℝ × ℝ} (h0 : p0 ∈ Ω) (hr : r ∈ Ω)
    (hf0 : 0 < f p0) (hg0 : 0 < g p0) (hfr : f r < 0) (hgr : g r < 0) :
    g r * f p0 = g p0 * f r := by
  by_contra hne
  obtain ⟨t, ht0, ht1, hlt⟩ := key_mid (f p0) (-f r) (g p0) (-g r) hf0 (by linarith) hg0 (by linarith)
    (by intro h; apply hne; linarith)
  have hm : (1 - t) • p0 + t • r ∈ Ω := hC h0 hr (by linarith) ht0.le (by ring)
  have := hprod _ hm
  rw [hf.seg, hg.seg] at this
  linarith only [hlt, this]

private theorem aff_zero {f : ℝ × ℝ → ℝ} (hf : IsAff f) {r : ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h0 : f r = 0) (h1 : f (r.1 + δ, r.2) = 0) (h2 : f (r.1, r.2 + δ) = 0) : ∀ q, f q = 0 := by
  obtain ⟨a, b, c, hf⟩ := hf
  rw [hf] at h0 h1 h2
  simp only at h0 h1 h2
  have hb : b = 0 := by
    have : b * δ = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hδ.ne'
  have hc : c = 0 := by
    have : c * δ = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hδ.ne'
  intro q
  rw [hf]; subst hb; subst hc; simp at h0 ⊢; linarith

/-- **sign lemma**: an open convex region where `f g >= 0`, with `f, g > 0` at a point and `g` not a multiple of
`f` (non-coincident zero lines), has `g >= 0` throughout. -/
theorem g_nonneg {Ω : Set (ℝ × ℝ)} (hO : IsOpen Ω) (hC : Convex ℝ Ω) {f g : ℝ × ℝ → ℝ}
    (hf : IsAff f) (hg : IsAff g) (hprod : ∀ p ∈ Ω, 0 ≤ f p * g p) {p0 : ℝ × ℝ} (h0 : p0 ∈ Ω)
    (hf0 : 0 < f p0) (hg0 : 0 < g p0) (hno : ∀ c : ℝ, c ≠ 0 → ∃ q, g q ≠ c * f q) :
    ∀ p ∈ Ω, 0 ≤ g p := by
  intro q hq
  by_contra hgq
  push Not at hgq
  have hfq : f q ≤ 0 := by
    by_contra h; push Not at h; nlinarith [hprod q hq]
  -- push q away from p0 to make f negative
  have hcont : Continuous fun ε : ℝ => q + ε • (q - p0) := by fun_prop
  have hopen : IsOpen ((fun ε : ℝ => q + ε • (q - p0)) ⁻¹' Ω) := hO.preimage hcont
  have hmem0 : (0:ℝ) ∈ (fun ε : ℝ => q + ε • (q - p0)) ⁻¹' Ω := by simpa using hq
  obtain ⟨ε1, hε1, hball⟩ := Metric.isOpen_iff.1 hopen 0 hmem0
  set ε := ε1 / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  have hq' : q + ε • (q - p0) ∈ Ω := by
    apply hball
    simp [Metric.mem_ball, abs_of_pos hε1, hε]; linarith
  set q' := q + ε • (q - p0) with hq'def
  have affq : ∀ k : ℝ × ℝ → ℝ, IsAff k → k q' = (1 + ε) * k q - ε * k p0 := by
    intro k hk
    obtain ⟨a, b, c, hk⟩ := hk
    simp only [hq'def, hk, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_sub, Prod.snd_sub]; ring
  have hfq' : f q' < 0 := by rw [affq f hf]; nlinarith only [hfq, hf0, hεpos, hε1, hε]
  have hgq' : g q' < 0 := by rw [affq g hg]; nlinarith only [hgq, hg0, hεpos, hε1, hε]
  -- open set V
  set V : Set (ℝ × ℝ) := Ω ∩ {r | f r < 0} ∩ {r | g r < 0} with hV
  have hVo : IsOpen V := (hO.inter (isOpen_lt hf.cont continuous_const)).inter (isOpen_lt hg.cont continuous_const)
  have hVm : q' ∈ V := ⟨⟨hq', hfq'⟩, hgq'⟩
  obtain ⟨δ1, hδ1, hb2⟩ := Metric.isOpen_iff.1 hVo q' hVm
  set δ := δ1 / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith only [hδ1]
  have hprop : ∀ r ∈ V, g r * f p0 = g p0 * f r := fun r hr =>
    prop_on hC hf hg hprod h0 hr.1.1 hf0 hg0 hr.1.2 hr.2
  set c := g p0 / f p0 with hc
  have hkey : ∀ r ∈ V, g r = c * f r := by
    intro r hr; rw [hc]; field_simp; linarith only [hprop r hr]
  have mem1 : (q'.1 + δ, q'.2) ∈ V := by
    apply hb2; simp [Metric.mem_ball, Prod.dist_eq, abs_of_pos hδ1, hδ]; linarith only [hδ1]
  have mem2 : (q'.1, q'.2 + δ) ∈ V := by
    apply hb2; simp [Metric.mem_ball, Prod.dist_eq, abs_of_pos hδ1, hδ]; linarith
  have hk : IsAff (fun r => g r - c * f r) := by
    obtain ⟨a, b, c', hf'⟩ := hf
    obtain ⟨a2, b2, c2, hg'⟩ := hg
    exact ⟨a2 - c * a, b2 - c * b, c2 - c * c', fun p => by simp only [hf', hg']; ring⟩
  have hall := aff_zero hk hδpos (sub_eq_zero.2 (hkey q' hVm)) (sub_eq_zero.2 (hkey _ mem1))
    (sub_eq_zero.2 (hkey _ mem2))
  have hcne : c ≠ 0 := div_ne_zero hg0.ne' hf0.ne'
  obtain ⟨q2, hq2⟩ := hno c hcne
  exact hq2 (sub_eq_zero.1 (hall q2))

/-! ## Geometry: the views `T(X,Y) = -A + X B + Y C` -/

/-- the view `-A + X B + Y C` (`A = x0-x1`, `B = x2-x1`, `C = x6-x1`) -/
noncomputable def Tp (x : Fin 7 → ℝ³) (q : ℝ × ℝ) : ℝ³ :=
  -(x 0 - x 1) + q.1 • (x 2 - x 1) + q.2 • (x 6 - x 1)

theorem inner_Tp_aff (v : ℝ³) (x : Fin 7 → ℝ³) : IsAff (fun q => ⟪v, Tp x q⟫) :=
  ⟨⟪v, -(x 0 - x 1)⟫, ⟪v, x 2 - x 1⟫, ⟪v, x 6 - x 1⟫, fun q => by
    simp only [Tp, inner_add_right, inner_smul_right]; ring⟩

/-- strict negative half-plane of an affine function -/
def Hneg (f : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) := {q | f q < 0}

theorem Hneg_open {f : ℝ × ℝ → ℝ} (h : IsAff f) : IsOpen (Hneg f) := isOpen_lt h.cont continuous_const

private theorem aff_cmb {f : ℝ × ℝ → ℝ} (h : IsAff f) (a b : ℝ × ℝ) {u v : ℝ} (huv : u + v = 1) :
    f (u • a + v • b) = u * f a + v * f b := by
  have hv : v = 1 - u := by linarith
  subst hv
  rw [add_comm, h.seg b a u]; ring

theorem Hneg_convex {f : ℝ × ℝ → ℝ} (h : IsAff f) : Convex ℝ (Hneg f) := by
  intro a ha b hb u v hu hv huv
  simp only [Hneg, Set.mem_ofPred_eq] at ha hb ⊢
  rw [aff_cmb h a b huv]
  rcases hu.eq_or_lt with h1 | h1 <;> rcases hv.eq_or_lt with h2 | h2
  · linarith
  · subst h1; nlinarith
  · subst h2; nlinarith
  · nlinarith

theorem aff_neg_fst : IsAff (fun q : ℝ × ℝ => -q.1) := ⟨0, -1, 0, fun q => by ring⟩
theorem aff_neg_snd : IsAff (fun q : ℝ × ℝ => -q.2) := ⟨0, 0, -1, fun q => by ring⟩
theorem aff_neg_inner (v : ℝ³) (x : Fin 7 → ℝ³) : IsAff (fun q => -⟪v, Tp x q⟫) := by
  obtain ⟨a, b, c, h⟩ := inner_Tp_aff v x
  exact ⟨-a, -b, -c, fun q => by simp only [h]; ring⟩

/-- strict depth order `3 < 4 < 0 < 1` on `ZMod 5` (the rim `1-2-5-3-6` order `3 < 6 < 1 < 2`, `5` free). -/
def Kk5 (i j : ZMod 5) : Prop := (i = 3 ∧ j = 4) ∨ (i = 3 ∧ j = 0) ∨ (i = 3 ∧ j = 1) ∨ (i = 4 ∧ j = 0) ∨
  (i = 4 ∧ j = 1) ∨ (i = 0 ∧ j = 1)

instance (i j : ZMod 5) : Decidable (Kk5 i j) := by unfold Kk5; infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
private theorem table5 : ∀ B : ZMod 5, ∀ b : ℕ, b < 5 → ∀ c : ℕ, c < 5 → ∀ d : ℕ, d < 5 → 0 < b → b < c → c < d →
    Kk5 B (B + b) ∨ Kk5 (B + c) (B + b) ∨ Kk5 B (B + d) ∨ Kk5 (B + c) (B + d) := by decide

theorem robUniLex_five (d : ZMod 5 → ℝ) (h1 : d 3 < d 4) (h2 : d 4 < d 0) (h3 : d 0 < d 1) :
    RobUniLex (fun i => (d i, (0:ℝ), (0:ℝ))) := by
  have hK : ∀ i j, Kk5 i j → d i < d j := by
    intro i j h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith only [h1, h2, h3]
  intro B b c d' hb hbc hcd hd
  have := table5 B b (by omega) c (by omega) d' hd hb hbc hcd
  have key : ∀ i j, Kk5 i j → LexLt3 (d i, (0:ℝ), (0:ℝ)) (d j, (0:ℝ), (0:ℝ)) := fun i j h =>
    Or.inl (by simpa using hK i j h)
  rcases this with h | h | h | h
  · exact Or.inl (key _ _ h)
  · exact Or.inr (Or.inl (key _ _ h))
  · exact Or.inr (Or.inr (Or.inl (key _ _ h)))
  · exact Or.inr (Or.inr (Or.inr (key _ _ h)))

def Kk4 (i j : ZMod 4) : Prop := (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 2)

instance (i j : ZMod 4) : Decidable (Kk4 i j) := by unfold Kk4; infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem table4 : ∀ B : ZMod 4, ∀ b : ℕ, b < 4 → ∀ c : ℕ, c < 4 → ∀ d : ℕ, d < 4 → 0 < b → b < c → c < d →
    Kk4 B (B + b) ∨ Kk4 (B + c) (B + b) ∨ Kk4 B (B + d) ∨ Kk4 (B + c) (B + d) := by decide

theorem robUniLex_four (d : ZMod 4 → ℝ) (h1 : d 3 < d 0) (h2 : d 0 < d 1) (h3 : d 3 < d 2) :
    RobUniLex (fun i => (d i, (0:ℝ), (0:ℝ))) := by
  have hK : ∀ i j, Kk4 i j → d i < d j := by
    intro i j h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  intro B b c d' hb hbc hcd hd
  have := table4 B b (by omega) c (by omega) d' hd hb hbc hcd
  have key : ∀ i j, Kk4 i j → LexLt3 (d i, (0:ℝ), (0:ℝ)) (d j, (0:ℝ), (0:ℝ)) := fun i j h =>
    Or.inl (by simpa using hK i j h)
  rcases this with h | h | h | h
  · exact Or.inl (key _ _ h)
  · exact Or.inr (Or.inl (key _ _ h))
  · exact Or.inr (Or.inr (Or.inl (key _ _ h)))
  · exact Or.inr (Or.inr (Or.inr (key _ _ h)))

def rim1236 : ZMod 4 → Fin 7 := ![1, 2, 3, 6]
theorem rim1236_inj : Function.Injective rim1236 := by decide

end Minimality.A91
