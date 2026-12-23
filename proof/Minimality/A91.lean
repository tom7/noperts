module

public import Minimality.A89

@[expose] public section

set_option autoImplicit false

/-!
# A91: the transition lemma for the wall branch `1 <= s`, `V > U`, `t < 1` (Astra A82 sec. 2b)

Target: `z6_pos91` (`0 < z6(T(L0))`, the only consequence of `Trans15` that `wall_s_ge` uses) from `¬ LexAny`,
and `wall_s_ge'` (A89's `wall_s_ge` with `z6_pos91` instead of `Trans15`).
Route: views `T(X,Y) = -A + X B + Y C` on the plane `n2 = 0`; region `Omega`; `n6 * B3 >= 0` there (two closers);
the affine sign lemma `g_nonneg` (proved below); the limit to `P = (j/k, 0)`; algebra to (15).
-/

namespace Minimality.A91

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72
open Minimality.A54 Minimality.A57 Minimality.A47
open Minimality.A83 Minimality.A89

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

/-- the open convex region of views (Astra sec. 2b): `0 < X`, `0 < Y < l`, facets 2, 3, 4, 8 negative
(`n0, n1, n5, n7` are automatic by `auto_facets`), `z6 < 0 < z2` (depths relative to `x1`). -/
noncomputable def Omega (F : S0xFac 9 s0x_S24 x) : Set (ℝ × ℝ) :=
  Hneg (fun q => -q.1) ∩ Hneg (fun q => -q.2) ∩
  Hneg (fun q => q.2 - (1 - (sdOf x).lam - (sdOf x).h) / (sdOf x).p) ∩
  Hneg (fun q => ⟪F.N 2, Tp x q⟫) ∩
  Hneg (fun q => ⟪F.N 3, Tp x q⟫) ∩ Hneg (fun q => ⟪F.N 4, Tp x q⟫) ∩ Hneg (fun q => ⟪F.N 8, Tp x q⟫) ∩
  Hneg (fun q => ⟪x 6 - x 1, Tp x q⟫) ∩ Hneg (fun q => -⟪x 2 - x 1, Tp x q⟫)

theorem aff_neg_fst : IsAff (fun q : ℝ × ℝ => -q.1) := ⟨0, -1, 0, fun q => by ring⟩
theorem aff_neg_snd : IsAff (fun q : ℝ × ℝ => -q.2) := ⟨0, 0, -1, fun q => by ring⟩
private theorem aff_snd_sub (l : ℝ) : IsAff (fun q : ℝ × ℝ => q.2 - l) := ⟨-l, 0, 1, fun q => by ring⟩
theorem aff_neg_inner (v : ℝ³) (x : Fin 7 → ℝ³) : IsAff (fun q => -⟪v, Tp x q⟫) := by
  obtain ⟨a, b, c, h⟩ := inner_Tp_aff v x
  exact ⟨-a, -b, -c, fun q => by simp only [h]; ring⟩

private theorem Omega_open (F : S0xFac 9 s0x_S24 x) : IsOpen (Omega F) :=
  Hneg_open aff_neg_fst |>.inter (Hneg_open aff_neg_snd) |>.inter (Hneg_open (aff_snd_sub _))
    |>.inter (Hneg_open (inner_Tp_aff _ x)) |>.inter (Hneg_open (inner_Tp_aff _ x)) |>.inter (Hneg_open (inner_Tp_aff _ x))
    |>.inter (Hneg_open (inner_Tp_aff _ x)) |>.inter (Hneg_open (inner_Tp_aff _ x))
    |>.inter (Hneg_open (aff_neg_inner _ x))

private theorem Omega_convex (F : S0xFac 9 s0x_S24 x) : Convex ℝ (Omega F) :=
  Hneg_convex aff_neg_fst |>.inter (Hneg_convex aff_neg_snd) |>.inter (Hneg_convex (aff_snd_sub _))
    |>.inter (Hneg_convex (inner_Tp_aff _ x)) |>.inter (Hneg_convex (inner_Tp_aff _ x)) |>.inter (Hneg_convex (inner_Tp_aff _ x))
    |>.inter (Hneg_convex (inner_Tp_aff _ x)) |>.inter (Hneg_convex (inner_Tp_aff _ x))
    |>.inter (Hneg_convex (aff_neg_inner _ x))

/-- scalar accessors -/
noncomputable def n6V (F : S0xFac 9 s0x_S24 x) (q : ℝ × ℝ) : ℝ := ⟪F.N 6, Tp x q⟫
noncomputable def B3p (x : Fin 7 → ℝ³) (q : ℝ × ℝ) : ℝ := ⟪x 3 - x 6, Tp x q⟫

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

/-- closer (a): at `q` in `Omega`, `n6 > 0` and `B3 < 0`: rim `12536` (depth `3 < 6 < 1 < 2`, `5` anywhere) is
cyclically unimodal (`RobUniLex`, single view `T(q)`; ties are allowed, so no perturbation is needed). -/
theorem closer_pos (c : Ctx x F s t) (q : ℝ × ℝ) (hq : q ∈ Omega F) (h6 : 0 < n6V F q) (hB : B3p x q < 0) :
    Gen.LexAny F := by
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hX, hY⟩, -⟩, n2⟩, n3⟩, n4⟩, n8⟩, z6⟩, z2⟩ := hq
  simp only [Hneg, Set.mem_ofPred_eq] at hX hY n2 n3 n4 n8 z6 z2
  have hW : Tp x q = -(1:ℝ) • (x 0 - x 1) + q.1 • (x 2 - x 1) + q.2 • (x 6 - x 1) := by simp [Tp]
  obtain ⟨n0, n1, n5, n7⟩ := auto_facets F one_pos (by linarith) (by linarith)
    (A581.n7_tilt F (B17Bridge.w_pos c.N.1)) hW
  refine ⟨5, inferInstance, A79.rimN12536, {5, 6, 7}, {0, 1, 2, 3, 4, 8}, Tp x q, 0, 0, by norm_num,
    A79.rimN12536_inj, by decide, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> exact Or.inl (by assumption)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl (by linarith only [n0, n1, n2, n3, n4, n8])
  · have := robUniLex_five (fun i => ⟪x (A79.rimN12536 i), Tp x q⟫) ?_ ?_ ?_
    · simpa using this
    · simp only [A79.rimN12536, B3p, inner_sub_left] at hB ⊢
      show ⟪x 3, Tp x q⟫ < ⟪x 6, Tp x q⟫
      linarith
    · simp only [inner_sub_left] at z6
      show ⟪x 6, Tp x q⟫ < ⟪x 1, Tp x q⟫
      linarith
    · simp only [inner_sub_left] at z2
      show ⟪x 1, Tp x q⟫ < ⟪x 2, Tp x q⟫
      linarith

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

/-- closer (b): `n6 < 0` and `B3 > 0`: rim `1236` (`6 < 1 < 2`, `6 < 3`), cyclically unimodal. -/
theorem closer_neg (c : Ctx x F s t) (q : ℝ × ℝ) (hq : q ∈ Omega F) (h6 : n6V F q < 0) (hB : 0 < B3p x q) :
    Gen.LexAny F := by
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hX, hY⟩, -⟩, n2⟩, n3⟩, n4⟩, n8⟩, z6⟩, z2⟩ := hq
  simp only [Hneg, Set.mem_ofPred_eq] at hX hY n2 n3 n4 n8 z6 z2
  have hW : Tp x q = -(1:ℝ) • (x 0 - x 1) + q.1 • (x 2 - x 1) + q.2 • (x 6 - x 1) := by simp [Tp]
  obtain ⟨n0, n1, n5, n7⟩ := auto_facets F one_pos (by linarith) (by linarith)
    (A581.n7_tilt F (B17Bridge.w_pos c.N.1)) hW
  have h6' : ⟪F.N 6, Tp x q⟫ < 0 := h6
  refine ⟨4, inferInstance, rim1236, {5, 7}, {0, 1, 2, 3, 4, 6, 8}, Tp x q, 0, 0, by norm_num,
    rim1236_inj, by decide, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> exact Or.inl (by assumption)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl (by linarith only [n0, n1, n2, n3, n4, h6', n8])
  · have := robUniLex_four (fun i => ⟪x (rim1236 i), Tp x q⟫) ?_ ?_ ?_
    · simpa using this
    · simp only [inner_sub_left] at z6
      show ⟪x 6, Tp x q⟫ < ⟪x 1, Tp x q⟫
      linarith
    · simp only [inner_sub_left] at z2
      show ⟪x 1, Tp x q⟫ < ⟪x 2, Tp x q⟫
      linarith
    · simp only [B3p, inner_sub_left] at hB
      show ⟪x 6, Tp x q⟫ < ⟪x 3, Tp x q⟫
      linarith


private theorem sign_prod91 (c : Ctx x F s t) (hL : ¬ Gen.LexAny F) : ∀ q ∈ Omega F, 0 ≤ n6V F q * B3p x q := by
  intro q hq
  by_contra h
  push Not at h
  rcases lt_trichotomy (n6V F q) 0 with h1 | h1 | h1
  · exact hL (closer_neg c q hq h1 (by nlinarith [mul_pos_of_neg_of_neg h1 h1]))
  · rw [h1] at h; simp at h
  · exact hL (closer_pos c q hq h1 (by by_contra h2; push Not at h2; nlinarith))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem rel_alg (ab b bc X p m h θ d0 R0 DD chi II PP a c : ℝ)
    (hp : 0 < p) (hh : 0 < h) (hPP : PP ≠ 0)
    (hND : p * ab + m * b + (h - m) * bc - p * (X * bc) - 2 * h * bc + h * b ≠ 0)
    (R1 : p * (X * bc) + m * bc + h * c = p * ab + m * b + h * bc)
    (R2 : p * a + m * ab + h * (X * bc) = p * ab + m * b + h * bc)
    (e1 : DD = c - 2 * bc + b) (e2 : chi = X * bc - bc - ab + b) (e3 : II = a - 2 * ab + b)
    (e4 : θ * DD = chi) (e5 : R0 = II / DD - θ)
    (e6 : p * d0 * PP = (p + m + h) * (p * ab + m * b + h * bc))
    (e7 : PP = II - 2 * θ * chi + θ ^ 2 * DD) :
    (h - θ * d0) * ((X - 1) * (p * ab + m * b + h * bc)) +
      d0 * (m * θ - p * R0) * (X * b - ab) = 0 := by
  have hpPP : p * PP ≠ 0 := mul_ne_zero hp.ne' hPP
  have hc : c = (p * ab + m * b + (h - m) * bc - p * (X * bc)) / h := by
    field_simp; linarith only [R1]
  have ha : a = (p * ab + m * b + h * bc - m * ab - h * (X * bc)) / p := by
    field_simp; linarith only [R2]
  have hDDv : DD = (p * ab + m * b + (h - m) * bc - p * (X * bc) - 2 * h * bc + h * b) / h := by
    rw [e1, hc]; field_simp
  have hIIv : II = (p * ab + m * b + h * bc - m * ab - h * (X * bc) - 2 * p * ab + p * b) / p := by
    rw [e3, ha]; field_simp
  have hDD : DD ≠ 0 := by rw [hDDv]; exact div_ne_zero hND hh.ne'
  have hθ : θ = chi / DD := by field_simp; linarith only [e4]
  have key : p * PP * ((h - θ * d0) * ((X - 1) * (p * ab + m * b + h * bc)) +
      d0 * (m * θ - p * R0) * (X * b - ab)) =
      p * PP * h * ((X - 1) * (p * ab + m * b + h * bc)) -
        θ * (p + m + h) * (p * ab + m * b + h * bc) * ((X - 1) * (p * ab + m * b + h * bc)) +
        (p + m + h) * (p * ab + m * b + h * bc) * (m * θ - p * R0) * (X * b - ab) := by
    linear_combination (-θ * ((X - 1) * (p * ab + m * b + h * bc)) + (m * θ - p * R0) * (X * b - ab)) * e6
  have key2 : p * PP * h * ((X - 1) * (p * ab + m * b + h * bc)) -
        θ * (p + m + h) * (p * ab + m * b + h * bc) * ((X - 1) * (p * ab + m * b + h * bc)) +
        (p + m + h) * (p * ab + m * b + h * bc) * (m * θ - p * R0) * (X * b - ab) = 0 := by
    subst e7
    obtain ⟨N, hN⟩ : ∃ N, N = p * ab + m * b + (h - m) * bc - p * (X * bc) - 2 * h * bc + h * b := ⟨_, rfl⟩
    have hN0 : N ≠ 0 := by rw [hN]; exact hND
    rw [← hN] at hDDv
    rw [e5, hθ, e2, hIIv, hDDv]
    rw [hDDv] at hDD
    field_simp
    subst hN
    ring
  have : p * PP * ((h - θ * d0) * ((X - 1) * (p * ab + m * b + h * bc)) +
      d0 * (m * θ - p * R0) * (X * b - ab)) = 0 := by rw [key]; exact key2
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hpPP
  · exact h0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem b3_alg (a ab ac b bc c p m h θ d0 R0 DD chi II PP η X : ℝ)
    (hp : 0 < p) (hm : 0 < m) (hh : 0 < h) (hη : 0 < η) (hd0 : 0 < d0) (hb : 0 < b) (hDD : 0 < DD)
    (hPP : 0 < PP) (hab : ab ≤ 0) (hX0 : 0 ≤ X) (hX1 : X < 1) (hX : X * bc = ac)
    (R1 : p * ac + m * bc + h * c = p * ab + m * b + h * bc)
    (R2 : p * a + m * ab + h * ac = p * ab + m * b + h * bc)
    (e1 : DD = c - 2 * bc + b) (e2 : chi = ac - bc - ab + b) (e3 : II = a - 2 * ab + b)
    (e4 : θ * DD = chi) (e5 : R0 = II / DD - θ)
    (e6 : p * d0 * PP = (p + m + h) * (p * ab + m * b + h * bc))
    (e7 : PP = II - 2 * θ * chi + θ ^ 2 * DD)
    (hθd : θ * d0 ≤ h) (h15 : η * (h / d0 - θ) < m * θ - p * R0) :
    p * (-a + X * ab) + (m + η) * (-ab + X * b) + (h - η) * (-ac + X * bc) < 0 := by
  subst hX
  have hND : p * ab + m * b + (h - m) * bc - p * (X * bc) - 2 * h * bc + h * b ≠ 0 := by
    have : p * ab + m * b + (h - m) * bc - p * (X * bc) - 2 * h * bc + h * b = h * DD := by
      rw [e1]; linear_combination (-1) * R1
    rw [this]; exact mul_ne_zero hh.ne' hDD.ne'
  have hrel := rel_alg ab b bc X p m h θ d0 R0 DD chi II PP a c hp hh hPP.ne' hND R1 R2 e1 e2 e3 e4 e5 e6 e7
  have hWB : 0 < p * ab + m * b + h * bc := by
    have h1 : 0 < (p + m + h) * (p * ab + m * b + h * bc) := by
      rw [← e6]; positivity
    exact pos_of_mul_pos_right h1 (by linarith only [hp, hm, hh])
  have hw : (X - 1) * (p * ab + m * b + h * bc) < 0 := mul_neg_of_neg_of_pos (by linarith only [hX1]) hWB
  have hz2 : 0 ≤ X * b - ab := by linarith only [hab, mul_nonneg hX0 hb.le]
  have hg : 0 ≤ h - θ * d0 := by linarith only [hθd]
  have h15' : η * (h - θ * d0) < d0 * (m * θ - p * R0) := by
    have e : η * (h / d0 - θ) * d0 = η * (h - θ * d0) := by field_simp
    linarith only [e, mul_lt_mul_of_pos_right h15 hd0]
  have hid : p * (-a + X * ab) + (m + η) * (-ab + X * b) + (h - η) * (-(X * bc) + X * bc) =
      (X - 1) * (p * ab + m * b + h * bc) + η * (X * b - ab) := by
    linear_combination (-1) * R2
  rw [hid]
  rcases hz2.eq_or_lt with h0 | h0
  · rw [← h0]; linarith only [hw]
  · by_contra hge
    push Not at hge
    linarith only [hrel, mul_nonneg hg hge, mul_pos (sub_pos.2 h15') h0]

/-! ## the plane dictionary at `(1, 0)` (the view `-I = x2 - x0`) and along `Y = 0` -/

theorem tp_inner (v : ℝ³) (x : Fin 7 → ℝ³) (q : ℝ × ℝ) :
    ⟪v, Tp x q⟫ = -⟪v, x 0 - x 1⟫ + q.1 * ⟪v, x 2 - x 1⟫ + q.2 * ⟪v, x 6 - x 1⟫ := by
  simp only [Tp, inner_add_right, real_inner_smul_right, inner_neg_right]

theorem Tp_one_zero (x : Fin 7 → ℝ³) : Tp x (1, 0) = A89.Tv x 0 := by
  show -(x 0 - x 1) + (1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) = (0:ℝ) • WallEdges.Wv x - (x 0 - x 2)
  module

theorem z6_gram (x : Fin 7 → ℝ³) (q : ℝ × ℝ) :
    ⟪x 6 - x 1, Tp x q⟫ = -q83AC x + q.1 * q83BC x + q.2 * q83C x := by
  rw [tp_inner, real_inner_comm (x 0 - x 1) (x 6 - x 1), real_inner_comm (x 2 - x 1) (x 6 - x 1)]
  rfl

theorem z2_gram (x : Fin 7 → ℝ³) (q : ℝ × ℝ) :
    ⟪x 2 - x 1, Tp x q⟫ = -q83AB x + q.1 * q83B x + q.2 * q83BC x := by
  rw [tp_inner, real_inner_comm (x 0 - x 1) (x 2 - x 1)]
  rfl

private theorem v36_91 (F : S0xFac 9 s0x_S24 x) : x 3 - x 6 = (sdOf x).p • (x 0 - x 1) +
    ((sdOf x).m + (1 - (sdOf x).lam)) • (x 2 - x 1) + ((sdOf x).h - (1 - (sdOf x).lam)) • (x 6 - x 1) := by
  have h := WallEdges.Wv_rep F
  unfold WallEdges.Wv at h
  have h2 : x 3 - x 6 = ((x 3 - x 2) - WallEdges.lam x • (x 6 - x 2)) + (WallEdges.lam x - 1) • (x 6 - x 2) := by
    module
  show _ = oblX0 x 3 • (x 0 - x 1) + (WallEdges.mm x + (1 - WallEdges.lam x)) • (x 2 - x 1) +
    (WallEdges.hh x - (1 - WallEdges.lam x)) • (x 6 - x 1)
  rw [h2, h]; module

private theorem B3_gram (F : S0xFac 9 s0x_S24 x) (q : ℝ × ℝ) : B3p x q =
    (sdOf x).p * (-q83A x + q.1 * q83AB x + q.2 * q83AC x) +
    ((sdOf x).m + (1 - (sdOf x).lam)) * (-q83AB x + q.1 * q83B x + q.2 * q83BC x) +
    ((sdOf x).h - (1 - (sdOf x).lam)) * (-q83AC x + q.1 * q83BC x + q.2 * q83C x) := by
  unfold B3p
  rw [v36_91 F]
  simp only [inner_add_left, real_inner_smul_left, tp_inner]
  rw [real_inner_comm (x 0 - x 1) (x 2 - x 1), real_inner_comm (x 0 - x 1) (x 6 - x 1),
    real_inner_comm (x 2 - x 1) (x 6 - x 1)]
  rfl

theorem n2A_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 2, x 0 - x 1⟫ := by
  rw [F.inner_sub 2 0 1, F.zero 2 0 (by decide)]; linarith [F.neg 2 1 (by decide)]

theorem n2B_eq (F : S0xFac 9 s0x_S24 x) : ⟪F.N 2, x 2 - x 1⟫ = ⟪F.N 2, x 0 - x 1⟫ := by
  rw [F.inner_sub 2 2 1, F.inner_sub 2 0 1, F.zero 2 2 (by decide), F.zero 2 0 (by decide)]

theorem n3A_pos91 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, x 0 - x 1⟫ := by
  rw [F.inner_sub 3 0 1, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]

theorem n4A_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 4, x 0 - x 1⟫ := by
  rw [F.inner_sub 4 0 1, F.zero 4 0 (by decide)]; linarith [F.neg 4 1 (by decide)]

theorem n8C_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 8, x 6 - x 1⟫ := by
  rw [F.inner_sub 8 6 1, F.zero 8 6 (by decide)]; linarith [F.neg 8 1 (by decide)]

private theorem n2C_neg (c : Ctx x F s t) : ⟪F.N 2, x 6 - x 1⟫ < 0 := by
  obtain ⟨a1, -, -, -⟩ := scalarsG c
  have h0 := Tn2 c 1
  rw [Tv_frame F 1] at h0
  simp only [inner_add_right, real_inner_smul_right] at h0
  rw [n2B_eq F] at h0
  have hA := n2A_pos F
  by_contra hn
  push Not at hn
  linarith only [mul_pos a1.hp hA, mul_pos a1.hm hA, mul_nonneg a1.hh.le hn, h0, hA, hn]

/-- `p n8(A) = (η - h) n8(C) - (η + m) n8(B)` (from `n8(W) = η n8(x6 - x2)`). -/
theorem n8_rel (F : S0xFac 9 s0x_S24 x) :
    (sdOf x).p * ⟪F.N 8, x 0 - x 1⟫ = ((1 - (sdOf x).lam) - (sdOf x).h) * ⟪F.N 8, x 6 - x 1⟫ -
      ((1 - (sdOf x).lam) + (sdOf x).m) * ⟪F.N 8, x 2 - x 1⟫ := by
  have hW : ⟪F.N 8, WallEdges.Wv x⟫ = (1 - WallEdges.lam x) * ⟪F.N 8, x 6 - x 2⟫ := by
    rw [WallEdges.nW_eq F 8, F.inner_sub 8 3 2, F.inner_sub 8 6 2, F.zero 8 3 (by decide),
      F.zero 8 6 (by decide)]; ring
  have e1 : ⟪F.N 8, WallEdges.Wv x⟫ = oblX0 x 3 * ⟪F.N 8, x 0 - x 1⟫ + WallEdges.mm x * ⟪F.N 8, x 2 - x 1⟫ +
      WallEdges.hh x * ⟪F.N 8, x 6 - x 1⟫ := by
    rw [WallEdges.Wv_rep F]; simp only [inner_add_right, real_inner_smul_right]
  have e62 : ⟪F.N 8, x 6 - x 2⟫ = ⟪F.N 8, x 6 - x 1⟫ - ⟪F.N 8, x 2 - x 1⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [e62] at hW
  show oblX0 x 3 * ⟪F.N 8, x 0 - x 1⟫ = ((1 - WallEdges.lam x) - WallEdges.hh x) * ⟪F.N 8, x 6 - x 1⟫ -
      ((1 - WallEdges.lam x) + WallEdges.mm x) * ⟪F.N 8, x 2 - x 1⟫
  linear_combination (-1) * e1 + hW

private theorem n8A_pos (c : Ctx x F s t) (hs1 : 1 ≤ s) : 0 < ⟪F.N 8, x 0 - x 1⟫ := by
  obtain ⟨a1, -, -, -⟩ := scalarsG c
  have e := n8_rel F
  have hB := (A59.j8_neg_iff F).1 (J8_neg c hs1)
  have hC := n8C_pos F
  have hη : 0 < 1 - (sdOf x).lam := by linarith [a1.hl1]
  by_contra hn
  push Not at hn
  linarith only [mul_nonneg a1.hp.le (neg_nonneg.2 hn), mul_nonneg (sub_nonneg.2 a1.hhη) hC.le,
    mul_pos (show 0 < (1 - (sdOf x).lam) + (sdOf x).m by linarith [a1.hm]) (neg_pos.2 hB), e,
    hn, hC, hη, hB]

private theorem Tn6' (c : Ctx x F s t) (L : ℝ) (hL : 0 ≤ L) : 0 < ⟪F.N 6, A89.Tv x L⟫ := by
  have W := A54.wd_of A54.psiPos c.N
  have hL5 := WallEdges.L5_pos F W.H.hhp W.H.hwall
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have hn := WallEdges.nW6 F W.H.hS
  have h5 : WallEdges.F5 x * ⟪F.N 6, WallEdges.Wv x⟫ + WallEdges.L5 x * ⟪F.N 6, x 0 - x 2⟫ = 0 := by
    have := congrArg (fun v => ⟪F.N 6, v⟫) (WallEdges.id3 F W.H.hhp W.H.hwall)
    simp only [inner_add_right, real_inner_smul_right] at this
    rw [F.inner_sub 6 5 2, F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at this; linarith only [this]
  have hI : ⟪F.N 6, x 0 - x 2⟫ = -(WallEdges.F5 x * ⟪F.N 6, WallEdges.Wv x⟫) / WallEdges.L5 x := by
    field_simp; linarith
  unfold A89.Tv
  rw [inner_sub_right, real_inner_smul_right, hI]
  have : L * ⟪F.N 6, WallEdges.Wv x⟫ - -(WallEdges.F5 x * ⟪F.N 6, WallEdges.Wv x⟫) / WallEdges.L5 x =
      L * ⟪F.N 6, WallEdges.Wv x⟫ + WallEdges.F5 x * ⟪F.N 6, WallEdges.Wv x⟫ / WallEdges.L5 x := by ring
  rw [this]; positivity

private theorem mt_pos (c : Ctx x F s t) (h15 : ¬ ((sdOf x).m * (sdOf x).θ - (sdOf x).p * (sdOf x).R0 ≤
      (1 - (sdOf x).lam) * ((sdOf x).h / (sdOf x).d0 - (sdOf x).θ))) :
    0 < (sdOf x).m * (sdOf x).θ - (sdOf x).p * (sdOf x).R0 := by
  push Not at h15
  have hθd : (sdOf x).θ * (sdOf x).d0 ≤ (sdOf x).h := sc_θd c
  obtain ⟨a1, -, -, -⟩ := scalarsG c
  have hη : 0 ≤ 1 - (sdOf x).lam := by linarith only [a1.hl1]
  have : (sdOf x).θ ≤ (sdOf x).h / (sdOf x).d0 := by rw [le_div_iff₀ a1.hd0]; exact hθd
  linarith only [mul_nonneg hη (sub_nonneg.2 this), h15, hη, this]

private theorem nI3 (c : Ctx x F s t) : ⟪F.N 3, Tp x (1, 0)⟫ < 0 := by
  rw [Tp_one_zero]; exact Tn3 c 0 (by simp)

theorem nI4 : ⟪F.N 4, Tp x (1, 0)⟫ < 0 := by
  have h2 : 0 < ⟪F.N 4, x 0 - x 2⟫ := by
    rw [F.inner_sub 4 0 2, F.zero 4 0 (by decide)]; linarith [F.neg 4 2 (by decide)]
  rw [Tp_one_zero]
  have : A89.Tv x 0 = -(x 0 - x 2) := by simp [A89.Tv]
  rw [this, inner_neg_right]; linarith

private theorem nI6 (c : Ctx x F s t) : 0 < ⟪F.N 6, Tp x (1, 0)⟫ := by
  rw [Tp_one_zero]; exact Tn6' c 0 le_rfl

private theorem nI8 (c : Ctx x F s t) (hs1 : 1 ≤ s) : ⟪F.N 8, Tp x (1, 0)⟫ < 0 := by
  obtain ⟨a1, -, -, -⟩ := scalarsG c
  have e := n8_rel F
  have hB := (A59.j8_neg_iff F).1 (J8_neg c hs1)
  have hC := n8C_pos F
  rw [tp_inner]
  by_contra hn
  push Not at hn
  have hη : 0 < 1 - (sdOf x).lam := by linarith [a1.hl1]
  linarith only [mul_nonneg a1.hp.le hn, mul_nonneg (sub_nonneg.2 a1.hhη) hC.le,
    mul_pos (show 0 < (1 - (sdOf x).lam) + (sdOf x).m + (sdOf x).p by linarith [a1.hm, a1.hp]) (neg_pos.2 hB),
    e, hn, hC, hη, hB]

private theorem z6I (c : Ctx x F s t) (h15 : ¬ ((sdOf x).m * (sdOf x).θ - (sdOf x).p * (sdOf x).R0 ≤
      (1 - (sdOf x).lam) * ((sdOf x).h / (sdOf x).d0 - (sdOf x).θ))) : ⟪x 6 - x 1, Tp x (1, 0)⟫ < 0 := by
  obtain ⟨a1, -, -, -⟩ := scalarsG c
  have hD := DD_pos F
  have hmt := mt_pos c h15
  have h := Tz6 c 0
  rw [← Tp_one_zero] at h
  have hS : 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h := by linarith only [a1.hp, a1.hm, a1.hh]
  by_contra hn
  push Not at hn
  linarith only [mul_nonneg hS.le hn, mul_pos hD hmt, h, hS, hn, hD, hmt]

private theorem z2I (c : Ctx x F s t) : 0 < ⟪x 2 - x 1, Tp x (1, 0)⟫ := by
  obtain ⟨a1, -, -, -⟩ := scalarsG c
  have hD := DD_pos F
  have h6 := Tz6 c 0
  have h2 := Tz2 c 0
  rw [← Tp_one_zero] at h6 h2
  have hs : x 2 - x 1 = (x 2 - x 6) + (x 6 - x 1) := by abel
  rw [hs, inner_add_left, h2]
  have hS : 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h := by linarith [a1.hp, a1.hm, a1.hh]
  have hpos : 0 < DD x * (((sdOf x).p + (sdOf x).h) * (sdOf x).θ + (sdOf x).p * (sdOf x).R0) :=
    mul_pos hD (by linarith only [mul_pos a1.hp a1.hθ0, mul_pos a1.hh a1.hθ0, mul_nonneg a1.hp.le a1.hR0])
  have : ((sdOf x).p + (sdOf x).m + (sdOf x).h) * (DD x * (sdOf x).θ + ⟪x 6 - x 1, Tp x (1, 0)⟫) =
      DD x * (((sdOf x).p + (sdOf x).h) * (sdOf x).θ + (sdOf x).p * (sdOf x).R0) := by
    rw [mul_add, h6]; ring
  exact pos_of_mul_pos_right (this ▸ hpos) hS.le

private theorem B3I (c : Ctx x F s t) : 0 < B3p x (1, 0) := by
  obtain ⟨a1, -, -, -⟩ := scalarsG c
  have hD := DD_pos F
  have hη : 0 < 1 - (sdOf x).lam := by linarith [a1.hl1]
  unfold B3p
  rw [Tp_one_zero, Tz3 c 0]
  exact mul_pos hD (by linarith only [mul_pos hη a1.hθ0, hη])

theorem facet_P (v : ℝ³) (x : Fin 7 → ℝ³) {X : ℝ} (hX0 : 0 ≤ X) (hX1 : X < 1) (hA : 0 < ⟪v, x 0 - x 1⟫)
    (hI : ⟪v, Tp x (1, 0)⟫ ≤ 0) : ⟪v, Tp x (X, 0)⟫ < 0 := by
  rw [tp_inner] at hI ⊢
  simp only [zero_mul, add_zero, one_mul] at hI ⊢
  linarith only [mul_pos (sub_pos.2 hX1) hA,
    mul_nonneg hX0 (show 0 ≤ ⟪v, x 0 - x 1⟫ - ⟪v, x 2 - x 1⟫ by linarith), hI, hX1, hA, hX0]

theorem ev_lt91 {f : ℝ × ℝ → ℝ} (hf : IsAff f) {γ : ℝ → ℝ × ℝ} (hγ : Continuous γ) (h : f (γ 0) < 0) :
    ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), f (γ e) < 0 :=
  eventually_nhdsWithin_of_eventually_nhds (((hf.cont.comp hγ).tendsto 0).eventually (gt_mem_nhds h))

/-- **region_data (a)**: a point `p0 = (1, eps)` of `Omega` with `n6, B3 > 0` (small `eps`, by continuity from
`T(1,0) = -I`; all the strict values at `-I` are the plane dictionary above). -/
theorem region_a (c : Ctx x F s t) (hs1 : 1 ≤ s) (hG : (sdOf x).Q ≤ (1 - (sdOf x).lam) * ((1 - (sdOf x).θ) - (1 - (sdOf x).lam)))
    (h15 : ¬ ((sdOf x).m * (sdOf x).θ - (sdOf x).p * (sdOf x).R0 ≤
      (1 - (sdOf x).lam) * ((sdOf x).h / (sdOf x).d0 - (sdOf x).θ))) :
    ∃ p0 ∈ Omega F, 0 < n6V F p0 ∧ 0 < B3p x p0 := by
  obtain ⟨a1, a2, a3, a4⟩ := scalarsG c
  have hhη : (sdOf x).h < 1 - (sdOf x).lam := (L0_facts a1 a2 a4 hG).1
  have hl : 0 < (1 - (sdOf x).lam - (sdOf x).h) / (sdOf x).p := div_pos (by linarith) a1.hp
  have hγ : Continuous fun e : ℝ => ((1:ℝ), e) := by fun_prop
  have hpos : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), e ∈ Set.Ioi (0:ℝ) := eventually_mem_nhdsWithin
  have eL : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), e - (1 - (sdOf x).lam - (sdOf x).h) / (sdOf x).p < 0 :=
    ev_lt91 (aff_snd_sub _) (γ := fun e : ℝ => ((1:ℝ), e)) hγ (by show (0:ℝ) - (1 - (sdOf x).lam - (sdOf x).h) / (sdOf x).p < 0; linarith)
  have e3 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 3, Tp x (1, e)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((1:ℝ), e)) hγ (nI3 c)
  have e4 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 4, Tp x (1, e)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((1:ℝ), e)) hγ (nI4)
  have e8 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 8, Tp x (1, e)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((1:ℝ), e)) hγ (nI8 c hs1)
  have e6 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪x 6 - x 1, Tp x (1, e)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => ((1:ℝ), e)) hγ (z6I c h15)
  have e2 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), -⟪x 2 - x 1, Tp x (1, e)⟫ < 0 :=
    ev_lt91 (aff_neg_inner _ x) (γ := fun e : ℝ => ((1:ℝ), e)) hγ (by
      show -⟪x 2 - x 1, Tp x (1, 0)⟫ < 0; linarith only [z2I c])
  have en6 : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), -⟪F.N 6, Tp x (1, e)⟫ < 0 :=
    ev_lt91 (aff_neg_inner _ x) (γ := fun e : ℝ => ((1:ℝ), e)) hγ (by
      show -⟪F.N 6, Tp x (1, 0)⟫ < 0; linarith [nI6 c])
  have eB : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), -⟪x 3 - x 6, Tp x (1, e)⟫ < 0 :=
    ev_lt91 (aff_neg_inner _ x) (γ := fun e : ℝ => ((1:ℝ), e)) hγ (by
      have := B3I c; unfold B3p at this; show -⟪x 3 - x 6, Tp x (1, 0)⟫ < 0; linarith)
  have hev : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ((1:ℝ), e) ∈ Omega F ∧ 0 < n6V F (1, e) ∧ 0 < B3p x (1, e) := by
    filter_upwards [hpos, eL, e3, e4, e8, e6, e2, en6, eB] with e he hL h3 h4 h8 h6 h2 hn6 hB
    have he' : 0 < e := he
    have hn2 : ⟪F.N 2, Tp x (1, e)⟫ < 0 := by
      rw [tp_inner, n2B_eq F]
      have := n2C_neg c
      show -⟪F.N 2, x 0 - x 1⟫ + 1 * ⟪F.N 2, x 0 - x 1⟫ + e * ⟪F.N 2, x 6 - x 1⟫ < 0
      linarith only [mul_neg_of_pos_of_neg he' this, he', this]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, hL⟩, hn2⟩, h3⟩, h4⟩, h8⟩, h6⟩, h2⟩, ?_, ?_⟩
    · show -(1:ℝ) < 0; norm_num
    · show -e < 0; linarith
    · unfold n6V; linarith
    · unfold B3p; linarith
  obtain ⟨e, he⟩ := hev.exists
  exact ⟨(1, e), he⟩

set_option maxHeartbeats 1000000 in
/-- **region_data (b)**: `P = (k/j, 0)` (`j = z6(B)`, `k = z6(A)`) lies in `closure Omega` with `B3(P) < 0`.
`B3(P) < 0` is the elimination `(h - θ d0) W.T0 + d0 (mθ - pR0) D.T0 = 0` (`rel_alg`) with `(15)` failing
(`b3_alg`); the closure membership is the curve `P_e = (k/j + e, e^2)`. -/
theorem region_b (c : Ctx x F s t) (hs1 : 1 ≤ s) (hG : (sdOf x).Q ≤ (1 - (sdOf x).lam) * ((1 - (sdOf x).θ) - (1 - (sdOf x).lam)))
    (h15 : ¬ ((sdOf x).m * (sdOf x).θ - (sdOf x).p * (sdOf x).R0 ≤
      (1 - (sdOf x).lam) * ((sdOf x).h / (sdOf x).d0 - (sdOf x).θ))) :
    ∃ P ∈ closure (Omega F), B3p x P < 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := scalarsG c
  have hhη : (sdOf x).h < 1 - (sdOf x).lam := (L0_facts a1 a2 a4 hG).1
  have hl : 0 < (1 - (sdOf x).lam - (sdOf x).h) / (sdOf x).p := div_pos (by linarith) a1.hp
  obtain ⟨gAB, gAC, hab, hac, hbc0, ha, hb, hcc⟩ := gm_pos83 c
  obtain ⟨R1, R2, e1, e3, e2, e6, e7⟩ := gram_data c
  have hz6I := z6I c h15
  rw [z6_gram] at hz6I
  dsimp only at hz6I
  norm_num at hz6I
  have hbc : q83BC x < 0 := by linarith only [hz6I, hac]
  have hX : q83AC x / q83BC x * q83BC x = q83AC x := div_mul_cancel₀ _ hbc.ne
  set X := q83AC x / q83BC x with hXdef
  have hX0 : 0 ≤ X := div_nonneg_of_nonpos hac hbc.le
  have hX1 : X < 1 := (div_lt_one_of_neg hbc).2 (by linarith only [hz6I])
  have hη : 0 < 1 - (sdOf x).lam := by linarith only [a1.hl1]
  have hmt := mt_pos c h15
  have he4 : (sdOf x).θ * DD x = WallEdges.chi x := by
    have hD := (DD_pos F).ne'
    show th x * DD x = _
    unfold th; field_simp
  have hP3 : ⟪F.N 3, Tp x (X, 0)⟫ < 0 := facet_P _ x hX0 hX1 (n3A_pos91 F) (nI3 c).le
  have hP4 : ⟪F.N 4, Tp x (X, 0)⟫ < 0 := facet_P _ x hX0 hX1 (n4A_pos F) (nI4).le
  have hP8 : ⟪F.N 8, Tp x (X, 0)⟫ < 0 := facet_P _ x hX0 hX1 (n8A_pos c hs1) (nI8 c hs1).le
  have hP2 : ⟪F.N 2, Tp x (X, 0)⟫ < 0 := facet_P _ x hX0 hX1 (n2A_pos F) (by rw [Tp_one_zero, Tn2 c 0])
  have hz2P : 0 ≤ X * q83B x - q83AB x := by linarith only [hab, mul_nonneg hX0 hb.le]
  have hB3P : B3p x (X, 0) < 0 := by
    have hh15 := h15
    push Not at hh15
    have := b3_alg (q83A x) (q83AB x) (q83AC x) (q83B x) (q83BC x) (q83C x) (sdOf x).p (sdOf x).m (sdOf x).h
      (sdOf x).θ (sdOf x).d0 (sdOf x).R0 (DD x) (WallEdges.chi x) ⟪x 0 - x 2, x 0 - x 2⟫ (PP x)
      (1 - (sdOf x).lam) X a1.hp a1.hm a1.hh hη a1.hd0 hb (DD_pos F) (PP_pos' c) hab hX0 hX1 hX
      R1 R2 e1 e2 e3 he4 rfl e6 e7 (sc_θd c) hh15
    rw [B3_gram F]
    simpa only [Prod.fst, Prod.snd, zero_mul, add_zero] using this
  have hγ : Continuous fun e : ℝ => (X + e, e ^ 2) := by fun_prop
  have hpos : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), e ∈ Set.Ioi (0:ℝ) := eventually_mem_nhdsWithin
  have eL : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), e ^ 2 - (1 - (sdOf x).lam - (sdOf x).h) / (sdOf x).p < 0 :=
    ev_lt91 (aff_snd_sub _) (γ := fun e : ℝ => (X + e, e ^ 2)) hγ (by show (0:ℝ) ^ 2 - _ < 0; simp; linarith only [hl])
  have e2' : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 2, Tp x (X + e, e ^ 2)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => (X + e, e ^ 2)) hγ (by simpa using hP2)
  have e3' : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 3, Tp x (X + e, e ^ 2)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => (X + e, e ^ 2)) hγ (by simpa using hP3)
  have e4' : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 4, Tp x (X + e, e ^ 2)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => (X + e, e ^ 2)) hγ (by simpa using hP4)
  have e8' : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ⟪F.N 8, Tp x (X + e, e ^ 2)⟫ < 0 :=
    ev_lt91 (inner_Tp_aff _ x) (γ := fun e : ℝ => (X + e, e ^ 2)) hγ (by simpa using hP8)
  have eA : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), e < -q83BC x / q83C x :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (div_pos (neg_pos.2 hbc) hcc))
  have eB : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), e < q83B x / -q83BC x :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (div_pos hb (neg_pos.2 hbc)))
  have hev : ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), (X + e, e ^ 2) ∈ Omega F := by
    filter_upwards [hpos, eL, e2', e3', e4', e8', eA, eB] with e he hL h2 h3 h4 h8 hA hB
    have he' : 0 < e := he
    have hA' : e * q83C x < -q83BC x := (lt_div_iff₀ hcc).1 hA
    have hB' : e * -q83BC x < q83B x := (lt_div_iff₀ (neg_pos.2 hbc)).1 hB
    have z6e : ⟪x 6 - x 1, Tp x (X + e, e ^ 2)⟫ < 0 := by
      rw [z6_gram]
      have : -q83AC x + (X + e) * q83BC x + e ^ 2 * q83C x = e * (q83BC x + e * q83C x) := by
        linear_combination hX
      show -q83AC x + (X + e) * q83BC x + e ^ 2 * q83C x < 0
      rw [this]; exact mul_neg_of_pos_of_neg he' (by linarith only [hA'])
    have z2e : -⟪x 2 - x 1, Tp x (X + e, e ^ 2)⟫ < 0 := by
      rw [z2_gram]
      have : -q83AB x + (X + e) * q83B x + e ^ 2 * q83BC x = (X * q83B x - q83AB x) + e * (q83B x + e * q83BC x) := by
        ring
      show -(-q83AB x + (X + e) * q83B x + e ^ 2 * q83BC x) < 0
      rw [this]
      have := mul_pos he' (show 0 < q83B x + e * q83BC x by linarith only [hB'])
      linarith only [this, hz2P]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, hL⟩, h2⟩, h3⟩, h4⟩, h8⟩, z6e⟩, z2e⟩
    · show -(X + e) < 0; linarith only [hX0, he']
    · show -(e ^ 2) < 0; exact neg_lt_zero.2 (pow_pos he' 2)
  have htend : Filter.Tendsto (fun e : ℝ => (X + e, e ^ 2)) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (X, 0)) := by
    have h := (hγ.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    simpa using h
  exact ⟨(X, 0), mem_closure_of_tendsto htend hev, hB3P⟩

private theorem region_data (c : Ctx x F s t) (hs1 : 1 ≤ s) (hG : (sdOf x).Q ≤ (1 - (sdOf x).lam) * ((1 - (sdOf x).θ) - (1 - (sdOf x).lam)))
    (h15 : ¬ ((sdOf x).m * (sdOf x).θ - (sdOf x).p * (sdOf x).R0 ≤
      (1 - (sdOf x).lam) * ((sdOf x).h / (sdOf x).d0 - (sdOf x).θ))) :
    (∃ p0 ∈ Omega F, 0 < n6V F p0 ∧ 0 < B3p x p0) ∧ ∃ P ∈ closure (Omega F), B3p x P < 0 :=
  ⟨region_a c hs1 hG h15, region_b c hs1 hG h15⟩

/-- no coincidence: `B3` is not a nonzero multiple of `n6` on the plane (else `x3 - C` is proportional to the normal
of facet 235, so `(x3-C).(x3-B) = 0`, and `(x3-A).(x3-C) = (B-A).(x3-C) = ηθ > 0`, contradicting (11) = `hg`). -/
private theorem no_coincide (hg : ¬ (0 < ⟪x 3 - x 2, x 3 - x 6⟫ ∨ A59.Guard x)) :
    ∀ k : ℝ, k ≠ 0 → ∃ q : ℝ × ℝ, B3p x q ≠ k * n6V F q := by
  intro k hk
  by_contra hall
  push Not at hall
  have lin : ∀ q : ℝ × ℝ, ⟪x 3 - x 6, Tp x q⟫ = k * ⟪F.N 6, Tp x q⟫ := hall
  have tp : ∀ (v : ℝ³) (q : ℝ × ℝ), ⟪v, Tp x q⟫ =
      -⟪v, x 0 - x 1⟫ + q.1 * ⟪v, x 2 - x 1⟫ + q.2 * ⟪v, x 6 - x 1⟫ := by
    intro v q
    simp only [Tp, inner_add_right, real_inner_smul_right, inner_neg_right]
  have l0 := lin (0, 0)
  have l1 := lin (1, 0)
  have l2 := lin (0, 1)
  rw [tp, tp] at l0 l1 l2
  simp only [zero_mul, add_zero, one_mul] at l0 l1 l2
  have hA : ⟪x 3 - x 6, x 0 - x 1⟫ = k * ⟪F.N 6, x 0 - x 1⟫ := by linarith
  have hB : ⟪x 3 - x 6, x 2 - x 1⟫ = k * ⟪F.N 6, x 2 - x 1⟫ := by linarith
  have hC : ⟪x 3 - x 6, x 6 - x 1⟫ = k * ⟪F.N 6, x 6 - x 1⟫ := by linarith
  have hv : ∀ v : Fin 7, ⟪x 3 - x 6, x v - x 1⟫ = k * (F.f 6 (x v) - F.f 6 (x 1)) := by
    intro v
    rw [← F.inner_sub, Cell2LC.hrep x F v]
    simp only [inner_add_right, real_inner_smul_right, hA, hB, hC]; ring
  have f3 := F.zero 6 3 (by decide)
  have f0 := F.neg 6 0 (by decide)
  have f1 := F.neg 6 1 (by decide)
  have f6 := F.neg 6 6 (by decide)
  have h3 := hv 3
  have h0 := hv 0
  have h6 := hv 6
  have hww : ⟪x 3 - x 6, x 3 - x 6⟫ = ⟪x 3 - x 6, x 3 - x 1⟫ - ⟪x 3 - x 6, x 6 - x 1⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  have hk0 : 0 < k := by
    rcases lt_or_gt_of_ne hk with h | h
    · exfalso
      nlinarith only [real_inner_self_nonneg (x := x 3 - x 6), mul_pos_of_neg_of_neg h f6, h3, h6,
        hww, h, f6, f3]
    · exact h
  apply hg
  right
  have c3 : ⟪x 3, x 3 - x 6⟫ = ⟪x 3 - x 6, x 3⟫ := real_inner_comm _ _
  have c0 : ⟪x 0, x 3 - x 6⟫ = ⟪x 3 - x 6, x 0⟫ := real_inner_comm _ _
  have c1 : ⟪x 1, x 3 - x 6⟫ = ⟪x 3 - x 6, x 1⟫ := real_inner_comm _ _
  have d3 : ⟪x 3 - x 6, x 3 - x 1⟫ = ⟪x 3 - x 6, x 3⟫ - ⟪x 3 - x 6, x 1⟫ := inner_sub_right _ _ _
  have d0 : ⟪x 3 - x 6, x 0 - x 1⟫ = ⟪x 3 - x 6, x 0⟫ - ⟪x 3 - x 6, x 1⟫ := inner_sub_right _ _ _
  refine ⟨?_, ?_⟩
  · rw [c3, c0]; nlinarith only [mul_pos hk0 (neg_pos.2 f0), h3, h0, d3, d0, hk0, f0, f3]
  · rw [c3, c1]; nlinarith only [mul_pos hk0 (neg_pos.2 f1), h3, d3, hk0, f1, f3]

/-- **the transition lemma** in the form `wall_s_ge` uses (`z6 > 0` at `L0`). -/
theorem z6_pos91 (c : Ctx x F s t) (_ht : t < 1) (hs1 : 1 ≤ s)
    (hg : ¬ (0 < ⟪x 3 - x 2, x 3 - x 6⟫ ∨ A59.Guard x)) :
    0 < L0 (sdOf x) * (sdOf x).Q + (sdOf x).p * (sdOf x).R0 - (sdOf x).m * (sdOf x).θ := by
  have hG := G11_of c hg
  obtain ⟨a1, a2, a3, a4⟩ := scalarsG c
  by_contra hneg
  have h15 : ¬ ((sdOf x).m * (sdOf x).θ - (sdOf x).p * (sdOf x).R0 ≤
      (1 - (sdOf x).lam) * ((sdOf x).h / (sdOf x).d0 - (sdOf x).θ)) :=
    fun h => hneg (z6_of_trans15 c hG h)
  have hL : ¬ Gen.LexAny F := c.N.1.2.1.1.2.2.2.1
  obtain ⟨⟨p0, hp0, h6, hB⟩, P, hP, hBP⟩ := region_data c hs1 hG h15
  have hprod := sign_prod91 c hL
  have hnn := g_nonneg (Omega_open F) (Omega_convex F) (inner_Tp_aff (F.N 6) x) (inner_Tp_aff (x 3 - x 6) x)
    hprod hp0 h6 hB (no_coincide hg)
  have hcl : closure (Omega F) ⊆ {q | 0 ≤ B3p x q} :=
    closure_minimal (fun q hq => hnn q hq) (isClosed_le continuous_const (inner_Tp_aff (x 3 - x 6) x).cont)
  have := hcl hP
  simp only [Set.mem_ofPred_eq] at this
  linarith

/-- **the wall branch `1 <= s`**, with `z6_pos91` in place of `Trans15`. -/
theorem wall_s_ge' (c : Ctx x F s t) (ht : t < 1) (hs1 : 1 ≤ s) : Gen.SplitAny F := by
  have a := scalarsG c
  by_cases hg : 0 < ⟪x 3 - x 2, x 3 - x 6⟫ ∨ A59.Guard x
  · exact j8_split' F c.N.1 c.N.2.1 c.N.2.2.1 (h02_wall c) (P4_le c) (J8_neg c hs1) hg
  · have hG := G11_of c hg
    have hz6 := z6_pos91 c ht hs1 hg
    obtain ⟨hxs, hL, n2, n3, n4, n6, n8, g53, g36, z2, z5, z3, z1⟩ := T0_strict c ht hs1 hG hz6
    have hy : 0 < 1 + (sdOf x).m * L0 (sdOf x) := by
      have := a.1.hm; positivity
    have hf : 0 < (sdOf x).h * L0 (sdOf x) := by
      have := a.1.hh; positivity
    refine A86.shiftSplitLex12536 F c.N.1 hxs hy hf (Tv_frame F _) ?_ n3 n4 n6 (Or.inl (neg_pos.2 n8)) g53
      (Or.inr ⟨g36, Or.inl ?_⟩) z2 z5 z3 z1
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [n2]; simp
      · rw [inner_neg_right, F.inner_sub, F.zero 2 0 (by decide)]
        linarith [F.neg 2 1 (by decide)]
    · exact (Tdet36A F).2 (by obtain ⟨h1, -⟩ := L0_facts a.1 a.2.1 a.2.2.2 hG; simp only [sdOf] at h1 ⊢; unfold WallEdges.hh at h1; linarith)


/-- `A89.resRefl3_of` without `A89.Trans15`: the `s >= 1` branch is `wall_s_ge'` (z6 > 0 from ¬LexAny). -/
theorem resRefl3_of' (h4 : A89.ResRefl4) : A87.ResRefl3 := by
  intro x F s t hN hC h12 hS hd hχ hor
  by_cases hV : 0 < ⟪F.N 3, x 6 - x 2⟫
  · by_cases ht : t < 1
    · rcases hor with h | h | h
      · linarith
      · exact A48b.noSplit_of_dom F hN.1 (wall_s_ge' ⟨hN, hC, h12, hd, hχ, hV⟩ ht h)
      · linarith
    · exact h4 x F s t hN hC h12 hS hd hχ (Or.inr (not_lt.1 ht))
  · exact h4 x F s t hN hC h12 hS hd hχ (Or.inl (not_lt.1 hV))

end Minimality.A91
