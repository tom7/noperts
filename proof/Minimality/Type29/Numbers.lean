module

public import Minimality.Type29.Rim
public import Minimality.Type29.Transport

/-!
# Type 29: the solid in numbers

`X = x4 - x1`, `Y = x5 - x1` and `P = x3 - x4` are a frame. A solid of type 29 is given, up to an isometry, by the letters (`Lt`) and by the inner products of
the frame. `Nums x δ R ν p w q` says that in units of `δ = |Y|²` these are `R = ⟪X, X⟫`, `ν = ⟪X, Y⟫`, `1 = ⟪Y, Y⟫`, `p = ⟪X, P⟫`, `w = ⟪Y, P⟫` and `q = ⟪P, P⟫`.
A triple `(α, β, γ)` stands for the vector `α X + β Y + γ P`: `crd` has the vertices, seen from `x1`, and `gr` is the inner product.

`Nums.rim` is the rim lemma in this language: the facings and the depths are polynomials, and `num_lex` proves their signs by linear arithmetic.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29 Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.Edge34 Minimality.H29.Transport
open Minimality.EdgeTie Minimality.LexCell Minimality.SVC

namespace Minimality.H29

variable {x : Fin 7 → ℝ³} {N : NF29 x} {a b h c e k s t δ R ν p w q : ℝ}

/-- The vector `α X + β Y + γ P`. -/
noncomputable def frv (x : Fin 7 → ℝ³) (v : ℝ × ℝ × ℝ) : ℝ³ := v.1 • (x 4 - x 1) + v.2.1 • (x 5 - x 1) + v.2.2 • (x 3 - x 4)

/-- The coordinates of `x i - x 1`. -/
def crd (a b h c e k s t : ℝ) : Fin 7 → ℝ × ℝ × ℝ :=
  ![(h - a, b, h), (0, 0, 0), (k - c, -e, k), (1, 0, 1), (1, 0, 0), (0, 1, 0), (s, t, 0)]

/-- The inner product of two vectors in units of `|Y|²`. -/
def gr (R ν p w q : ℝ) (u v : ℝ × ℝ × ℝ) : ℝ :=
  u.1 * v.1 * R + (u.1 * v.2.1 + u.2.1 * v.1) * ν + u.2.1 * v.2.1 + (u.1 * v.2.2 + u.2.2 * v.1) * p + (u.2.1 * v.2.2 + u.2.2 * v.2.1) * w + u.2.2 * v.2.2 * q

/-- The inner products of the frame, in units of `δ = |Y|²`. -/
structure Nums (x : Fin 7 → ℝ³) (δ R ν p w q : ℝ) : Prop where
  pos : 0 < δ
  XX : ⟪x 4 - x 1, x 4 - x 1⟫ = δ * R
  XY : ⟪x 4 - x 1, x 5 - x 1⟫ = δ * ν
  YY : ⟪x 5 - x 1, x 5 - x 1⟫ = δ
  XP : ⟪x 4 - x 1, x 3 - x 4⟫ = δ * p
  YP : ⟪x 5 - x 1, x 3 - x 4⟫ = δ * w
  PP : ⟪x 3 - x 4, x 3 - x 4⟫ = δ * q

theorem nums (N : NF29 x) : Nums x ⟪x 5 - x 1, x 5 - x 1⟫ (⟪x 4 - x 1, x 4 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) (⟪x 4 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫)
    (⟪x 4 - x 1, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) (⟪x 5 - x 1, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫)
    (⟪x 3 - x 4, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) := by
  have h : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  exact ⟨h, (mul_div_cancel₀ _ h.ne').symm, (mul_div_cancel₀ _ h.ne').symm, rfl, (mul_div_cancel₀ _ h.ne').symm, (mul_div_cancel₀ _ h.ne').symm,
    (mul_div_cancel₀ _ h.ne').symm⟩

theorem frv_sub (u v : ℝ × ℝ × ℝ) : frv x (u - v) = frv x u - frv x v := by simp only [frv, Prod.fst_sub, Prod.snd_sub]; module

theorem frv_crd (L : Lt N a b h c e k s t) (i : Fin 7) : x i - x 1 = frv x (crd a b h c e k s t i) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L
  have h := N.x0; have h1 := N.x1; have h2 := N.x2; have h3 := N.x3; have h4 := N.x4; have h5 := N.x5; have h6 := N.x6
  simp only [nfP] at h h1 h2 h3 h4 h5 h6
  fin_cases i <;> simp [frv, crd] <;> simp only [h, h1, h2, h3, h4, h5, h6] <;> module

theorem frv_edge (L : Lt N a b h c e k s t) (i j : Fin 7) : x i - x j = frv x (crd a b h c e k s t i - crd a b h c e k s t j) := by
  rw [frv_sub, ← frv_crd L, ← frv_crd L]; abel

theorem Nums.inner (S : Nums x δ R ν p w q) (u v : ℝ × ℝ × ℝ) : ⟪frv x u, frv x v⟫ = δ * gr R ν p w q u v := by
  simp only [frv, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm (x 4 - x 1), real_inner_comm (x 5 - x 1) (x 3 - x 4),
    S.XX, S.XY, S.YY, S.XP, S.YP, S.PP, gr]
  ring

/-- The inner product of two edges. -/
theorem Nums.edges (S : Nums x δ R ν p w q) (L : Lt N a b h c e k s t) (i j l m : Fin 7) : ⟪x i - x j, x l - x m⟫ =
    δ * gr R ν p w q (crd a b h c e k s t i - crd a b h c e k s t j) (crd a b h c e k s t l - crd a b h c e k s t m) := by
  rw [frv_edge L, frv_edge L, S.inner]

theorem Nums.nonneg (S : Nums x δ R ν p w q) {u v : ℝ × ℝ × ℝ} : 0 ≤ ⟪frv x u, frv x v⟫ ↔ 0 ≤ gr R ν p w q u v := by
  rw [S.inner, mul_nonneg_iff_of_pos_left S.pos]

theorem Nums.lt (S : Nums x δ R ν p w q) {u v : ℝ × ℝ × ℝ} : 0 < ⟪frv x u, frv x v⟫ ↔ 0 < gr R ν p w q u v := by
  rw [S.inner, mul_pos_iff_of_pos_left S.pos]

theorem Nums.nonpos (S : Nums x δ R ν p w q) {u v : ℝ × ℝ × ℝ} : ⟪frv x u, frv x v⟫ ≤ 0 ↔ gr R ν p w q u v ≤ 0 := by
  rw [← not_lt, S.lt, not_lt]

theorem Nums.neg (S : Nums x δ R ν p w q) {u v : ℝ × ℝ × ℝ} : ⟪frv x u, frv x v⟫ < 0 ↔ gr R ν p w q u v < 0 := by
  rw [← not_le, S.nonneg, not_le]

/-- An edge has positive length. -/
theorem Nums.sq_pos (S : Nums x δ R ν p w q) (N : NF29 x) (L : Lt N a b h c e k s t) {i j : Fin 7} (hij : i ≠ j) :
    0 < gr R ν p w q (crd a b h c e k s t i - crd a b h c e k s t j) (crd a b h c e k s t i - crd a b h c e k s t j) := by
  rw [← S.lt, ← frv_edge L]; exact real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne hij))

theorem TT_frv : TT x a h c e k = frv x (-((a - h) * (1 + c - k)), -((a - h) * e), h * (1 + c - k)) := by simp only [TT, frv]; module

theorem QQ_frv (L : Lt N a b h c e k s t) : QQ x h k = frv x (h * c - k * a, k * b + h * e, 0) := by
  rw [QQ, frv_crd L, frv_crd L]; simp [crd, frv]; module

/-- **The rim lemma in numbers**, at the view `v`, tilted by `v'` and `v''`: the facets of `U` are up and those of `Dn` down; along `up` the depths increase, along `down` they decrease. -/
theorem Nums.rim (S : Nums x δ R ν p w q) (L : Lt N a b h c e k s t) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (l : ℕ) [NeZero l] (up down : List (Fin 7))
    (U Dn : Finset (Fin 9)) (v v' v'' : ℝ × ℝ × ℝ)
    (hU : ∀ i ∈ U, LexPos3 (ffp a b h c e k s t (v.2.2 - v.1) (-v.2.1) (-v.2.2) i) (ffp a b h c e k s t (v'.2.2 - v'.1) (-v'.2.1) (-v'.2.2) i)
      (ffp a b h c e k s t (v''.2.2 - v''.1) (-v''.2.1) (-v''.2.2) i))
    (hD : ∀ i ∈ Dn, LexPos3 (-ffp a b h c e k s t (v.2.2 - v.1) (-v.2.1) (-v.2.2) i) (-ffp a b h c e k s t (v'.2.2 - v'.1) (-v'.2.1) (-v'.2.2) i)
      (-ffp a b h c e k s t (v''.2.2 - v''.1) (-v''.2.1) (-v''.2.2) i))
    (h1 : up.IsChain fun i j => LexPos3 (gr R ν p w q (crd a b h c e k s t j - crd a b h c e k s t i) v) (gr R ν p w q (crd a b h c e k s t j - crd a b h c e k s t i) v')
      (gr R ν p w q (crd a b h c e k s t j - crd a b h c e k s t i) v''))
    (h2 : down.IsChain fun i j => LexPos3 (gr R ν p w q (crd a b h c e k s t i - crd a b h c e k s t j) v) (gr R ν p w q (crd a b h c e k s t i - crd a b h c e k s t j) v')
      (gr R ν p w q (crd a b h c e k s t i - crd a b h c e k s t j) v''))
    (hl : (up ++ down).length = l := by rfl) (hk : 4 ≤ l := by decide)
    (hc : Function.Injective (cyc l (up ++ down)) := by decide) (hcyc : S0xCycUD s0x_S29 (cyc l (up ++ down)) U Dn := by decide) : False := by
  have hY : ∀ u : ℝ × ℝ × ℝ, Y N (u.2.2 - u.1) (-u.2.1) (-u.2.2) = frv x u := fun u => by simp only [Y, frv]; module
  have key : ∀ i j, LexPos3 (gr R ν p w q (crd a b h c e k s t j - crd a b h c e k s t i) v) (gr R ν p w q (crd a b h c e k s t j - crd a b h c e k s t i) v')
      (gr R ν p w q (crd a b h c e k s t j - crd a b h c e k s t i) v'') →
      lexKey (x i) (frv x v) (frv x v') (frv x v'') < lexKey (x j) (frv x v) (frv x v') (frv x v'') := fun i j hh => by
    have e : ∀ u, ⟪x j, frv x u⟫ = ⟪x i, frv x u⟫ + δ * gr R ν p w q (crd a b h c e k s t j - crd a b h c e k s t i) u := fun u => by
      rw [← sub_eq_iff_eq_add', ← inner_sub_left, frv_edge L, S.inner]
    simp only [lexKey, Prod.Lex.toLex_lt_toLex, e, lt_add_iff_pos_right, left_eq_add, mul_eq_zero, S.pos.ne', false_or, mul_pos_iff_of_pos_left S.pos]
    exact hh
  refine rimY hn L l up down U Dn hU hD ?_ ?_ hl hk hc hcyc <;> simp only [hY]
  · exact h1.imp fun _ _ h => key _ _ h
  · exact h2.imp fun _ _ h => key _ _ h

/-- Writes `gr`, `crd` and `ffp` as polynomials. -/
macro "num_simp" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [gr, crd, ffp, Prod.fst_sub, Prod.snd_sub, Prod.mk_sub_mk, Matrix.cons_val, Fin.isValue] $[$l]?)

/-- Proves the facings or the depths of `Nums.rim`: every sign follows by linear arithmetic from the hypotheses and the given facts. -/
macro "num_lex" "[" ts:term,* "]" : tactic => `(tactic| (
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, List.isChain_cons_cons, List.isChain_singleton, and_true] <;> and_intros <;> num_simp <;>
  first
  | exact Or.inl (by linarith [$ts,*])
  | exact lexPos3_two (by linarith [$ts,*]) (by linarith [$ts,*])
  | exact lexPos3_three (by linarith [$ts,*]) (by linarith [$ts,*]) (by linarith [$ts,*])))

end Minimality.H29
