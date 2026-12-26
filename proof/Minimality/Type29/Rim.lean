module

public import Minimality.Type29.EdgeTies
public import Minimality.Type29.Hole
public import Minimality.Type29.Arc6

@[expose] public section

/-!
# Rims with one peak

`rim_false`: a silhouette whose lexicographic depths increase along one part and decrease along the other is that of a view with an inward motion.
`rim29` is the same for the nine facets of type 29, with facings and depths that are decided by two directions, and `rimY` has
the views in the frame `x 4 - x 1`, `x 5 - x 1`, `x 3 - x 1`, where the facings are the polynomials `ffp`.
-/

open scoped RealInnerProductSpace
open Minimality.H29 Minimality.H29.QuadView Minimality.H29.StageG Minimality.H21 Minimality.SVC Minimality.LexCell

namespace Minimality.EdgeTie

variable {m' : ℕ}

/-- The cycle of a list of vertices. -/
def cyc (k : ℕ) (l : List (Fin 7)) : ZMod k → Fin 7 := fun i => l.getD i.val 0

theorem key_lt {y z b e d : ℝ³} (h : ⟪y, b⟫ < ⟪z, b⟫) : lexKey y b e d < lexKey z b e d := by
  unfold lexKey; exact Prod.Lex.toLex_lt_toLex.2 (Or.inl h)

theorem key_lt' {y z b e d : ℝ³} (h : ⟪y, b⟫ = ⟪z, b⟫) (h' : ⟪y, e⟫ < ⟪z, e⟫) : lexKey y b e d < lexKey z b e d := by
  unfold lexKey; exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨h, Prod.Lex.toLex_lt_toLex.2 (Or.inl h')⟩)

/-- **A rim with one peak.** Go around the rim: if the depths increase along `up` and then decrease along `down`, a lexicographic leaf applies.
Nothing is assumed for the step from `up` to `down`, and for the one from the last corner to the first. -/
theorem rim_false {S : Fin m' → Finset (Fin 7)} {x : Fin 7 → ℝ³} (F : S0xFac m' S x) (hn : ¬ Gen.LexAny F) (up down : List (Fin 7))
    (U Dn : Finset (Fin m')) {b e d : ℝ³} (k : ℕ) [NeZero k] (hl : (up ++ down).length = k) (hk : 4 ≤ k)
    (hc : Function.Injective (cyc k (up ++ down))) (hcyc : S0xCycUD S (cyc k (up ++ down)) U Dn)
    (hU : ∀ t ∈ U, LexPos3 ⟪F.N t, b⟫ ⟪F.N t, e⟫ ⟪F.N t, d⟫)
    (hD : ∀ t ∈ Dn, LexPos3 (-⟪F.N t, b⟫) (-⟪F.N t, e⟫) (-⟪F.N t, d⟫))
    (h1 : up.IsChain fun p q => lexKey (x p) b e d < lexKey (x q) b e d)
    (h2 : down.IsChain fun p q => lexKey (x q) b e d < lexKey (x p) b e d) : False := by
  have : IsTrans (Fin 7) fun p q => lexKey (x p) b e d < lexKey (x q) b e d := ⟨fun _ _ _ => lt_trans⟩
  have : IsTrans (Fin 7) fun p q => lexKey (x q) b e d < lexKey (x p) b e d := ⟨fun _ _ _ h h' => h'.trans h⟩
  rw [List.isChain_iff_pairwise, List.pairwise_iff_getElem] at h1 h2
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr, h⟩ := exists_sep F hn hk hc hcyc b e d hU hD
  have ev : ∀ n (hn : n < k), cyc k (up ++ down) n = (up ++ down)[n]'(hl ▸ hn) := fun n hn => by
    have hn' : n < (up ++ down).length := hl ▸ hn
    rw [cyc, ZMod.val_natCast_of_lt hn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn', Option.getD_some]
  rw [List.length_append] at hl
  have a1 : ∀ p q (hp : p < q) (hq : q < up.length), lexKey (x (cyc k (up ++ down) p)) b e d < lexKey (x (cyc k (up ++ down) q)) b e d := by
    intro p q hp hq
    rw [ev p (by omega), ev q (by omega), List.getElem_append_left (hp.trans hq), List.getElem_append_left hq]
    exact h1 p q _ _ hp
  have a2 : ∀ p q (hu : up.length ≤ p) (hp : p < q) (hq : q < k),
      lexKey (x (cyc k (up ++ down) q)) b e d < lexKey (x (cyc k (up ++ down) p)) b e d := by
    intro p q hu hp hq
    rw [ev p (by omega), ev q (by omega), List.getElem_append_right hu, List.getElem_append_right (hu.trans hp.le)]
    exact h2 _ _ _ _ (by omega)
  rcases h with h | h
  · obtain ⟨k1, k2, -, -⟩ := key_of_not_clause h
    rcases lt_or_ge j up.length with hj | hj
    · exact absurd k1 (not_le.2 (a1 i j hij hj))
    · exact absurd k2 (not_le.2 (a2 j l hj hjl (hlr.trans hr)))
  · obtain ⟨-, -, k3, k4⟩ := key_of_not_clause h
    rcases lt_or_ge l up.length with hl' | hl'
    · exact absurd k3 (not_le.2 (a1 j l hjl hl'))
    · exact absurd k4 (not_le.2 (a2 l r hl' hlr hr))

variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- `rim_false` for type 29 at the view `v0`, tilted by `v1` and then `v2`. The facets of `U` are up, and those of `Dn` are down. -/
theorem rim29' (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (k : ℕ) [NeZero k] (up down : List (Fin 7)) (U Dn : Finset (Fin 9)) {v0 v1 v2 : ℝ³}
    (hU : ∀ t ∈ U, LexPos3 ⟪(s0x_fac29 N.facets).N t, v0⟫ ⟪(s0x_fac29 N.facets).N t, v1⟫ ⟪(s0x_fac29 N.facets).N t, v2⟫)
    (hD : ∀ t ∈ Dn, LexPos3 (-⟪(s0x_fac29 N.facets).N t, v0⟫) (-⟪(s0x_fac29 N.facets).N t, v1⟫) (-⟪(s0x_fac29 N.facets).N t, v2⟫))
    (h1 : up.IsChain fun p q => lexKey (x p) v0 v1 v2 < lexKey (x q) v0 v1 v2)
    (h2 : down.IsChain fun p q => lexKey (x q) v0 v1 v2 < lexKey (x p) v0 v1 v2)
    (hl : (up ++ down).length = k := by rfl) (hk : 4 ≤ k := by decide)
    (hc : Function.Injective (cyc k (up ++ down)) := by decide) (hcyc : S0xCycUD s0x_S29 (cyc k (up ++ down)) U Dn := by decide) : False :=
  rim_false _ hn up down U Dn k hl hk hc hcyc hU hD h1 h2

/-- `rim29'` with one tilt. -/
theorem rim29 (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (k : ℕ) [NeZero k] (up down : List (Fin 7)) (U Dn : Finset (Fin 9)) {v0 v1 : ℝ³}
    (hU : ∀ t ∈ U, 0 < ⟪(s0x_fac29 N.facets).N t, v0⟫ ∨ ⟪(s0x_fac29 N.facets).N t, v0⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N t, v1⟫)
    (hD : ∀ t ∈ Dn, 0 < -⟪(s0x_fac29 N.facets).N t, v0⟫ ∨ -⟪(s0x_fac29 N.facets).N t, v0⟫ = 0 ∧ 0 < -⟪(s0x_fac29 N.facets).N t, v1⟫)
    (h1 : up.IsChain fun p q => lexKey (x p) v0 v1 0 < lexKey (x q) v0 v1 0)
    (h2 : down.IsChain fun p q => lexKey (x q) v0 v1 0 < lexKey (x p) v0 v1 0)
    (hl : (up ++ down).length = k := by rfl) (hk : 4 ≤ k := by decide)
    (hc : Function.Injective (cyc k (up ++ down)) := by decide) (hcyc : S0xCycUD s0x_S29 (cyc k (up ++ down)) U Dn := by decide) : False :=
  rim_false _ hn up down U Dn k hl hk hc hcyc (fun t ht => (hU t ht).imp id fun h => ⟨h.1, Or.inl h.2⟩)
    (fun t ht => (hD t ht).imp id fun h => ⟨h.1, Or.inl h.2⟩) h1 h2

/-- `rim29'` for the views `Y N v0 v1 v2`, then `Y N w0 w1 w2` and `Y N u0 u1 u2`. -/
theorem rimY {N : NF29 x} (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (L : Lt N a b h c e k s t) (n : ℕ) [NeZero n] (up down : List (Fin 7))
    (U Dn : Finset (Fin 9)) {v0 v1 v2 w0 w1 w2 u0 u1 u2 : ℝ}
    (hU : ∀ i ∈ U, LexPos3 (ffp a b h c e k s t v0 v1 v2 i) (ffp a b h c e k s t w0 w1 w2 i) (ffp a b h c e k s t u0 u1 u2 i))
    (hD : ∀ i ∈ Dn, LexPos3 (-ffp a b h c e k s t v0 v1 v2 i) (-ffp a b h c e k s t w0 w1 w2 i) (-ffp a b h c e k s t u0 u1 u2 i))
    (h1 : up.IsChain fun p q => lexKey (x p) (Y N v0 v1 v2) (Y N w0 w1 w2) (Y N u0 u1 u2) < lexKey (x q) (Y N v0 v1 v2) (Y N w0 w1 w2) (Y N u0 u1 u2))
    (h2 : down.IsChain fun p q => lexKey (x q) (Y N v0 v1 v2) (Y N w0 w1 w2) (Y N u0 u1 u2) < lexKey (x p) (Y N v0 v1 v2) (Y N w0 w1 w2) (Y N u0 u1 u2))
    (hl : (up ++ down).length = n := by rfl) (hk : 4 ≤ n := by decide)
    (hc : Function.Injective (cyc n (up ++ down)) := by decide) (hcyc : S0xCycUD s0x_S29 (cyc n (up ++ down)) U Dn := by decide) : False := by
  have hD2 := stageG_D2pos N
  have key : ∀ {p q r : ℝ}, LexPos3 p q r → LexPos3 (N.D ^ 2 * p) (N.D ^ 2 * q) (N.D ^ 2 * r) := by
    rintro p q r (h | ⟨rfl, h | ⟨rfl, h⟩⟩)
    · exact Or.inl (mul_pos hD2 h)
    · exact Or.inr ⟨mul_zero _, Or.inl (mul_pos hD2 h)⟩
    · exact Or.inr ⟨mul_zero _, Or.inr ⟨mul_zero _, mul_pos hD2 h⟩⟩
  refine rim_false _ hn up down U Dn n hl hk hc hcyc (fun i hi => ?_) (fun i hi => ?_) h1 h2
  · rw [inner_N_Y L, inner_N_Y L, inner_N_Y L]; exact key (hU i hi)
  · rw [inner_N_Y L, inner_N_Y L, inner_N_Y L, ← mul_neg, ← mul_neg, ← mul_neg]; exact key (hD i hi)

/-- The Gram matrix of the frame `x 4 - x 1`, `x 5 - x 1`, `x 3 - x 1`. -/
structure Gram (x : Fin 7 → ℝ³) (R u d n m z : ℝ) : Prop where
  XX : ⟪x 4 - x 1, x 4 - x 1⟫ = R
  XY : ⟪x 4 - x 1, x 5 - x 1⟫ = u
  YY : ⟪x 5 - x 1, x 5 - x 1⟫ = d
  XZ : ⟪x 4 - x 1, x 3 - x 1⟫ = n
  YZ : ⟪x 5 - x 1, x 3 - x 1⟫ = m
  ZZ : ⟪x 3 - x 1, x 3 - x 1⟫ = z

/-- The products at the corner `x 6`. -/
theorem Gram.corner {N : NF29 x} (L : Lt N a b h c e k s t) {R u d n m z : ℝ} (G : Gram x R u d n m z) :
    ⟪x 3 - x 6, x 4 - x 6⟫ = (1 - s) * (n - s * R - t * u) - t * (m - s * u - t * d) ∧
    ⟪x 3 - x 6, x 5 - x 6⟫ = -s * (n - s * R - t * u) + (1 - t) * (m - s * u - t * d) ∧
    ⟪x 4 - x 6, x 5 - x 6⟫ = (1 - s) * ((1 - t) * u - s * R) - t * ((1 - t) * d - s * u) ∧
    ⟪x 4 - x 6, x 4 - x 6⟫ = (1 - s) * ((1 - s) * R - t * u) - t * ((1 - s) * u - t * d) ∧
    ⟪x 3 - x 6, x 3 - x 6⟫ = z - s * n - t * m - s * (n - s * R - t * u) - t * (m - s * u - t * d) := by
  have e4 : x 4 - x 6 = (1 - s) • (x 4 - x 1) - t • (x 5 - x 1) := by rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have e5 : x 5 - x 6 = (1 - t) • (x 5 - x 1) - s • (x 4 - x 1) := by rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have e3 : x 3 - x 6 = (x 3 - x 1) - s • (x 4 - x 1) - t • (x 5 - x 1) := by
    rw [L.hs, L.ht, N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := G
  rw [e3, e4, e5]
  generalize x 4 - x 1 = X at *; generalize x 5 - x 1 = Y at *; generalize x 3 - x 1 = Z at *
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm X, real_inner_comm Y Z,
    h1, h2, h3, h4, h5, h6]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- `x 4 - x 1` and `x 5 - x 1` are independent. -/
theorem Gram.det_pos (N : NF29 x) {R u d n m z : ℝ} (G : Gram x R u d n m z) : 0 < d ∧ 0 < R * d - u * u := by
  have hd : 0 < d := G.YY ▸ real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hW : d • (x 4 - x 1) - u • (x 5 - x 1) ≠ 0 := fun h => by
    have h1 : ⟪(s0x_fac29 N.facets).N 1, d • (x 4 - x 1) - u • (x 5 - x 1)⟫ = 0 := by rw [h, inner_zero_right]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, facing_eq, facing_eq] at h1
    simp [slk_015] at h1
    exact h1.elim hd.ne' fun h => h.elim (fun h => (stageG_D2pos N).ne' (by rw [h]; ring)) N.hh0.ne'
  refine ⟨hd, pos_of_mul_pos_right (a := d) ?_ hd.le⟩
  have := real_inner_self_pos.2 hW
  obtain ⟨h1, h2, h3, -, -, -⟩ := G
  generalize x 4 - x 1 = X at *; generalize x 5 - x 1 = Y at *
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm X Y, h1, h2, h3] at this
  linarith

/-- The depths over `x 1` in a view with the values `A`, `B`, `C` on the frame. -/
def dpA (a b h c e k s t A B C : ℝ) : Fin 7 → ℝ :=
  ![-a * A + b * B + h * C, 0, -c * A - e * B + k * C, C, A, B, s * A + t * B]

/-- The depths over `x 1` in the view `Y N v1 v2 v3`. -/
def dp (a b h c e k s t R u d n m z v1 v2 v3 : ℝ) : Fin 7 → ℝ :=
  dpA a b h c e k s t (-(v1 * R + v2 * u + v3 * n)) (-(v1 * u + v2 * d + v3 * m)) (-(v1 * n + v2 * m + v3 * z))

theorem depth {N : NF29 x} (L : Lt N a b h c e k s t) {R u d n m z : ℝ} (G : Gram x R u d n m z) (v1 v2 v3 : ℝ) (i : Fin 7) :
    ⟪x i, Y N v1 v2 v3⟫ = ⟪x 1, Y N v1 v2 v3⟫ + dp a b h c e k s t R u d n m z v1 v2 v3 i := by
  have e : x i - x 1 = (![-a, 0, -c, 0, 1, 0, s] i) • (x 4 - x 1) + (![b, 0, -e, 0, 0, 1, t] i) • (x 5 - x 1) + (![h, 0, k, 1, 0, 0, 0] i) • (x 3 - x 1) := by
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L
    have h := N.x0; have h1 := N.x1; have h2 := N.x2; have h3 := N.x3; have h4 := N.x4; have h5 := N.x5; have h6 := N.x6
    simp only [nfP] at h h1 h2 h3 h4 h5 h6
    fin_cases i <;> simp <;> simp only [h, h1, h2, h3, h4, h5, h6] <;> module
  rw [← sub_eq_iff_eq_add', ← inner_sub_left, e]
  simp only [Y, inner_neg_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm (x 4 - x 1),
    real_inner_comm (x 5 - x 1) (x 3 - x 1), G.XX, G.XY, G.YY, G.XZ, G.YZ, G.ZZ]
  fin_cases i <;> simp [dp, dpA] <;> ring

/-- **The rim lemma in numbers**: the facings and the depths of the view `v`, tilted by `w` and `y`, are polynomials in the letters and the Gram matrix. -/
theorem rimG {N : NF29 x} (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (L : Lt N a b h c e k s t) {R u d n m z : ℝ} (G : Gram x R u d n m z)
    (v w y : ℝ × ℝ × ℝ) (l : ℕ) [NeZero l] (up down : List (Fin 7)) (U Dn : Finset (Fin 9))
    (hU : ∀ i ∈ U, LexPos3 (ffp a b h c e k s t v.1 v.2.1 v.2.2 i) (ffp a b h c e k s t w.1 w.2.1 w.2.2 i) (ffp a b h c e k s t y.1 y.2.1 y.2.2 i))
    (hD : ∀ i ∈ Dn, LexPos3 (-ffp a b h c e k s t v.1 v.2.1 v.2.2 i) (-ffp a b h c e k s t w.1 w.2.1 w.2.2 i) (-ffp a b h c e k s t y.1 y.2.1 y.2.2 i))
    (h1 : up.IsChain fun p q => LexPos3 (dp a b h c e k s t R u d n m z v.1 v.2.1 v.2.2 q - dp a b h c e k s t R u d n m z v.1 v.2.1 v.2.2 p)
      (dp a b h c e k s t R u d n m z w.1 w.2.1 w.2.2 q - dp a b h c e k s t R u d n m z w.1 w.2.1 w.2.2 p)
      (dp a b h c e k s t R u d n m z y.1 y.2.1 y.2.2 q - dp a b h c e k s t R u d n m z y.1 y.2.1 y.2.2 p))
    (h2 : down.IsChain fun p q => LexPos3 (dp a b h c e k s t R u d n m z v.1 v.2.1 v.2.2 p - dp a b h c e k s t R u d n m z v.1 v.2.1 v.2.2 q)
      (dp a b h c e k s t R u d n m z w.1 w.2.1 w.2.2 p - dp a b h c e k s t R u d n m z w.1 w.2.1 w.2.2 q)
      (dp a b h c e k s t R u d n m z y.1 y.2.1 y.2.2 p - dp a b h c e k s t R u d n m z y.1 y.2.1 y.2.2 q))
    (hl : (up ++ down).length = l := by rfl) (hk : 4 ≤ l := by decide)
    (hc : Function.Injective (cyc l (up ++ down)) := by decide) (hcyc : S0xCycUD s0x_S29 (cyc l (up ++ down)) U Dn := by decide) : False := by
  have key : ∀ p q, LexPos3 (dp a b h c e k s t R u d n m z v.1 v.2.1 v.2.2 q - dp a b h c e k s t R u d n m z v.1 v.2.1 v.2.2 p)
      (dp a b h c e k s t R u d n m z w.1 w.2.1 w.2.2 q - dp a b h c e k s t R u d n m z w.1 w.2.1 w.2.2 p)
      (dp a b h c e k s t R u d n m z y.1 y.2.1 y.2.2 q - dp a b h c e k s t R u d n m z y.1 y.2.1 y.2.2 p) →
      lexKey (x p) (Y N v.1 v.2.1 v.2.2) (Y N w.1 w.2.1 w.2.2) (Y N y.1 y.2.1 y.2.2) <
        lexKey (x q) (Y N v.1 v.2.1 v.2.2) (Y N w.1 w.2.1 w.2.2) (Y N y.1 y.2.1 y.2.2) := fun p q h => by
    simp only [lexKey, Prod.Lex.toLex_lt_toLex, depth L G _ _ _ p, depth L G _ _ _ q, add_lt_add_iff_left, add_right_inj]
    exact h.imp sub_pos.1 fun h => ⟨(sub_eq_zero.1 h.1).symm, h.2.imp sub_pos.1 fun h => ⟨(sub_eq_zero.1 h.1).symm, sub_pos.1 h.2⟩⟩
  exact rimY hn L l up down U Dn hU hD (h1.imp fun _ _ h => key _ _ h) (h2.imp fun _ _ h => key _ _ h) hl hk hc hcyc

theorem lexPos3_two {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 < q) : LexPos3 p q r := hp.lt_or_eq.imp id fun h => ⟨h.symm, Or.inl hq⟩

theorem lexPos3_three {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 < r) : LexPos3 p q r :=
  hp.lt_or_eq.imp id fun h => ⟨h.symm, hq.lt_or_eq.imp id fun h => ⟨h.symm, hr⟩⟩

/-- Proves the facings or the depths of `rimG`: every sign follows by linear arithmetic from the hypotheses and the given facts. -/
macro "rim_lex" "[" ts:term,* "]" : tactic => `(tactic| (
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, List.isChain_cons_cons, List.isChain_singleton, and_true] <;> and_intros <;> simp only [ffp, dp, dpA, Matrix.cons_val, Fin.isValue] <;>
  first
  | exact Or.inl (by linarith [$ts,*])
  | exact lexPos3_two (by linarith [$ts,*]) (by linarith [$ts,*])
  | exact lexPos3_three (by linarith [$ts,*]) (by linarith [$ts,*]) (by linarith [$ts,*])))

end Minimality.EdgeTie
