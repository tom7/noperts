module

public import Minimality.TriView246

@[expose] public section

/-!
# s710: tie-tolerant T246 view

`TriView246.lexAny_of_t246` needs every facet sign at the level-0 view `b` (normal of plane 246) strict.  Here a
facet may be edge-on (`⟪N t, b⟫ = 0`); its sign is then read at level 1, `d`.

* `lexAny_of_t246_tie`: facet signs at `b` as a `SignType` vector `σ`, level-1 signs `τ t` at `d` for the facets
  with `σ t = 0`, a strict level-1 order `a < c < e` of `2, 4, 6` along `d`, and the decidable check.
* `exists_d264`: a `d` with level-1 order `2 < 6 < 4` at which NO facet is edge-on (`dv246 … α 1`, `1 < α < 2`,
  `α` off finitely many roots).
* With order `2 < 6 < 4` every pattern with `025` facing passes for EVERY level-1 sign of the tied facets
  (`lexAny_t246_pos`, 64 patterns by `decide`), and so do `025` edge-on with `0345, 046, 235 = -, +, -` or
  `+, -, +` (`lexAny_t246_tie025`).  So the caller supplies no level-1 sign at all.
* `t246_of_letters_tie`: `LexAny ∨ T246BadT` with ties allowed; `T246BadT` = old `T246Bad` (strict, `025` down),
  or `025` down with a tie among `0345, 046, 235`, or `025` edge-on with the other three not `-, +, -` / `+, -, +`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.TriView246Tie

open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.ViewGen Minimality.T24.ViewCell
  Minimality.LexCell Minimality.TriView246

variable {x : Fin 7 → ℝ³}

/-! ## The tie-tolerant view lemma -/

/-- Facet facts with ties: level-0 sign `σ t` of every facet, level-1 sign `τ t` of every edge-on facet. -/
def ffTie (σ τ : Fin 9 → SignType) : List FacFact :=
  (List.finRange 9).map (fun t => (t, 0, σ t)) ++
    ((List.finRange 9).filter fun t => σ t == 0).map fun t => (t, 1, τ t)

theorem facFactsTie (F : S0xFac 9 s0x_S24 x) (b d : ℝ³) (σ τ : Fin 9 → SignType)
    (hσ : ∀ t, SgnRel (σ t) ⟪F.N t, b⟫) (hτ : ∀ t, σ t = 0 → SgnRel (τ t) ⟪F.N t, d⟫) :
    FacFacts F L246 ![b, d, 0] (ffTie σ τ) := by
  apply allP_of_forall
  intro p hp
  rcases List.mem_append.1 hp with h | h
  · obtain ⟨t, -, rfl⟩ := List.mem_map.1 h
    exact hσ t
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    have h0 : σ t = 0 := by simpa using (List.mem_filter.1 ht).2
    exact hτ t h0

/-- **Tie-tolerant T246 view lemma**: `b ⟂ x 4 - x 2, x 6 - x 2`, strict heights `η` of `0, 1, 3, 5`, facet signs
`σ` at `b` (ties allowed), level-1 signs `τ t` at `d` of the edge-on facets, `a < c < e` along `d`, and the
cell check (by `decide`): `LexAny`. -/
theorem lexAny_of_t246_tie (F : S0xFac 9 s0x_S24 x) (b d : ℝ³) (σ τ : Fin 9 → SignType) (η : Fin 7 → Bool)
    (hσ : ∀ t, SgnRel (σ t) ⟪F.N t, b⟫) (hτ : ∀ t, σ t = 0 → SgnRel (τ t) ⟪F.N t, d⟫)
    (hη : ∀ v ∈ offs, SgnRel (sg246 (η v)) ⟪x v - x 2, b⟫)
    (hb4 : ⟪x 4 - x 2, b⟫ = 0) (hb6 : ⟪x 6 - x 2, b⟫ = 0)
    (a c e : Fin 7) (hac : ⟪x a, d⟫ < ⟪x c, d⟫) (hce : ⟪x c, d⟫ < ⟪x e, d⟫)
    (hok : cellsOK L246 [[ffTie σ τ]] (rfOf η (a, c, e)) [] [] = true) : Gen.LexAny F := by
  rw [inner_sub_left] at hb4 hb6
  exact lexAny_of_cells F L246 ![b, d, 0] [[ffTie σ τ]] (facFactsTie F b d σ τ hσ hτ) (rfOf η (a, c, e))
    (rimFacts246 F b d η hη (by linarith) (by linarith) a c e hac hce) [] trivial [] trivial hok

/-! ## A level-1 direction with no edge-on facet -/

/-- Cramer's rule in inner-product form. -/
theorem cramer246 (u v b n w : ℝ³) : ⟪cross u v, b⟫ * ⟪n, w⟫ =
    ⟪n, cross v b⟫ * ⟪u, w⟫ + ⟪n, cross b u⟫ * ⟪v, w⟫ + ⟪n, cross u v⟫ * ⟪b, w⟫ := by
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem inner_dv246 (u v b n : ℝ³) (α β : ℝ) :
    ⟪n, dv246 u v b α β⟫ = ⟪cross u v, b⟫ * (α * ⟪n, cross v b⟫ + β * ⟪n, cross b u⟫) := by
  simp only [dv246, inner_smul_right, inner_add_right]

/-- Avoidance: for `D = ⟪u × v, b⟫ ≠ 0`, `b ⟂ u, v`, finitely many `n` none orthogonal to both `u` and `v`, any
`β ≠ 0` and any interval: some `α` in it has `⟪n, dv246 u v b α β⟫ ≠ 0` for all `n`. -/
theorem exists_dv_avoid {ι : Type} [Finite ι] (u v b : ℝ³) (hD : ⟪cross u v, b⟫ ≠ 0) (hbu : ⟪u, b⟫ = 0)
    (hbv : ⟪v, b⟫ = 0) (ns : ι → ℝ³) (hns : ∀ t, ⟪ns t, u⟫ ≠ 0 ∨ ⟪ns t, v⟫ ≠ 0) {lo hi : ℝ} (hlh : lo < hi)
    {β : ℝ} (hβ : β ≠ 0) : ∃ α, lo < α ∧ α < hi ∧ ∀ t, ⟪ns t, dv246 u v b α β⟫ ≠ 0 := by
  have hinf : (Set.Ioo lo hi).Infinite := Set.Ioo_infinite hlh
  obtain ⟨α, hα, hα'⟩ := (hinf.sdiff (Set.finite_range fun t =>
    -(β * ⟪ns t, cross b u⟫) / ⟪ns t, cross v b⟫)).nonempty
  refine ⟨α, hα.1, hα.2, fun t h => ?_⟩
  rw [inner_dv246] at h
  have h' : α * ⟪ns t, cross v b⟫ + β * ⟪ns t, cross b u⟫ = 0 := (mul_eq_zero.1 h).resolve_left hD
  by_cases hA : ⟪ns t, cross v b⟫ = 0
  · have hB : ⟪ns t, cross b u⟫ = 0 := by
      rw [hA, mul_zero, zero_add] at h'
      exact (mul_eq_zero.1 h').resolve_left hβ
    have hbu' : ⟪b, u⟫ = 0 := by rw [real_inner_comm]; exact hbu
    have hbv' : ⟪b, v⟫ = 0 := by rw [real_inner_comm]; exact hbv
    have k4 := cramer246 u v b (ns t) u
    have k6 := cramer246 u v b (ns t) v
    rw [hA, hB, hbu'] at k4
    rw [hA, hB, hbv'] at k6
    have e4 : ⟪ns t, u⟫ = 0 := (mul_eq_zero.1 (by linarith : ⟪cross u v, b⟫ * ⟪ns t, u⟫ = 0)).resolve_left hD
    have e6 : ⟪ns t, v⟫ = 0 := (mul_eq_zero.1 (by linarith : ⟪cross u v, b⟫ * ⟪ns t, v⟫ = 0)).resolve_left hD
    rcases hns t with h4 | h6
    · exact h4 e4
    · exact h6 e6
  · exact hα' ⟨t, (div_eq_iff hA).2 (by linarith)⟩

/-- Every facet separates two of `2, 4, 6` (none contains all three, each contains one). -/
theorem sep246 (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, x 4 - x 2⟫ ≠ 0 ∨ ⟪F.N t, x 6 - x 2⟫ ≠ 0 := by
  by_contra h
  obtain ⟨h4, h6⟩ := not_or.1 h
  rw [not_not, F.inner_sub] at h4 h6
  have hz := F.zero t
  have hn := F.neg t
  fin_cases t <;>
  first
  | (have := hz 2 (by decide); have := hn 4 (by decide); linarith)
  | (have := hz 4 (by decide); have := hn 2 (by decide); linarith)
  | (have := hz 6 (by decide); have := hn 2 (by decide); linarith)

/-- **Level-1 direction `d`** (`= dv246 (x 4 - x 2) (x 6 - x 2) b α 1`, `1 < α < 2`): order `2 < 6 < 4` along
`d`, and no facet is edge-on at `d`. -/
theorem exists_d264 (F : S0xFac 9 s0x_S24 x) {b : ℝ³} (hb4 : ⟪x 4 - x 2, b⟫ = 0)
    (hb6 : ⟪x 6 - x 2, b⟫ = 0) (hb : b ≠ 0) :
    ∃ d : ℝ³, ⟪x 2, d⟫ < ⟪x 6, d⟫ ∧ ⟪x 6, d⟫ < ⟪x 4, d⟫ ∧ ∀ t, ⟪F.N t, d⟫ ≠ 0 := by
  have hD := det246_ne F hb4 hb6 hb
  obtain ⟨α, hα1, -, hα⟩ := exists_dv_avoid (x 4 - x 2) (x 6 - x 2) b hD hb4 hb6 F.N (sep246 F)
    (show (1 : ℝ) < 2 by norm_num) one_ne_zero
  refine ⟨_, ?_, ?_, hα⟩
  · have e6 := dv246_v (x 4 - x 2) (x 6 - x 2) b α 1
    rw [inner_sub_left] at e6
    have : 0 < ⟪cross (x 4 - x 2) (x 6 - x 2), b⟫ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hD))
    linarith
  · have e4 := dv246_u (x 4 - x 2) (x 6 - x 2) b α 1
    have e6 := dv246_v (x 4 - x 2) (x 6 - x 2) b α 1
    rw [inner_sub_left] at e4 e6
    have : 0 < ⟪cross (x 4 - x 2) (x 6 - x 2), b⟫ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hD))
    nlinarith

/-! ## Sign codes: a facet sign at `b`, and at `d` when edge-on -/

/-- Codes `0, 1, 2, 3` = facing, not facing, edge-on and facing at `d`, edge-on and not facing at `d`. -/
def sgc : Fin 4 → SignType := ![.pos, .neg, .zero, .zero]
def tgc : Fin 4 → SignType := ![.zero, .zero, .pos, .neg]

def CodeRel (c : Fin 4) (r e : ℝ) : Prop := SgnRel (sgc c) r ∧ (sgc c = 0 → SgnRel (tgc c) e)

theorem code_of {r e : ℝ} (he : e ≠ 0) : ∃ c, CodeRel c r e := by
  rcases lt_trichotomy r 0 with h | h | h
  · exact ⟨1, h, fun h' => absurd h' (by decide)⟩
  · rcases he.lt_or_gt with h' | h'
    · exact ⟨3, h, fun _ => h'⟩
    · exact ⟨2, h, fun _ => h'⟩
  · exact ⟨0, h, fun h' => absurd h' (by decide)⟩

theorem code_pos {c : Fin 4} {r e : ℝ} (h : CodeRel c r e) (hr : 0 < r) : c = 0 := by
  obtain ⟨h1, -⟩ := h
  fin_cases c
  · rfl
  · exact absurd (show r < 0 from h1) (by linarith)
  · exact absurd (show r = 0 from h1) hr.ne'
  · exact absurd (show r = 0 from h1) hr.ne'

theorem code_neg {c : Fin 4} {r e : ℝ} (h : CodeRel c r e) (hr : r < 0) : c = 1 := by
  obtain ⟨h1, -⟩ := h
  fin_cases c
  · exact absurd (show 0 < r from h1) (by linarith)
  · rfl
  · exact absurd (show r = 0 from h1) hr.ne
  · exact absurd (show r = 0 from h1) hr.ne

theorem code_zero {c : Fin 4} {r e : ℝ} (h : CodeRel c r e) (hr : r = 0) : c = 2 ∨ c = 3 := by
  obtain ⟨h1, -⟩ := h
  fin_cases c
  · exact absurd (show 0 < r from h1) (by linarith)
  · exact absurd (show r < 0 from h1) (by linarith)
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The R0 facet pattern: `012, 016, 126` facing, `236, 346` not, codes for `025, 0345, 046, 235`. -/
def sigC (c2 c3 c4 c6 : Fin 4) : Fin 9 → SignType :=
  ![.pos, .pos, sgc c2, sgc c3, sgc c4, .pos, sgc c6, .neg, .neg]
def tauC (c2 c3 c4 c6 : Fin 4) : Fin 9 → SignType :=
  ![.zero, .zero, tgc c2, tgc c3, tgc c4, .zero, tgc c6, .zero, .zero]

/-- The check at level-1 order `2 < 6 < 4`. -/
def ok264 (c2 c3 c4 c6 : Fin 4) : Bool :=
  cellsOK L246 [[ffTie (sigC c2 c3 c4 c6) (tauC c2 c3 c4 c6)]] (rfOf etaR0 (2, 6, 4)) [] []

theorem key264 (F : S0xFac 9 s0x_S24 x) (b d : ℝ³) (hb4 : ⟪x 4 - x 2, b⟫ = 0)
    (hb6 : ⟪x 6 - x 2, b⟫ = 0) (h0 : 0 < ⟪x 0 - x 2, b⟫) (h1 : 0 < ⟪x 1 - x 2, b⟫)
    (h3 : ⟪x 3 - x 2, b⟫ < 0) (h5 : ⟪x 5 - x 2, b⟫ < 0)
    (f0 : 0 < ⟪F.N 0, b⟫) (f1 : 0 < ⟪F.N 1, b⟫) (f5 : 0 < ⟪F.N 5, b⟫) (f7 : ⟪F.N 7, b⟫ < 0)
    (f8 : ⟪F.N 8, b⟫ < 0) (hd1 : ⟪x 2, d⟫ < ⟪x 6, d⟫) (hd2 : ⟪x 6, d⟫ < ⟪x 4, d⟫) (c2 c3 c4 c6 : Fin 4)
    (k2 : CodeRel c2 ⟪F.N 2, b⟫ ⟪F.N 2, d⟫) (k3 : CodeRel c3 ⟪F.N 3, b⟫ ⟪F.N 3, d⟫)
    (k4 : CodeRel c4 ⟪F.N 4, b⟫ ⟪F.N 4, d⟫) (k6 : CodeRel c6 ⟪F.N 6, b⟫ ⟪F.N 6, d⟫)
    (hok : ok264 c2 c3 c4 c6 = true) : Gen.LexAny F := by
  obtain ⟨k2, k2'⟩ := k2
  obtain ⟨k3, k3'⟩ := k3
  obtain ⟨k4, k4'⟩ := k4
  obtain ⟨k6, k6'⟩ := k6
  have hη : ∀ v ∈ offs, SgnRel (sg246 (etaR0 v)) ⟪x v - x 2, b⟫ := by
    intro v hv
    simp only [offs, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    exacts [h0, h1, h3, h5]
  refine lexAny_of_t246_tie F b d (sigC c2 c3 c4 c6) (tauC c2 c3 c4 c6) etaR0 ?_ ?_ hη hb4 hb6 2 6 4 hd1 hd2 hok
  · intro t
    fin_cases t
    exacts [f0, f1, k2, k3, k4, f5, k6, f7, f8]
  · intro t ht
    fin_cases t
    · cases ht
    · cases ht
    · exact k2' ht
    · exact k3' ht
    · exact k4' ht
    · cases ht
    · exact k6' ht
    · cases ht
    · cases ht

/-! ## The dichotomy with ties -/

theorem ne_of_pos_height {b : ℝ³} (h0 : 0 < ⟪x 0 - x 2, b⟫) : b ≠ 0 := by
  rintro rfl
  simp at h0

/-- **`025` facing**: `LexAny`, whatever the signs (ties included) of `0345, 046, 235`. -/
theorem lexAny_t246_pos (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (hb4 : ⟪x 4 - x 2, b⟫ = 0)
    (hb6 : ⟪x 6 - x 2, b⟫ = 0) (h0 : 0 < ⟪x 0 - x 2, b⟫) (h1 : 0 < ⟪x 1 - x 2, b⟫)
    (h3 : ⟪x 3 - x 2, b⟫ < 0) (h5 : ⟪x 5 - x 2, b⟫ < 0)
    (f0 : 0 < ⟪F.N 0, b⟫) (f1 : 0 < ⟪F.N 1, b⟫) (f5 : 0 < ⟪F.N 5, b⟫) (f7 : ⟪F.N 7, b⟫ < 0)
    (f8 : ⟪F.N 8, b⟫ < 0) (f2 : 0 < ⟪F.N 2, b⟫) : Gen.LexAny F := by
  obtain ⟨d, hd1, hd2, hd⟩ := exists_d264 F hb4 hb6 (ne_of_pos_height h0)
  obtain ⟨c2, k2⟩ := code_of (r := ⟪F.N 2, b⟫) (hd 2)
  obtain ⟨c3, k3⟩ := code_of (r := ⟪F.N 3, b⟫) (hd 3)
  obtain ⟨c4, k4⟩ := code_of (r := ⟪F.N 4, b⟫) (hd 4)
  obtain ⟨c6, k6⟩ := code_of (r := ⟪F.N 6, b⟫) (hd 6)
  obtain rfl := code_pos k2 f2
  have key := key264 F b d hb4 hb6 h0 h1 h3 h5 f0 f1 f5 f7 f8 hd1 hd2 0 c3 c4 c6 k2 k3 k4 k6
  revert key
  fin_cases c3 <;> fin_cases c4 <;> fin_cases c6 <;> exact fun key => key (by decide)

/-- The two patterns of `0345, 046, 235` that close with `025` edge-on. -/
def Tie025OK (F : S0xFac 9 s0x_S24 x) (b : ℝ³) : Prop :=
  (⟪F.N 3, b⟫ < 0 ∧ 0 < ⟪F.N 4, b⟫ ∧ ⟪F.N 6, b⟫ < 0) ∨ (0 < ⟪F.N 3, b⟫ ∧ ⟪F.N 4, b⟫ < 0 ∧ 0 < ⟪F.N 6, b⟫)

/-- **`025` edge-on** with `0345, 046, 235 = -, +, -` or `+, -, +`: `LexAny` (either level-1 sign of `025`). -/
theorem lexAny_t246_tie025 (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (hb4 : ⟪x 4 - x 2, b⟫ = 0)
    (hb6 : ⟪x 6 - x 2, b⟫ = 0) (h0 : 0 < ⟪x 0 - x 2, b⟫) (h1 : 0 < ⟪x 1 - x 2, b⟫)
    (h3 : ⟪x 3 - x 2, b⟫ < 0) (h5 : ⟪x 5 - x 2, b⟫ < 0)
    (f0 : 0 < ⟪F.N 0, b⟫) (f1 : 0 < ⟪F.N 1, b⟫) (f5 : 0 < ⟪F.N 5, b⟫) (f7 : ⟪F.N 7, b⟫ < 0)
    (f8 : ⟪F.N 8, b⟫ < 0) (f2 : ⟪F.N 2, b⟫ = 0) (hp : Tie025OK F b) : Gen.LexAny F := by
  obtain ⟨d, hd1, hd2, hd⟩ := exists_d264 F hb4 hb6 (ne_of_pos_height h0)
  obtain ⟨c2, k2⟩ := code_of (r := ⟪F.N 2, b⟫) (hd 2)
  obtain ⟨c3, k3⟩ := code_of (r := ⟪F.N 3, b⟫) (hd 3)
  obtain ⟨c4, k4⟩ := code_of (r := ⟪F.N 4, b⟫) (hd 4)
  obtain ⟨c6, k6⟩ := code_of (r := ⟪F.N 6, b⟫) (hd 6)
  have key := key264 F b d hb4 hb6 h0 h1 h3 h5 f0 f1 f5 f7 f8 hd1 hd2 c2 c3 c4 c6 k2 k3 k4 k6
  rcases hp with ⟨g3, g4, g6⟩ | ⟨g3, g4, g6⟩
  · obtain rfl := code_neg k3 g3
    obtain rfl := code_pos k4 g4
    obtain rfl := code_neg k6 g6
    rcases code_zero k2 f2 with rfl | rfl <;> exact key (by decide)
  · obtain rfl := code_pos k3 g3
    obtain rfl := code_neg k4 g4
    obtain rfl := code_pos k6 g6
    rcases code_zero k2 f2 with rfl | rfl <;> exact key (by decide)

/-- The residual with ties: the strict residual `T246Bad`, or `025` down with a tie among `0345, 046, 235`, or
`025` edge-on outside `Tie025OK`. -/
def T246BadT (F : S0xFac 9 s0x_S24 x) (b : ℝ³) : Prop :=
  T246Bad F b ∨ (⟪F.N 2, b⟫ < 0 ∧ (⟪F.N 3, b⟫ = 0 ∨ ⟪F.N 4, b⟫ = 0 ∨ ⟪F.N 6, b⟫ = 0)) ∨
    (⟪F.N 2, b⟫ = 0 ∧ ¬Tie025OK F b)

/-- **T246 with facet ties** (REPORT686 patterns, `025, 0345, 046, 235` may be edge-on at `b`): `LexAny` or the
residual `T246BadT`.  No level-1 sign is needed from the caller. -/
theorem t246_of_letters_tie (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (hb4 : ⟪x 4 - x 2, b⟫ = 0)
    (hb6 : ⟪x 6 - x 2, b⟫ = 0) (h0 : 0 < ⟪x 0 - x 2, b⟫) (h1 : 0 < ⟪x 1 - x 2, b⟫)
    (h3 : ⟪x 3 - x 2, b⟫ < 0) (h5 : ⟪x 5 - x 2, b⟫ < 0)
    (f0 : 0 < ⟪F.N 0, b⟫) (f1 : 0 < ⟪F.N 1, b⟫) (f5 : 0 < ⟪F.N 5, b⟫) (f7 : ⟪F.N 7, b⟫ < 0)
    (f8 : ⟪F.N 8, b⟫ < 0) : Gen.LexAny F ∨ T246BadT F b := by
  rcases lt_trichotomy ⟪F.N 2, b⟫ 0 with f2 | f2 | f2
  · by_cases g3 : ⟪F.N 3, b⟫ = 0
    · exact Or.inr (Or.inr (Or.inl ⟨f2, Or.inl g3⟩))
    by_cases g4 : ⟪F.N 4, b⟫ = 0
    · exact Or.inr (Or.inr (Or.inl ⟨f2, Or.inr (Or.inl g4)⟩))
    by_cases g6 : ⟪F.N 6, b⟫ = 0
    · exact Or.inr (Or.inr (Or.inl ⟨f2, Or.inr (Or.inr g6)⟩))
    exact (t246_of_letters F b hb4 hb6 h0 h1 h3 h5 f0 f1 f5 f7 f8 f2.ne g3 g4 g6).imp_right Or.inl
  · by_cases hp : Tie025OK F b
    · exact Or.inl (lexAny_t246_tie025 F b hb4 hb6 h0 h1 h3 h5 f0 f1 f5 f7 f8 f2 hp)
    · exact Or.inr (Or.inr (Or.inr ⟨f2, hp⟩))
  · exact Or.inl (lexAny_t246_pos F b hb4 hb6 h0 h1 h3 h5 f0 f1 f5 f7 f8 f2)

end Minimality.TriView246Tie
