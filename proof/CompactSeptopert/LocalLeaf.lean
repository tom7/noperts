module

public import CompactSeptopert.LocalValue

@[expose] public section

/-!
# The leaf of a local chart is correct

`leaf_good`: if a leaf passes the test, then the poses of its box that are in the cell and have `s > 0` are not passages.
-/

namespace CompactSeptopert.Local

open scoped Matrix
open MvPolynomial

/-! ### The supports: digits of digits -/

section
variable {K : Ctx} {d : Deg} {c : ℕ}

/-- Seven polynomials without the fourth variable, one for each power of it. -/
theorem Rep.digits {b : ℕ} (hb : 0 < b) (h3 : d.x3 = 0) (h4 : d.x4 = 0) (hY : K.Y = ys b ⟨d.x0, d.x1, d.x2, 6, 0⟩) {N : ℕ → ℤ} {F : ℕ → ℝ}
    (h : ∀ k, Rep K d c (N k) (F k)) (hc : 7 * c * K.m d < 2 ^ (b - 1))
    (hp : pos (mask b (Deg.size ⟨d.x0, d.x1, d.x2, 6, 0⟩)) (∑ k ∈ Finset.range 7, K.Y.x3 ^ k * N k) = true) {k : ℕ} (hk : k < 7) : 0 ≤ F k := by
  classical
  choose p h1 h2 h5 h6 using h
  set P : P5 := ∑ k ∈ Finset.range 7, monomial (Finsupp.single 3 k) 1 * p k with hP
  have e1 : eval (fun i : Fin 5 => K.Y.at i) P = ∑ k ∈ Finset.range 7, K.Y.x3 ^ k * N k := by
    rw [hP, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, h1, eval_monomial, one_mul, Finsupp.prod_single_index (by simp)]; rfl
  have e2 : nrm P < 2 ^ (b - 1) := by
    refine lt_of_le_of_lt ((nrm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ (c * K.m d) fun k _ => ?_)) (by simpa [mul_assoc] using hc)
    exact (nrm_monomial_mul_le _ _ _).trans (by simpa using h6 k)
  have p3 : ∀ k, ∀ m ∈ (p k).support, m 3 = 0 := fun k m hm => by
    have : m 3 ≤ d.x3 := (degreeOf_le_iff.mp (h5 k 3)) m hm
    omega
  have e3 : ∀ i : Fin 5, P.degreeOf i ≤ V5.at (⟨d.x0, d.x1, d.x2, 6, 0⟩ : Deg) i := by
    intro i
    rw [degreeOf_le_iff]
    intro m hm
    obtain ⟨k, hk, hm⟩ := Finset.mem_biUnion.mp (support_sum hm)
    have hk := Finset.mem_range.mp hk
    obtain ⟨a, ha, z, hz, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]
    have hi : z i ≤ d.at i := (degreeOf_le_iff.mp (h5 k i)) z hz
    have := p3 k z hz
    fin_cases i
    · have hi : z 0 ≤ d.x0 := hi
      show (Finsupp.single 3 k + z : Fin 5 →₀ ℕ) 0 ≤ d.x0
      simpa [Finsupp.add_apply] using hi
    · have hi : z 1 ≤ d.x1 := hi
      show (Finsupp.single 3 k + z : Fin 5 →₀ ℕ) 1 ≤ d.x1
      simpa [Finsupp.add_apply] using hi
    · have hi : z 2 ≤ d.x2 := hi
      show (Finsupp.single 3 k + z : Fin 5 →₀ ℕ) 2 ≤ d.x2
      simpa [Finsupp.add_apply] using hi
    · show (Finsupp.single 3 k + z : Fin 5 →₀ ℕ) 3 ≤ 6
      rw [Finsupp.add_apply, this]; simp; omega
    · have hi : z 4 ≤ d.x4 := hi
      show (Finsupp.single 3 k + z : Fin 5 →₀ ℕ) 4 ≤ 0
      rw [Finsupp.add_apply]; simp; omega
  rw [← e1, hY] at hp
  have key := coeff_nonneg_of_pos hb e3 e2 hp
  have h7 : ∀ m, 0 ≤ (p k).coeff m := by
    intro m
    by_cases hm : m ∈ (p k).support
    · have h0 := p3 k m hm
      have h8 := key (Finsupp.single 3 k + m)
      rw [hP, coeff_sum, Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)] at h8
      · rwa [coeff_monomial_mul, one_mul] at h8
      · intro k' _ hne
        rw [coeff_monomial_mul']
        split_ifs with hle
        · rw [one_mul]
          by_contra hcon
          have h9 := p3 k' _ (mem_support_iff.mpr hcon)
          have h10 := hle 3
          rw [Finsupp.tsub_apply] at h9
          simp [h0] at h9 h10
          omega
        · rfl
    · rw [notMem_support_iff.mp hm]
  have h8 := aeval_nonneg h7 K.hy
  rw [h2 k] at h8
  exact nonneg_of_mul_nonneg_right h8 (K.W_pos d)
end

/-! ### The conditions for a chart -/

structure Chart.Good (C : Chart) : Prop where
  n : allT (fun t => t.e.le C.dn) C.n = true
  u : allT (fun t => t.e.le C.du) C.u = true
  d3 : C.dn.x3 = 0
  d4 : C.dn.x4 = 0
  df : C.df.le C.d = true
  dg : C.mir = true → C.dg.le C.d = true ∧ C.dgr.le C.d = true
  b : Kb C.E C.q (sumT C.n) (sumT C.u) * mu C.B C.d < 2 ^ (C.b - 1)
  bs : Ks (sumT C.n) * mu C.B C.dn < 2 ^ (C.bs - 1)
  cham : ∀ l ∈ C.cham, allS (fun t => t.e.le C.dc) l = true ∧ sumS l * mu C.B C.dc < 2 ^ (C.bc - 1)
  den : ∀ i : Fin 5, 0 < C.den.at i
  b0 : 0 < C.b
  bs0 : 0 < C.bs
  bc0 : 0 < C.bc
  dB : ∀ i : Fin 5, C.den.at i ≤ C.B.at i

theorem allCh_iff {p : List STerm → Bool} : ∀ {L : List (List STerm)}, allCh p L = true → ∀ l ∈ L, p l = true
  | [], _, _, h => absurd h List.not_mem_nil
  | l :: L, h, l', h' => by
    simp only [allCh, Bool.and_eq_true] at h
    rcases List.mem_cons.mp h' with rfl | h'
    · exact h.1
    · exact allCh_iff h.2 _ h'

theorem Chart.Good.of_good {C : Chart} (h : C.good = true) : C.Good := by
  unfold Chart.good at h
  simp only [Bool.and_eq_true, isZero, Nat.blt_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩, h9, ⟨a0, a1, a2, a3, a4⟩, ⟨b1, b2, b3⟩, h10⟩ := h
  refine ⟨h1, h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4, h5, fun hm => by simpa [hm] using h6, h7, h8, fun l hl => ?_, fun i => ?_, b1, b2, b3, Deg.le_iff h10⟩
  · have := allCh_iff h9 l hl
    simp only [Bool.and_eq_true, Nat.blt_eq] at this
    exact this
  · fin_cases i <;> assumption

/-- The point is in the box. -/
def In (den : V5 ℕ) (lo hi : V5 ℤ) (x : V5 ℝ) : Prop := ∀ i : Fin 5, (lo.at i : ℝ) ≤ den.at i * x.at i ∧ (den.at i : ℝ) * x.at i ≤ hi.at i

/-- The point is in the box, and not at an upper end. -/
def In' (den : V5 ℕ) (lo hi : V5 ℤ) (x : V5 ℝ) : Prop :=
  ∀ i : Fin 5, (lo.at i : ℝ) ≤ den.at i * x.at i ∧ ((den.at i : ℝ) * x.at i = lo.at i ∨ (den.at i : ℝ) * x.at i < hi.at i)

/-- `|v| ≤ B`. -/
def InB (B : V5 ℕ) (v : V5 ℤ) : Prop := ∀ i : Fin 5, (v.at i).natAbs ≤ B.at i

theorem InB.of_inB {B : V5 ℕ} {v : V5 ℤ} (h : inB B v = true) : InB B v := by
  unfold inB at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  intro i; fin_cases i <;> assumption

/-- The coordinate `y`. -/
noncomputable def yOf (d : ℕ) (l h : ℤ) (x : ℝ) : ℝ := if (d : ℝ) * x = l then 0 else (d * x - l) / (h - d * x)

theorem yOf_spec {d : ℕ} {l h : ℤ} {x : ℝ} (h1 : (l : ℝ) ≤ d * x) (h2 : (d : ℝ) * x = l ∨ (d : ℝ) * x < h) :
    (d : ℝ) * (1 + yOf d l h x) * x = l + h * yOf d l h x ∧ 0 ≤ yOf d l h x := by
  unfold yOf
  split_ifs with h3
  · exact ⟨by linarith, le_rfl⟩
  · have h4 := h2.resolve_left h3
    have h5 : (h : ℝ) - d * x ≠ 0 := by linarith
    refine ⟨?_, div_nonneg (by linarith) (by linarith)⟩
    field_simp
    ring

/-- The context for a point and digits of `b` binary digits for the degree `d`. -/
noncomputable def ctx {C : Chart} (hC : C.Good) {lo hi : V5 ℤ} (hl : InB C.B lo) (hh : InB C.B hi) (b : ℕ) (d : Deg) {x : V5 ℝ} (hx : In' C.den lo hi x) : Ctx where
  lo := lo
  hi := hi
  den := C.den
  B := C.B
  Y := ys b d
  y := ⟨yOf C.den.x0 lo.x0 hi.x0 x.x0, yOf C.den.x1 lo.x1 hi.x1 x.x1, yOf C.den.x2 lo.x2 hi.x2 x.x2, yOf C.den.x3 lo.x3 hi.x3 x.x3,
    yOf C.den.x4 lo.x4 hi.x4 x.x4⟩
  x := x
  hx := fun i => by have := (yOf_spec (hx i).1 (hx i).2).1; fin_cases i <;> exact this
  hy := fun i => by have := (yOf_spec (hx i).1 (hx i).2).2; fin_cases i <;> exact this
  hl := hl
  hh := hh
  hd := hC.den
  hB := hC.dB

/-! ### From the half-open box to the box -/

/-- A point of the segment from `x` to `z`. -/
def seg (x z : V5 ℝ) (ε : ℝ) : V5 ℝ :=
  ⟨x.x0 + ε * (z.x0 - x.x0), x.x1 + ε * (z.x1 - x.x1), x.x2 + ε * (z.x2 - x.x2), x.x3 + ε * (z.x3 - x.x3), x.x4 + ε * (z.x4 - x.x4)⟩

/-- Continuous on segments. -/
def Cts (F : V5 ℝ → ℝ) : Prop := ∀ x z, Continuous fun ε => F (seg x z ε)

theorem closed_of_half {F : V5 ℝ → ℝ} (hF : Cts F) {den : V5 ℕ} (hden : ∀ i : Fin 5, 0 < den.at i) {lo hi : V5 ℤ} (h : ∀ x, In' den lo hi x → 0 ≤ F x)
    {x : V5 ℝ} (hx : In den lo hi x) : 0 ≤ F x := by
  set z : V5 ℝ := ⟨lo.x0 / den.x0, lo.x1 / den.x1, lo.x2 / den.x2, lo.x3 / den.x3, lo.x4 / den.x4⟩ with hz
  have h0 : seg x z 0 = x := by unfold seg; simp
  have h1 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 0 ≤ F (seg x z ε) := by
    intro ε e0 e1
    refine h _ fun i => ?_
    have hd : (0 : ℝ) < den.at i := by exact_mod_cast hden i
    have e : (den.at i : ℝ) * (seg x z ε).at i = den.at i * x.at i + ε * (lo.at i - den.at i * x.at i) := by
      have : (seg x z ε).at i = x.at i + ε * (lo.at i / den.at i - x.at i) := by fin_cases i <;> rfl
      rw [this]; field_simp
    obtain ⟨a, b⟩ := hx i
    rw [e]
    refine ⟨by nlinarith, ?_⟩
    rcases eq_or_lt_of_le a with h2 | h2
    · left; rw [← h2]; ring
    · right; nlinarith
  have h2 := (hF x z).tendsto 0
  rw [h0] at h2
  refine ge_of_tendsto (h2.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε using h1 ε hε.1 hε.2

theorem cts_mon (e : Deg) : Cts fun x => mon x e := fun x z => by unfold mon seg; fun_prop

theorem cts_evTR (k : ℕ) : ∀ l, Cts fun x => evTR x k l
  | [] => fun _ _ => continuous_const
  | t :: l => fun x z => (continuous_const.mul (cts_mon t.e x z)).add (cts_evTR k l x z)

theorem cts_evSR : ∀ l, Cts fun x => evSR x l
  | [] => fun _ _ => continuous_const
  | t :: l => fun x z => (continuous_const.mul (cts_mon t.e x z)).add (cts_evSR l x z)

/-- The view and the vector part of the quaternion. -/
def Chart.nR (C : Chart) (x : V5 ℝ) : Fin 3 → ℝ := ![evTR x 0 C.n, evTR x 1 C.n, evTR x 2 C.n]
def Chart.uR (C : Chart) (x : V5 ℝ) : Fin 3 → ℝ := ![evTR x 0 C.u, evTR x 1 C.u, evTR x 2 C.u]

theorem cts_nR (C : Chart) (x z : V5 ℝ) (i : Fin 3) : Continuous fun ε => C.nR (seg x z ε) i := by
  fin_cases i
  · exact cts_evTR 0 C.n x z
  · exact cts_evTR 1 C.n x z
  · exact cts_evTR 2 C.n x z

theorem cts_uR (C : Chart) (x z : V5 ℝ) (i : Fin 3) : Continuous fun ε => C.uR (seg x z ε) i := by
  fin_cases i
  · exact cts_evTR 0 C.u x z
  · exact cts_evTR 1 C.u x z
  · exact cts_evTR 2 C.u x z

theorem cts_cvR {n u : ℝ → Fin 3 → ℝ} (hn : ∀ i, Continuous fun ε => n ε i) (hu : ∀ i, Continuous fun ε => u ε i) (q : ℝ) (t : Contact) :
    Continuous fun ε => cvR (n ε) q (u ε) t := by
  have n0 := hn 0; have n1 := hn 1; have n2 := hn 2
  have u0 := hu 0; have u1 := hu 1; have u2 := hu 2
  simp only [cvR, turn, qsq, dotProduct, Fin.sum_univ_three, crossProduct, LinearMap.mk₂_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val]
  fun_prop

theorem cts_psumR {f : ℝ → Contact → ℝ} (hf : ∀ t, Continuous fun ε => f ε t) {s : ℝ → ℝ} (hs : Continuous s) :
    ∀ (L : List (List Contact)) (e : ℕ), Continuous fun ε => psumR (f ε) (s ε) e L
  | [], _ => continuous_const
  | l :: L, e => by
    have : ∀ l : List Contact, Continuous fun ε => csumR (f ε) l := fun l => by
      induction l with
      | nil => exact continuous_const
      | cons t l ih => exact (hf t).add ih
    exact ((hs.pow e).mul (this l)).add (cts_psumR hf hs L (e + 1))

/-! ### Reading the lists -/

theorem allL_iff {p : List Contact → Bool} : ∀ {L : List (List Contact)}, allL p L = true → ∀ l ∈ L, p l = true
  | [], _, _, h => absurd h List.not_mem_nil
  | l :: L, h, l', h' => by
    simp only [allL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp h' with rfl | h'
    · exact h.1
    · exact allL_iff h.2 _ h'

theorem allC_iff {p : Contact → Bool} : ∀ {L : List Contact}, allC p L = true → ∀ l ∈ L, p l = true
  | [], _, _, h => absurd h List.not_mem_nil
  | l :: L, h, l', h' => by
    simp only [allC, Bool.and_eq_true] at h
    rcases List.mem_cons.mp h' with rfl | h'
    · exact h.1
    · exact allC_iff h.2 _ h'

theorem isZ_iff {x : ℤ} (h : isZ x = true) : x = 0 := by
  unfold isZ at h; split at h
  · rw [Nat.eq_of_beq_eq_true h]; rfl
  · exact absurd h (by simp)

theorem isZ_zero : isZ 0 = true := rfl

theorem bal_iff : ∀ {l : List Contact} {a b c : ℤ}, bal a b c l = true → ![(a : ℝ), b, c] + (l.map Contact.c).sum = 0
  | [], a, b, c, h => by
    simp only [bal, Bool.and_eq_true] at h
    rw [isZ_iff h.1, isZ_iff h.2.1, isZ_iff h.2.2]; funext i; fin_cases i <;> simp
  | t :: l, a, b, c, h => by
    have h1 := bal_iff (l := l) h
    rw [List.map_cons, List.sum_cons, ← add_assoc, ← h1]
    congr 1
    funext i; fin_cases i <;> simp [Contact.c]

theorem par {n a b : Fin 3 → ℝ} (hn : n ≠ 0) (ha : n ⨯₃ a = 0) (hb : n ⨯₃ b = 0) : a ⨯₃ b = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  have p : ∀ x : Fin 3 → ℝ, n ⨯₃ x = 0 → ∀ i, n j * x i = x j * n i := by
    intro x hx i
    have e0 := congrFun hx 0
    have e1 := congrFun hx 1
    have e2 := congrFun hx 2
    simp [crossProduct] at e0 e1 e2
    fin_cases j <;> fin_cases i <;> simp <;> linarith
  have u := p a ha
  have v := p b hb
  have z : ∀ i i', a i * b i' - a i' * b i = 0 := fun i i' => by
    refine (mul_eq_zero.mp (?_ : n j * n j * (a i * b i' - a i' * b i) = 0)).resolve_left (mul_ne_zero hj hj)
    linear_combination (n j * b i') * u i + (a j * n i) * v i' - (n j * b i) * u i' - (a j * n i') * v i
  funext i
  fin_cases i <;> simp [crossProduct, z]

theorem npar_iff {t : Contact} : ∀ {l : List Contact}, npar t.c0 t.c1 t.c2 l = true → ∃ t' ∈ l, t.c ⨯₃ t'.c ≠ 0
  | [], h => absurd h (by simp [npar])
  | t' :: l, h => by
    simp only [npar, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with h | h
    · refine ⟨t', List.mem_cons_self, fun h0 => ?_⟩
      have e0 := congrFun h0 0
      have e1 := congrFun h0 1
      have e2 := congrFun h0 2
      simp [crossProduct, Contact.c] at e0 e1 e2
      have z : ∀ {a b c d : ℤ}, (a : ℝ) * b - c * d = 0 → a * b - c * d = 0 := fun h => by exact_mod_cast h
      have e0' : Local.crs t.c1 t.c2 t'.c1 t'.c2 = 0 := z e0
      have e1' : Local.crs t.c2 t.c0 t'.c2 t'.c0 = 0 := z e1
      have e2' : Local.crs t.c0 t.c1 t'.c0 t'.c1 = 0 := z e2
      rw [e0', e1', e2'] at h
      exact absurd h (by decide)
    · obtain ⟨t', h1, h2⟩ := npar_iff h
      exact ⟨t', List.mem_cons_of_mem _ h1, h2⟩

theorem nontriv_iff {n : Fin 3 → ℝ} (hn : n ≠ 0) : ∀ {L : List (List Contact)}, nontriv L = true → ∃ l ∈ L, ∃ t ∈ l, n ⨯₃ t.c ≠ 0
  | [], h => absurd h (by simp [nontriv])
  | l :: L, h => by
    simp only [nontriv, Bool.or_eq_true] at h
    rcases h with h | h
    · cases l with
      | nil => exact absurd h (by simp)
      | cons t l =>
        obtain ⟨t', h1, h2⟩ := npar_iff h
        by_cases h3 : n ⨯₃ t.c = 0
        · exact ⟨_, List.mem_cons_self, t', List.mem_cons_of_mem _ h1, fun h4 => h2 (par hn h3 h4)⟩
        · exact ⟨_, List.mem_cons_self, t, List.mem_cons_self, h3⟩
    · obtain ⟨l', h1, h2⟩ := nontriv_iff hn h
      exact ⟨l', List.mem_cons_of_mem _ h1, h2⟩

/-! ### The conditions of a leaf -/

section
variable {C : Chart} (hC : C.Good) {lo hi : V5 ℤ} (hl : InB C.B lo) (hh : InB C.B hi)
include hC hl hh

/-- The sum over the contacts minus the multipliers. -/
def Chart.ineqR (C : Chart) (l0 l1 : ℕ) (L : List (List Contact)) (x : V5 ℝ) : ℝ :=
  psumR (cvR (C.nR x) C.q (C.uR x)) x.x0 0 L -
    if C.mir = true then (l0 + l1 * x.x2 ^ C.r) * gR (C.nR x) C.q (C.uR x) else 0

theorem ineq_nonneg {cb l0 l1 : ℕ} {L : List (List Contact)} (h0 : l0 ≤ 2 ^ cb) (h1 : l1 ≤ 2 ^ cb) (hE : L.length ≤ C.E + 1)
    (hL : ∀ l ∈ L, l.length ≤ 64) (hc : ∀ l ∈ L, ∀ t ∈ l, t.Small cb)
    (hp : pos (mask (C.b + cb) C.d.size) (ineqN C l0 l1 L (pts lo hi (ys (C.b + cb) C.d)) (wts C.den (ys (C.b + cb) C.d))) = true)
    {x : V5 ℝ} (hx : In' C.den lo hi x) : 0 ≤ C.ineqR l0 l1 L x := by
  set K := ctx hC hl hh (C.b + cb) C.d hx with hK
  have n0 : Rep K C.dn (sumT C.n) (evT K.P K.Q C.dn 0 C.n) (C.nR x 0) := Rep.evT 0 hC.n
  have n1 : Rep K C.dn (sumT C.n) (evT K.P K.Q C.dn 1 C.n) (C.nR x 1) := Rep.evT 1 hC.n
  have n2 : Rep K C.dn (sumT C.n) (evT K.P K.Q C.dn 2 C.n) (C.nR x 2) := Rep.evT 2 hC.n
  have u0 : Rep K C.du (sumT C.u) (evT K.P K.Q C.du 0 C.u) (C.uR x 0) := Rep.evT 0 hC.u
  have u1 : Rep K C.du (sumT C.u) (evT K.P K.Q C.du 1 C.u) (C.uR x 1) := Rep.evT 1 hC.u
  have u2 : Rep K C.du (sumT C.u) (evT K.P K.Q C.du 2 C.u) (C.uR x 2) := Rep.evT 2 hC.u
  have q : Rep K C.du C.q (Int.mul (Int.ofNat C.q) (wt K.P K.Q C.du)) C.q := by
    have := (Rep.wt0 (K := K) (d := C.du)).smul (Int.ofNat C.q)
    simpa using this
  have hS : ∀ e ≤ C.E, Rep K (Deg.s C.E) 1 (hom K.P K.Q (Deg.s C.E) (Deg.s e)) (x.x0 ^ e) := fun e he =>
    (Rep.hom (K := K) (by simp [Deg.le, Deg.s, he])).of_eq (by simp [mon, Deg.s]; rfl)
  have v := Rep.pad hC.df (Rep.val n0 n1 n2 q u0 u1 u2 hS hE hL hc)
  set A := (C.q + sumT C.u) * (C.q + sumT C.u) with hA
  set N := sumT C.n with hN
  have g : Rep K C.d (32 * (A * (N * N)) * 2 ^ cb) (gopt C K.P K.Q l0 l1)
      (if C.mir = true then (l0 + l1 * x.x2 ^ C.r) * gR (C.nR x) C.q (C.uR x) else 0) := by
    unfold gopt
    cases hm : C.mir with
    | false => simpa using (Rep.zero (K := K) (d := C.d)).mono (Nat.zero_le _)
    | true =>
      obtain ⟨d1, d2⟩ := hC.dg hm
      have g0 := Rep.gc n0 n1 n2 q u0 u1 u2
      have g1 := (Rep.pad d1 g0).smul' (a := Int.ofNat l0) (A := 2 ^ cb) h0
      have r : Rep K (Deg.r C.r) 1 (hom K.P K.Q (Deg.r C.r) (Deg.r C.r)) (x.x2 ^ C.r) :=
        (Rep.hom (K := K) (Deg.le_refl _)).of_eq (by simp [mon, Deg.r]; rfl)
      have g2 := ((Rep.wt0 (K := K) (d := C.d.sub C.dgr)).mul r).mul g0
      have e : ((C.d.sub C.dgr).add (Deg.r C.r)).add ((C.du.add C.dn).add (C.du.add C.dn)) = C.d := by
        conv_rhs => rw [← Deg.add_sub d2]
        exact Deg.ext' fun i => by simp only [Chart.dgr, Chart.dg, Deg.at_add]; omega
      rw [e] at g2
      have g3 := g2.smul' (a := Int.ofNat l1) (A := 2 ^ cb) h1
      refine ((g1.add g3).mono (by apply le_of_eq; ring)).of_eq ?_
      simp only [ite_true, Int.ofNat_eq_natCast, Int.cast_natCast]; ring
  refine Rep.nonneg (d' := C.d) (by have := hC.b0; omega) (Deg.le_refl _) rfl (v.sub g) ?_ hp
  have e : A * (43008 * (C.E + 1) * N) * 2 ^ cb + 32 * (A * (N * N)) * 2 ^ cb = Kb C.E C.q N (sumT C.u) * 2 ^ cb := by
    show _ = A * (43008 * (C.E + 1) * N + 32 * (N * N)) * 2 ^ cb
    ring
  have e' : C.b + cb - 1 = C.b - 1 + cb := by have := hC.b0; omega
  rw [e, Ctx.m_eq, e', pow_add, mul_right_comm]
  exact Nat.mul_lt_mul_of_pos_right hC.b (Nat.two_pow_pos _)

omit hl hh in
theorem dn_le : C.dn.le C.ds = true := by
  have h3 := hC.d3
  have h4 := hC.d4
  simp [Deg.le, Chart.ds, h3, h4]

theorem support_nonneg {cb : ℕ} {t : Contact} (hs : t.Small cb)
    (hp : pos (mask (C.bs + cb) C.ds.size) (tri (evT (pts lo hi (ys (C.bs + cb) C.ds)) (wts C.den (ys (C.bs + cb) C.ds)) C.dn 0 C.n)
      (evT (pts lo hi (ys (C.bs + cb) C.ds)) (wts C.den (ys (C.bs + cb) C.ds)) C.dn 1 C.n)
      (evT (pts lo hi (ys (C.bs + cb) C.ds)) (wts C.den (ys (C.bs + cb) C.ds)) C.dn 2 C.n) t.c0 t.c1 t.c2 (dif vx (ys (C.bs + cb) C.ds).x3 t.j)
      (dif vy (ys (C.bs + cb) C.ds).x3 t.j) (dif vz (ys (C.bs + cb) C.ds).x3 t.j)) = true)
    {x : V5 ℝ} (hx : In' C.den lo hi x) {k : ℕ} (hk : k < 7) : 0 ≤ (C.nR x ⨯₃ t.c) ⬝ᵥ (vN t.j - vN k) := by
  set K := ctx hC hl hh (C.bs + cb) C.ds hx with hK
  have n0 : Rep K C.dn (sumT C.n) (evT K.P K.Q C.dn 0 C.n) (C.nR x 0) := Rep.evT 0 hC.n
  have n1 : Rep K C.dn (sumT C.n) (evT K.P K.Q C.dn 1 C.n) (C.nR x 1) := Rep.evT 1 hC.n
  have n2 : Rep K C.dn (sumT C.n) (evT K.P K.Q C.dn 2 C.n) (C.nR x 2) := Rep.evT 2 hC.n
  rw [tri_eq] at hp
  refine Rep.digits (K := K) (d := C.dn) (b := C.bs + cb) (by have := hC.bs0; omega) hC.d3 hC.d4 rfl (fun k => Rep.triZ n0 n1 n2 hs k) ?_ hp hk
  have e' : C.bs + cb - 1 = C.bs - 1 + cb := by have := hC.bs0; omega
  rw [Ctx.m_eq, e', pow_add]
  calc _ = 588 * sumT C.n * mu C.B C.dn * 2 ^ cb := by show _ * mu C.B C.dn = _; ring
    _ ≤ Ks (sumT C.n) * mu C.B C.dn * 2 ^ cb := by
      refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
      show _ ≤ 2048 * sumT C.n + 1; omega
    _ < _ := Nat.mul_lt_mul_of_pos_right hC.bs (Nat.two_pow_pos _)

theorem big_pos {cb : ℕ} {N : ℤ} {F : V5 ℝ → ℝ} (hF : Cts F)
    (hN : ∀ x (hx : In' C.den lo hi x), Rep (ctx hC hl hh (C.bs + cb) C.ds hx) C.dn (2 * (sumT C.n * 2 ^ cb)) N (F x))
    (hp : big (mask (C.bs + cb) C.ds.size) (wt (pts lo hi (ys (C.bs + cb) C.ds)) (wts C.den (ys (C.bs + cb) C.ds)) C.dn) N = true)
    {x : V5 ℝ} (hx : In C.den lo hi x) : 0 < F x := by
  have h : 0 ≤ 1024 * F x - 1 := by
    refine closed_of_half (F := fun x => 1024 * F x - 1) (fun x z => ((continuous_const.mul (hF x z)).sub continuous_const)) hC.den (fun x hx => ?_) hx
    have h1 := ((hN x hx).smul (1024 : ℤ)).sub (Rep.wt0 (K := ctx hC hl hh (C.bs + cb) C.ds hx) (d := C.dn))
    have h2 := Rep.nonneg (d' := C.ds) (b := C.bs + cb) (by have := hC.bs0; omega) (dn_le hC) rfl h1 ?_ hp
    · simpa using h2
    · have e' : C.bs + cb - 1 = C.bs - 1 + cb := by have := hC.bs0; omega
      rw [Ctx.m_eq, e', pow_add]
      refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right hC.bs (Nat.two_pow_pos cb))
      show ((1024 : ℤ).natAbs * (2 * (sumT C.n * 2 ^ cb)) + 1) * mu C.B C.dn ≤ (2048 * sumT C.n + 1) * mu C.B C.dn * 2 ^ cb
      rw [mul_right_comm]
      refine Nat.mul_le_mul_right _ ?_
      have : 1 ≤ 2 ^ cb := Nat.one_le_two_pow
      calc _ = 2048 * sumT C.n * 2 ^ cb + 1 := by norm_num; ring
        _ ≤ 2048 * sumT C.n * 2 ^ cb + 2 ^ cb := by omega
        _ = _ := by ring
  linarith

theorem cross1_iff {cb : ℕ} : ∀ {L : List (List Contact)}, (∀ l ∈ L, ∀ t ∈ l, t.Small cb) →
    cross1 (mask (C.bs + cb) C.ds.size) (evT (pts lo hi (ys (C.bs + cb) C.ds)) (wts C.den (ys (C.bs + cb) C.ds)) C.dn 0 C.n)
      (evT (pts lo hi (ys (C.bs + cb) C.ds)) (wts C.den (ys (C.bs + cb) C.ds)) C.dn 1 C.n)
      (evT (pts lo hi (ys (C.bs + cb) C.ds)) (wts C.den (ys (C.bs + cb) C.ds)) C.dn 2 C.n)
      (wt (pts lo hi (ys (C.bs + cb) C.ds)) (wts C.den (ys (C.bs + cb) C.ds)) C.dn) L = true →
    ∀ {x : V5 ℝ}, In C.den lo hi x → ∃ l ∈ L, ∃ t ∈ l, C.nR x ⨯₃ t.c ≠ 0
  | [], _, h, _, _ => absurd h (by simp [cross1])
  | [] :: L, hs, h, x, hx => by
    obtain ⟨l, h1, h2⟩ := cross1_iff (L := L) (fun l hl => hs l (List.mem_cons_of_mem _ hl)) h hx
    exact ⟨l, List.mem_cons_of_mem _ h1, h2⟩
  | (t :: l) :: L, hs, h, x, hx => by
    refine ⟨_, List.mem_cons_self, t, List.mem_cons_self, fun h0 => ?_⟩
    obtain ⟨c0, c1, c2⟩ := hs _ List.mem_cons_self t List.mem_cons_self
    have r : ∀ (k k' : ℕ) (a b : ℤ), a.natAbs ≤ 2 ^ cb → b.natAbs ≤ 2 ^ cb → ∀ x (hx : In' C.den lo hi x),
        Rep (ctx hC hl hh (C.bs + cb) C.ds hx) C.dn (2 * (sumT C.n * 2 ^ cb))
          (Local.crs (evT (pts lo hi (ys (C.bs + cb) C.ds)) (wts C.den (ys (C.bs + cb) C.ds)) C.dn k C.n)
            (evT (pts lo hi (ys (C.bs + cb) C.ds)) (wts C.den (ys (C.bs + cb) C.ds)) C.dn k' C.n) a b) (b * evTR x k C.n - a * evTR x k' C.n) := by
      intro k k' a b ha hb x hx
      have a1 := (Rep.evT (K := ctx hC hl hh (C.bs + cb) C.ds hx) k hC.n).smul' hb
      have a2 := (Rep.evT (K := ctx hC hl hh (C.bs + cb) C.ds hx) k' hC.n).smul' ha
      have comm : ∀ a b : ℤ, Int.mul a b = Int.mul b a := Int.mul_comm
      unfold Local.crs
      rw [comm _ b, comm _ a]
      exact (a1.sub a2).mono (by apply le_of_eq; ring)
    have ct : ∀ (k k' : ℕ) (a b : ℤ), Cts fun x => b * evTR x k C.n - a * evTR x k' C.n := fun k k' a b x z =>
      (continuous_const.mul (cts_evTR k C.n x z)).sub (continuous_const.mul (cts_evTR k' C.n x z))
    have ct' : ∀ (k k' : ℕ) (a b : ℤ), Cts fun x => -(b * evTR x k C.n - a * evTR x k' C.n) := fun k k' a b x z => (ct k k' a b x z).neg
    have e0 := congrFun h0 0
    have e1 := congrFun h0 1
    have e2 := congrFun h0 2
    simp [crossProduct, Contact.c, Chart.nR] at e0 e1 e2
    simp only [cross1, Bool.or_eq_true] at h
    rcases h with (h | h) | (h | h) | (h | h)
    · have := big_pos hC hl hh (ct 1 2 _ _) (r 1 2 _ _ c1 c2) h hx; linarith
    · have := big_pos hC hl hh (ct' 1 2 _ _) (fun x hx => (r 1 2 _ _ c1 c2 x hx).neg) h hx; linarith
    · have := big_pos hC hl hh (ct 2 0 _ _) (r 2 0 _ _ c2 c0) h hx; linarith
    · have := big_pos hC hl hh (ct' 2 0 _ _) (fun x hx => (r 2 0 _ _ c2 c0 x hx).neg) h hx; linarith
    · have := big_pos hC hl hh (ct 0 1 _ _) (r 0 1 _ _ c0 c1) h hx; linarith
    · have := big_pos hC hl hh (ct' 0 1 _ _) (fun x hx => (r 0 1 _ _ c0 c1 x hx).neg) h hx; linarith

end

/-! ### The leaf -/

/-- The contacts with their powers of `s`. -/
def flat : ℕ → List (List Contact) → List (ℕ × Contact)
  | _, [] => []
  | e, l :: L => l.map (fun t => (e, t)) ++ flat (e + 1) L

theorem mem_flat : ∀ {L : List (List Contact)} {e : ℕ} {a : ℕ × Contact}, a ∈ flat e L → ∃ l ∈ L, a.2 ∈ l
  | [], _, _, h => absurd h List.not_mem_nil
  | l :: L, e, a, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨t, h1, rfl⟩ := List.mem_map.mp h
      exact ⟨l, List.mem_cons_self, h1⟩
    · obtain ⟨l', h1, h2⟩ := mem_flat h
      exact ⟨l', List.mem_cons_of_mem _ h1, h2⟩

theorem flat_mem : ∀ {L : List (List Contact)} (e : ℕ) {l : List Contact} {t : Contact}, l ∈ L → t ∈ l → ∃ e', (e', t) ∈ flat e L
  | [], _, _, _, h, _ => absurd h List.not_mem_nil
  | l' :: L, e, l, t, h, ht => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨e, List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)⟩
    · obtain ⟨e', h'⟩ := flat_mem (e + 1) h ht
      exact ⟨e', List.mem_append_right _ h'⟩

theorem psumR_flat (f : Contact → ℝ) (s : ℝ) : ∀ (L : List (List Contact)) (e : ℕ), psumR f s e L = ((flat e L).map fun a => s ^ a.1 * f a.2).sum
  | [], _ => rfl
  | l :: L, e => by
    have : ∀ l : List Contact, s ^ e * csumR f l = ((l.map fun t => (e, t)).map fun a => s ^ a.1 * f a.2).sum := fun l => by
      induction l with
      | nil => simp [csumR]
      | cons t l ih => simp only [csumR, List.map_cons, List.sum_cons, ← ih]; ring
    rw [flat, List.map_append, List.sum_append, ← psumR_flat f s L (e + 1), ← this]; rfl

theorem bal_flat (n : Fin 3 → ℝ) (s : ℝ) : ∀ {L : List (List Contact)} (e : ℕ), (∀ l ∈ L, (l.map Contact.c).sum = 0) →
    ((flat e L).map fun a => s ^ a.1 • (n ⨯₃ a.2.c)).sum = 0
  | [], _, _ => rfl
  | l :: L, e, h => by
    have : ∀ l : List Contact, ((l.map fun t => (e, t)).map fun a => s ^ a.1 • (n ⨯₃ a.2.c)).sum = s ^ e • (n ⨯₃ (l.map Contact.c).sum) := fun l => by
      induction l with
      | nil => simp
      | cons t l ih => simp only [List.map_cons, List.sum_cons, ih, map_add, smul_add]
    rw [flat, List.map_append, List.sum_append, this, h l List.mem_cons_self, bal_flat n s (e + 1) fun l' h' => h l' (List.mem_cons_of_mem _ h')]
    simp

theorem gR_nonneg {n : Fin 3 → ℝ} {q : ℝ} {u : Fin 3 → ℝ} (h : Cell n q u) : 0 ≤ gR n q u := by
  have := h.mirror 1
  simp [mir, crossProduct, dotProduct, Fin.sum_univ_three] at this
  unfold gR
  nlinarith [this]

/-- **The leaf is correct.** -/
theorem leaf_good {C : Chart} (hC : C.Good) {lo hi : V5 ℤ} (hl : InB C.B lo) (hh : InB C.B hi) {cb l0 l1 : ℕ} {L : List (List Contact)}
    (h : leafOk C cb l0 l1 L lo hi = true) {x : V5 ℝ} (hx : In C.den lo hi x) (hs : 0 < x.x0) (hr : 0 ≤ x.x2 ^ C.r) (hn : C.nR x ≠ 0)
    (hcell : Cell (C.nR x) C.q (C.uR x)) : Good (C.nR x) C.q (C.uR x) := by
  unfold leafOk count at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4, ⟨h5, h6⟩, h7, h8⟩ := h
  have hlen : ∀ l ∈ L, l.length ≤ 64 := fun l hl => Nat.le_of_ble_eq_true (allL_iff h2 l hl)
  have hbal : ∀ l ∈ L, (l.map Contact.c).sum = 0 := fun l hl => by
    have := bal_iff (allL_iff h3 l hl)
    have e : ![((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ)] = 0 := by funext i; fin_cases i <;> simp
    rwa [e, zero_add] at this
  have hsup := fun l hl t ht => allC_iff (allL_iff h7 l hl) t ht
  simp only [sup, Bool.and_eq_true] at hsup
  have hsm : ∀ l ∈ L, ∀ t ∈ l, t.Small cb := fun l hl t ht =>
    ⟨Nat.le_of_ble_eq_true (hsup l hl t ht).1, Nat.le_of_ble_eq_true (hsup l hl t ht).2.1, Nat.le_of_ble_eq_true (hsup l hl t ht).2.2.1⟩
  -- the supports
  have hS : ∀ l ∈ L, ∀ t ∈ l, ∀ k < 7, 0 ≤ (C.nR x ⨯₃ t.c) ⬝ᵥ (vN t.j - vN k) := by
    intro l hl' t ht k hk
    refine closed_of_half (F := fun x => (C.nR x ⨯₃ t.c) ⬝ᵥ (vN t.j - vN k)) (fun x z => ?_) hC.den
      (fun x hx => support_nonneg hC hl hh (hsm l hl' t ht) (hsup l hl' t ht).2.2.2 hx hk) hx
    have n0 := cts_nR C x z 0; have n1 := cts_nR C x z 1; have n2 := cts_nR C x z 2
    simp only [dotProduct, Fin.sum_univ_three, crossProduct, LinearMap.mk₂_apply, Matrix.cons_val]
    fun_prop
  -- the inequality
  have hI : 0 ≤ C.ineqR l0 l1 L x := by
    refine closed_of_half (F := C.ineqR l0 l1 L) (fun x z => ?_) hC.den (fun x hx => ineq_nonneg hC hl hh h5 h6 h1 hlen hsm h8 hx) hx
    have s0 : Continuous fun ε => (seg x z ε).x0 := by unfold seg; fun_prop
    have s2 : Continuous fun ε => (seg x z ε).x2 := by unfold seg; fun_prop
    unfold Chart.ineqR
    refine (cts_psumR (fun t => cts_cvR (cts_nR C x z) (cts_uR C x z) _ t) s0 L 0).sub ?_
    split_ifs
    · have n0 := cts_nR C x z 0; have n1 := cts_nR C x z 1; have n2 := cts_nR C x z 2
      have u0 := cts_uR C x z 0; have u1 := cts_uR C x z 1; have u2 := cts_uR C x z 2
      unfold gR; fun_prop
    · exact continuous_const
  have hV : 0 ≤ psumR (cvR (C.nR x) C.q (C.uR x)) x.x0 0 L := by
    unfold Chart.ineqR at hI
    have : 0 ≤ if C.mir = true then ((l0 : ℝ) + l1 * x.x2 ^ C.r) * gR (C.nR x) C.q (C.uR x) else 0 := by
      split_ifs
      · exact mul_nonneg (by positivity) (gR_nonneg hcell)
      · exact le_rfl
    linarith
  -- one of the directions is not 0
  have hN : ∃ l ∈ L, ∃ t ∈ l, C.nR x ⨯₃ t.c ≠ 0 := by
    unfold nonzero at h4
    rw [Bool.or_eq_true] at h4
    rcases h4 with h4 | h4
    · exact nontriv_iff hn h4
    · exact cross1_iff hC hl hh hsm h4 hx
  -- the contacts
  set f := flat 0 L with hf
  have sum' : ∀ {M : Type} [AddCommMonoid M] (g : ℕ × Contact → M), ∑ i : Fin f.length, g f[i] = (f.map g).sum := fun g => Fin.sum_univ_fun_getElem f g
  refine good_of_contacts (ι := Fin f.length) (fun i => C.nR x ⨯₃ f[i].2.c) (fun i => x.x0 ^ f[i].1) (fun i => (C.nR x ⨯₃ f[i].2.c) ⬝ᵥ vN f[i].2.j)
    (fun i => ix f[i].2.i) ?_ (fun i => (pow_pos hs _).le) ?_ ?_ ?_ ?_
  · intro i; rw [dotProduct_comm]; exact dot_self_cross _ _
  · rw [sum' fun a => x.x0 ^ a.1 • (C.nR x ⨯₃ a.2.c)]; exact bal_flat _ _ 0 hbal
  · obtain ⟨l, h9, t, h10, h11⟩ := hN
    obtain ⟨e, he⟩ := flat_mem 0 h9 h10
    obtain ⟨i, hi, hi'⟩ := List.getElem_of_mem he
    refine ⟨⟨i, hi⟩, pow_pos hs _, ?_⟩
    show C.nR x ⨯₃ f[i].2.c ≠ 0
    rw [show f[i] = (e, t) from hi']; exact h11
  · intro i j
    obtain ⟨l, h9, h10⟩ := mem_flat (List.getElem_mem i.2 : f[i] ∈ f)
    have := hS l h9 _ h10 j j.2
    have e : vN (j : ℕ) = vR j := by rw [vN_eq]; congr 1; unfold ix; rw [dite_eq_left j.2]
    rw [e, dotProduct_sub] at this
    exact sub_nonneg.mp this
  · rw [sum' fun a => x.x0 ^ a.1 * ((C.nR x ⨯₃ a.2.c) ⬝ᵥ vN a.2.j), sum' fun a => x.x0 ^ a.1 * ((C.nR x ⨯₃ a.2.c) ⬝ᵥ turn C.q (C.uR x) (vR (ix a.2.i)))]
    rw [psumR_flat] at hV
    have key : ∀ f : List (ℕ × Contact), (f.map fun a => x.x0 ^ a.1 * cvR (C.nR x) C.q (C.uR x) a.2).sum =
        (f.map fun a => x.x0 ^ a.1 * ((C.nR x ⨯₃ a.2.c) ⬝ᵥ turn C.q (C.uR x) (vR (ix a.2.i)))).sum -
          qsq C.q (C.uR x) * (f.map fun a => x.x0 ^ a.1 * ((C.nR x ⨯₃ a.2.c) ⬝ᵥ vN a.2.j)).sum := by
      intro f
      induction f with
      | nil => simp
      | cons a f ih =>
        have e : cvR (C.nR x) C.q (C.uR x) a.2 = (C.nR x ⨯₃ a.2.c) ⬝ᵥ turn C.q (C.uR x) (vR (ix a.2.i)) -
            qsq C.q (C.uR x) * ((C.nR x ⨯₃ a.2.c) ⬝ᵥ vN a.2.j) := by
          rw [← vN_eq]; unfold cvR
          generalize turn C.q (C.uR x) (vN a.2.i) = X
          generalize qsq C.q (C.uR x) = D
          generalize vN a.2.j = v
          generalize C.nR x = n
          generalize a.2.c = c
          simp [dotProduct, Fin.sum_univ_three, crossProduct]; ring
        simp only [List.map_cons, List.sum_cons, ih, e]; ring
    rw [key] at hV
    linarith

end CompactSeptopert.Local

end
