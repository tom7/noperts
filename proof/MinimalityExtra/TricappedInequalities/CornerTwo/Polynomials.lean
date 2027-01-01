module

public import MinimalityExtra.TricappedInequalities.KroneckerBoxSound

/-!
# The polynomials of the tests at the second corner

The variables are `x = (1 - s) / (r q)`, `q`, `r`. All numbers of the problem that depend only on `q`, `r`,
`s` are polynomials in them. The fourth variable of
`Poly4` does not occur, so the boxes are divided only in the other three directions.
-/

@[expose] public section

namespace SecondCorner

open KroneckerBoxCheck Poly4

/-! ### Divisions of the cube in three directions -/

/-- The next one of the three variables. -/
def next3 : Ix → Ix
  | .a => .b
  | .b => .c
  | .c => .a
  | .d => .a

/-- The test for all leaves. The boxes are divided in the order `a, b, c, a, ...`. -/
def check3 (gs : List Goal) : Tree4 → Ix → Box → Bool
  | .L k, _, B => allPos (pick gs k).n B (pick gs k).l
  | .N s t, i, B => check3 gs s (next3 i) (B.lo i) && check3 gs t (next3 i) (B.hi i)

theorem check3_sound {gs : List Goal} {x : Ix → ℝ} (h0 : ∀ i, 0 < x i) :
    ∀ (T : Tree4) (i : Ix) (B : Box), check3 gs T i B = true → B.Mem x → ∃ k, ∀ t ∈ (pick gs k).l, 0 < t.val x
  | .L k, _, _, h, hx => ⟨k, allPos_sound h hx h0⟩
  | .N s t, i, B, h, hx => by
    simp only [check3, Bool.and_eq_true] at h
    exact (hx.split i).elim (check3_sound h0 s _ _ h.1) (check3_sound h0 t _ _ h.2)

/-! ### The polynomials -/

/-- The numbers of the problem. -/
def pq : Poly4 := var .b
@[inherit_doc pq] def pr : Poly4 := var .c
@[inherit_doc pq] def one : Poly4 := num 1
@[inherit_doc pq] def ph : Poly4 := var .a * (pr * pq)
@[inherit_doc pq] def ps : Poly4 := one - ph
@[inherit_doc pq] def pb : Poly4 := ph + pr * ps
@[inherit_doc pq] def pJ : Poly4 := pr * ps + pq
@[inherit_doc pq] def pG : Poly4 := pr + pq * (one - pr)
@[inherit_doc pq] def pl : Poly4 := pq * (one - var .a * pr)
@[inherit_doc pq] def pH : Poly4 := pl + pr * ph
@[inherit_doc pq] def pd : Poly4 := pr * (var .a * pq + (one - pq))
@[inherit_doc pq] def pm : Poly4 := pq * (ps - var .a * pr)

/-- The difference that is not positive in the region. -/
def wall : Poly4 := ps * pd - pb * pr
/-- The tests, for the bound `i` of `e`. -/
def pV (i : Poly4) : Poly4 := (ps + (pb + i)) * pm - ps * i
@[inherit_doc pV] def pR (i : Poly4) : Poly4 := pq * pb * pm - pr * pl * ps * i
@[inherit_doc pV] def pK (c : ℕ) (i : Poly4) : Poly4 := num c * (pb * (pb + i) * pm - i * (ps * ps) * pH) - i * (ps * ps)
@[inherit_doc pV] def pZ (c : ℕ) (i : Poly4) : Poly4 := pJ * pV i + (num c - one) * pR i
@[inherit_doc pV] def pf (i : Poly4) : Poly4 := pb * pG - i * pl * pr
@[inherit_doc pV] def pFa (i : Poly4) : Poly4 := num 4 * (pr * ph) * pf i - i * pl * ((pq + pr * ph) * (pq + pr * ph))
@[inherit_doc pV] def pFb (i : Poly4) : Poly4 := pd * pf i - i * pl * (pH * pr)
@[inherit_doc pV] def pC (i : Poly4) : Poly4 := pb * (pb + pm) * pG - (i - pm) * (pb * pl * (pG + pr) + ps * (one - pb) * pG)
@[inherit_doc pV] def pCd (i : Poly4) : Poly4 := pd * (pb * (pb + pm) * pG) + (i - pm) * (ps * (pr * pb - pd) * pG - pr * (pb * pl * (pG + pr)))

/-- The lists: one of them is positive at every point. -/
def lists : List Goal :=
  [⟨⟨2, 2, 3, 0⟩, [wall]⟩,
   ⟨⟨3, 4, 4, 0⟩, [pV ps, pR ps]⟩, ⟨⟨4, 4, 5, 0⟩, [pV ps, pK 8 ps, pZ 8 ps]⟩, ⟨⟨4, 4, 5, 0⟩, [pV ps, pK 16 ps, pZ 16 ps]⟩,
   ⟨⟨4, 4, 6, 0⟩, [pFa ps, pV ps]⟩, ⟨⟨3, 3, 5, 0⟩, [pFb ps, pV ps]⟩, ⟨⟨4, 5, 6, 0⟩, [pFa ps, pC ps, pCd ps]⟩, ⟨⟨3, 5, 6, 0⟩, [pFb ps, pC ps, pCd ps]⟩,
   ⟨⟨2, 4, 3, 0⟩, [pV pq, pR pq]⟩, ⟨⟨3, 4, 5, 0⟩, [pV pq, pK 8 pq, pZ 8 pq]⟩, ⟨⟨3, 4, 5, 0⟩, [pV pq, pK 16 pq, pZ 16 pq]⟩,
   ⟨⟨3, 4, 5, 0⟩, [pFa pq, pV pq]⟩, ⟨⟨2, 4, 4, 0⟩, [pFb pq, pV pq]⟩, ⟨⟨3, 5, 6, 0⟩, [pFa pq, pC pq, pCd pq]⟩, ⟨⟨3, 5, 6, 0⟩, [pFb pq, pC pq, pCd pq]⟩]

end SecondCorner
