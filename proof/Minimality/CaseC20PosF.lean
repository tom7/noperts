module

public import Minimality.CaseC20Pos
public import Minimality.CaseC20Bridge

@[expose] public section

/-!
# Type 20, acute case (c): the positivity facts of a frame (dedup H12)

`Shape20.pos_facts` plus the four frame facts `0 < a11 - a12`, `0 < a22 - a12`, `0 < a12`, `0 < gg`:
`obtain ⟨hal, hbe, hga, hde, htp, htm, hsp, hsm, hhp, hhm, hkp, hkm, htp1, htm1, hsp1, hsm1, rp, rm⟩ :=
  F.pos_facts hα hβ`.
-/

namespace Minimality.CaseC20

open Minimality.CaseC09

theorem Frame20.pos_facts {x : Fin 7 → ℝ³} (F : Frame20 x) (hα : F.a12 < F.a11) (hβ : F.a12 < F.a22) :
    0 < F.a11 - F.a12 ∧ 0 < F.a22 - F.a12 ∧ 0 < F.a12 ∧ 0 < F.gg ∧
    0 < F.S.tp ∧ 0 < F.S.tm ∧ 0 < F.S.sp ∧ 0 < F.S.sm ∧ 0 < F.S.hp ∧ 0 < F.S.hm ∧ 0 < F.S.kp ∧ 0 < F.S.km ∧
    0 < 1 - F.S.tp ∧ 0 < 1 - F.S.tm ∧ 0 < 1 - F.S.sp ∧ 0 < 1 - F.S.sm ∧
    0 < F.S.hp * (1 - F.S.sp) - F.S.kp * (1 - F.S.tp) ∧ 0 < F.S.km * (1 - F.S.tm) - F.S.hm * (1 - F.S.sm) :=
  ⟨sub_pos.2 hα, sub_pos.2 hβ, F.A12_pos, F.g_pos, F.S.pos_facts⟩

end Minimality.CaseC20
