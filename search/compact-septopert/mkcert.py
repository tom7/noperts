"""far.txt (lines: chart 0 0 hexnumber) -> proof/CompactSeptopert/Cert.lean, on standard output"""
import sys
R = [(int(l.split()[0]), l.split()[-1]) for l in open(sys.argv[1])]
assert [c for c, _ in R] == [0, 1, 2, 3]
print('''module

public import CompactSeptopert.Main

@[expose] public section

/-!
# The certificate

Four trees of boxes, one for each chart of the quaternion (made by `search/compact-septopert/far.cc` and `mkcert.py`). `isNopert_of_local`: with the local charts
(`LocalOK k`) the Septopert is a nopert.
-/

namespace CompactSeptopert

set_option maxRecDepth 100000
''')
for c, h in R:
    print(f'/-- Chart {c}. -/\ntheorem check_{c} : check {c} 48\n    {h} = true := by\n  decide +kernel\n')
print('''/-- **The Septopert is a nopert, if the local charts are correct.** -/
theorem isNopert_of_local (hloc : ∀ k, LocalOK k) : IsNopert verts :=
  isNopert_of_checks hloc fun c hc => by
    interval_cases c''')
for c, _ in R: print(f'    · exact ⟨_, _, check_{c}⟩')
print('\nend CompactSeptopert\n\nend')
