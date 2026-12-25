"""far.txt (lines: f kind neg hexnumber) -> proof/CompactSeptopert/Cert.lean, on standard output"""
import sys
R = [l.split() for l in open(sys.argv[1])]
assert sorted((int(f), int(k), int(n)) for f, k, n, _ in R) == [(f, k, n) for f in range(3) for k in range(2) for n in range(2)]
b = lambda n: 'true' if int(n) else 'false'
o = ['''module

public import CompactSeptopert.Main

@[expose] public section

/-!
# The certificate

Twelve trees of boxes, one for each root box (made by `search/compact-septopert/far.cc` and `mkcert.py`). `isNopert_of_local`: with the local charts (`LocalOK k`) the
Septopert is a nopert.
-/

namespace CompactSeptopert

set_option maxRecDepth 100000
''']
for f, k, n, h in R:
    o.append(f'/-- Face {f}, kind {k}, {"negative" if int(n) else "positive"} sign. -/\ntheorem check_{f}{k}{n} : check {f} {k} {b(n)} 40\n    {h} = true := by\n  decide +kernel\n')
o.append('''/-- **The Septopert is a nopert, if the local charts are correct.** -/
theorem isNopert_of_local (hloc : ∀ k, LocalOK k) : IsNopert Septopert.intVerts :=
  isNopert_of_checks hloc fun f kind hk neg => by
    interval_cases kind <;> fin_cases f <;> cases neg''')
R.sort(key=lambda r: (int(r[1]), int(r[0]), int(r[2])))
for f, k, n, h in R: o.append(f'    · exact ⟨_, _, check_{f}{k}{n}⟩')
o.append('\nend CompactSeptopert\n\nend')
print('\n'.join(o))
