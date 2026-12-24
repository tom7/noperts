# make_modules.py DATA OUT LIMIT CHECK
# CHECK: MinimalityExtra/FamilyCubeCheck.lean. DATA: a directory with one file X_Y_Z.txt for each cube, written by write-kernel-data.cc. OUT: the directory SeptopertFamilyKernel.
# Writes one module for each cube to OUT/Cubes, and OUT/Theorem.lean. A cube with more than LIMIT characters of data is cut into parts of at most 5/6 LIMIT: each part has all
# 32 trees, but the leaves of the other parts are replaced by `skip`. Theorem.lean puts the parts together with `Parts.merge`.
import os, re, sys
sys.setrecursionlimit(100000)
data, out = sys.argv[1:3]
limit = int(sys.argv[3])
tok = re.compile(r'\(|\)|\.[lc]|0x[0-9a-f]+|\d+')

def parse(s):
    ts = tok.findall(s); p = 0
    def tree():
        nonlocal p
        if ts[p] == '(':
            p += 1; t = tree(); assert ts[p] == ')'; p += 1
            return t
        k, d = ts[p], ts[p + 1]; p += 2
        return (d,) if k == '.l' else (d, tree(), tree())
    t = tree(); assert p == len(ts)
    return t

def show(t, top=False):
    if t is None: return '.skip'
    s = f'.l {t[0]}' if len(t) == 1 else f'.c {t[0]} {show(t[1])} {show(t[2])}'
    return s if top else f'({s})'

def pick(t, part, count):
    """The tree with only the leaves of one part; count = [number of the next leaf]."""
    if len(t) == 1:
        count[0] += 1
        return t if part[count[0] - 1] else None
    a = pick(t[1], part, count); b = pick(t[2], part, count)
    return None if a is None and b is None else (t[0], a, b)

def leaves(t): return [len(t[0])] if len(t) == 1 else leaves(t[1]) + leaves(t[2])

HEAD = """module

public import SeptopertFamilyKernel.Check

/-!
# The cube with the centre `(%s)`%s

Written by `generator/make_modules.py`.
-/

@[expose] public section

namespace NearSept.Kernel.%s
set_option maxRecDepth 100000

def H : List (List KHold) := [
%s]

def trees : List KTree := [
%s]

theorem ok : cubeOK (Cube.member %s) H 1 trees = true := by decide +kernel

end NearSept.Kernel.%s
"""
def write(name, at, note, H, T):
    open(f'{out}/Cubes/{name}.lean', 'w').write(HEAD % (at, note, name, H, ',\n'.join('  ' + show(t, True) for t in T), f'⟨{at}⟩', name))

check = open(sys.argv[4]).read()   # MinimalityExtra/FamilyCubeCheck.lean: the order of the centres
cs = re.findall(r'⟨(-?\d+), (-?\d+), (-?\d+)⟩', check[check.index('def centres'):])
assert len(cs) == 49
os.makedirs(out + '/Cubes', exist_ok=True)
names = []; mods = []; claims = ''
for n, c in enumerate(cs):
    name = 'C%02d' % (n + 1); names.append(name); at = ', '.join(c)
    P = open(f'{data}/{"_".join(c)}.txt').read().split('\n%\n'); H = P[0]; T = [parse(s) for s in P[1:33]]; assert len(T) == 32
    w = [x for t in T for x in leaves(t)]; k = 1 if sum(w) <= limit else -(-sum(w) // (limit * 5 // 6))
    if k == 1:
        subs = [name]; write(name, at, '', H, T)
    else:
        where = []; a = 0; subs = [name + chr(97 + j) for j in range(k)]
        for x in w: where.append(min(k - 1, a * k // sum(w))); a += x
        for j, sub in enumerate(subs):
            cnt = [0]; write(sub, at, f', part {j + 1} of {k}', H, [pick(t, [q == j for q in where], cnt) for t in T])
    mods += subs
    one = lambda sub: f'(Parts.of_cubeOK (by decide +kernel) (by decide +kernel) {sub}.ok)'
    e = one(subs[0])
    for sub in subs[1:]: e = f'({e}.merge\n    {one(sub)})'
    claims += f'theorem {name}.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨{at}⟩) (1 + 2 * i) T :=\n  {e}.all (by decide +kernel)\n'

s = 'module\n\npublic import SeptopertFamilyKernel.Family\n' + ''.join(f'public import SeptopertFamilyKernel.Cubes.{n}\n' for n in mods)
s += '''
/-!
# Near a symmetric Nopert with the faces of the Septopert, only symmetric solids can be Noperts

The trees of the 49 cubes are tested by the kernel, so this theorem needs no hypothesis and no compiled program.
-/

@[expose] public section

namespace NearSept.Kernel
open NearSept.Cube
set_option maxRecDepth 100000

''' + claims + '''
end NearSept.Kernel

namespace MinimalityExtra
open NearSept NearSept.Cube

theorem septopertFamilyCubes_have_trees : ∀ c ∈ centres, ∀ i < 32, ∃ T : Kernel.KTree, T.full = true ∧ Kernel.Part (member c) (1 + 2 * i) T := by
  unfold centres
  simp only [List.forall_mem_cons]
  exact ⟨''' + ', '.join(f'Kernel.{n}.all' for n in names) + ''',
    fun _ h => absurd h List.not_mem_nil⟩

theorem septopertFamilyIsLocallyUnique : SeptopertFamilyIsLocallyUnique :=
  septopertFamilyIsLocallyUnique_of_served fun c hc _ ht => Kernel.oddServed_of_parts (septopertFamilyCubes_have_trees c hc) ht

/-- **All symmetric Noperts with the faces of the Septopert.** -/
theorem symmetricNopertsAreLocallyUnique : SymmetricNopertsAreLocallyUnique :=
  symmetricNopertsAreLocallyUnique_of_parts septopertFamilyCubes_have_trees

end MinimalityExtra
'''
open(out + '/Theorem.lean', 'w').write(s)
