# Noperts
Tom 7, 10 Oct 2026

This is a collection of formalized results about Noperts. 

A shape is said to be Rupert if it's possible to pass an exact copy of
the shape through itself. It's named after Prince Rupert's Cube, the
first famous demonstration that the cube can do this. Surprisingly,
most convex polyhedra *are* Rupert, and it was not known whether any
counterexamples even existed until 2025. We call a polyhedron that
is not Rupert a "Nopert," for Nope + Rupert.

You can learn more about Ruperts and Noperts in my 2025 SIGBOVIK
paper [*Some upsetting things about shapes (that we already knew)*](https://tom7.org/ruperts/ruperts.pdf) or the later YouTube video [*Rupert's Snub Cube and other Math Holes*](https://youtu.be/QH4MviUE0_s), or if you want a more
serious account, on [Wikipedia](https://en.wikipedia.org/wiki/Prince_Rupert%27s_cube).

The results in this repository:
* A Lean proof that the following classic solids are Nopert:
  * [Snub Dodecahedron](snub-dodecahedron.md) (Archimedean solid)
  * [Pentagonal Hexecontahedron](pentagonal-hexecontahedron.md) (Catalan; dual of the SD)
  * [Deltoidal Hexecontahedron](deltoidal-hexecontahedron.md) (Catalan)
  * [Snub Cube](snub-cube.md) (Archimedean)

Elsewhere there are claimed proofs or verifications that the rhombicosidodecahedron<sup>[[1]](https://github.com/oscardssmith/Nopert.jl), [[2]](https://github.com/bence-hervay/nopert-rid), [[3]](https://github.com/dwrensha/Rupert.lean)</sup> is Nopert, and we have solutions for the rest of the Platonic, Archimedean and Catalan solids. So this classifies all of the P/A/C solids at last!

* A Lean proof that my nopert [candidate #231](nopert231.md) is indeed a Nopert. This looks visually identical to the solid I showed in my video (#214) and conjectured to be Nopert, but fixes the problem that [#214 is actually Rupert](https://youtu.be/XFeKRSN9l9w)!
* The description and proof of the <b>[Septopert](septopert.md)</b>, a new 7-vertex Nopert. This is the smallest known Nopert.
* A Lean proof that this is also [the smallest possible](minimality.md); every convex polyhedron with six or fewer vertices is Rupert. Every seven-vertex nopert is simplicial, like the Septopert (10 faces).

Formerly, we called these proofs "verifications" because they involved external data files that were checked by a program that we proved correct. Due to recent technology, we now just have plain ol' kernel-checked Lean theorems here (see the history section below). The proofs have some embedded data which exhaust a modest-size case analysis. These are found by included [C++ code](search/). The C++ code does not need to be trusted; its output is checked by the Lean kernel. You could use the tools to prove new noperts, perhaps. The proof techniques are described in [How the Nopert proofs work](nopert-proof.md).

## The Septopert

![The Septopert, spinning around with confidence](web/septopert.gif)

This is the Septopert, a minimal Nopert by vertex count (seven). It has
very nice integer coordinates:

```
(-7,  7,  7)
( 7, -7,  7)
( 7,  7, -7)
( 3, -4, -4)
(-4,  3, -4)
(-4, -4,  3)
( 7,  7,  7)
```

It has three-fold symmetry, so you see the same numbers over and over.
And they are all 7s (3 + 4 = 7)!

The Lean statement (`proof/Septopert/Vertices.lean`) is about exactly these
points, and the vertices in the [STL file](web/septopert.stl) are exact.

- Symmetry: C3v, with the 3-fold axis along (1, 1, 1).
- Combinatorics: 10 triangular faces, vertex degrees 5,5,5 (0–2), 4,4,4
  (3–5) and 3 (vertex 6). Using the terminology of Johnson solids (though
  it is not one), it is a gyroelongated triangular pyramid (by analogy with
  J10 and J11).
- Viewed down the axis from the small face: A Triforce, exactly. Triangle
  3-4-5 projects onto the medial triangle of 0-1-2, and vertex 6 is hidden
  behind the center.
- The apex, vertex 6, is a cube corner: its three edges are exactly
  perpendicular.
- Its integer coordinates are the smallest possible for a nopert of this
  form: no nopert of the family can have all its integer coordinates in [-6, 6].

See the [Septopert page](septopert.md) for details. Other members of the
family we proved Nopert: [Septopert Classic](septopert-classic.md),
[SeptopertM18](septopert-m18.md) and [SeptopertM12](septopert-m12.md).

## Prints Nopert

Here is [septopert.stl](web/septopert.stl), a model you could 3D print.

## Side results

The repository contains side results about noperts that we discovered
while working on the minimality problem and beyond.

* The Rupert property naturally generalizes to n dimensions. Call an
  n-dimensional convex solid that does not have the hyper-Rupert
  property in n dimensions a **Nypert** (not-hyper-Rupert). We prove that
  Nyperts exist for every dimension greater than 2D. The Septopert
  witnesses 3D, and we have a six-vertex [4D Nypert](proof/Nopert4D.lean)
  (proved minimal), and a uniform construction for
  [5D and up](proof/NopertHighD.lean). As an exercise to remind me that I do
  not like writing Lean proofs by hand, we also have a formalization of
  the elementary result that all convex polygons are
  [2D-Rupert](proof/Rupert2D.lean).
* A nopert with acute dihedral angles, the [Chipped
  M18](chipped-m18.md). This is the [Septopert M18](septopert-m18.md)
  with three of its vertices chipped off symmetrically. This is the
  first known nopert with acute dihedral angles (81.95°). For a while
  we conjectured that acute angles were impossible (that they yield
  Rupert passages).
  
## Credits and brief history

This work builds heavily on the [Noperthedron formalization](https://github.com/jcreedcmu/Noperthedron) by Jason Reed, David Renshaw, and others. That is in turn a formalization of Jakob Steininger and Sergey Yurkevich's paper [*A convex polyhedron without Rupert's property*](https://arxiv.org/abs/2508.18475) ("SY25") which introduces the Noperthedron and its original verification.

AI: Embarrassingly much AI is involved here. David did the initial attempt at proving my "Candidate 214" (as well as some other unsolved solids). This required extending the mathematics to deal with non–point-symmetric solids, among other things. He used Sol 5.6 and Fable 5.0 for that. But he actually ended up discovering that my #214 [is Rupert](https://youtu.be/XFeKRSN9l9w). I picked it up from there with the goal of repairing #214 to redeem myself. Using Antigravity (Gemini 3.7 and 3.8 Flash) and Claude Code (Opus 5.5) I verified a repaired, identical-looking shape #231. This proof was not easy, and does use ideas from my [original attempt at proving the snub cube the first Nopert](https://youtu.be/QH4MviUE0_s) but you can tell how much of it is actually AI by the fact that I completed it while vacationing in Greece! It was briefly the smallest proven Nopert with 20 vertices and 27 faces.

Meanwhile we learned that earlier this year, Tony Zeng [proposed](https://arxiv.org/pdf/2604.26531) a much smaller solid (8 vertices) as a candidate Nopert. David was able to [verify it](https://github.com/dwrensha/StellatedTetrahedron/tree/main) in Lean using the improved machinery. 

This stood as the smallest proven Nopert for about one day. I had been simultaneously racing to verify a 7-vertex shape, now called [Septopert Classic](septopert-classic.md), that I found with computer search using my adversarial solvers. It is only just barely Nopert, so the proof required a large certificate (7 gigabytes of packed data). I verified that on Oct 9, taking about 4 hours on a 64-core behemoth. This shape belongs to a small family, the Septopert family. About a month later I found a member with small integer coordinates at a special position and proved that nopert as well ([SeptopertM18](septopert-m18.md)). Then a census of the whole family by integer height turned up an even smaller one, made of 7s, in a doubly special position. That one is now the canonical Septopert.

The natural question is then: Can we find a six-vertex Nopert? Or maybe we could prove that every tetrahedron is Rupert? Or every five-vertex solid? Starting from some ideas of Jason's from 2025 and I like to think some wise guidance from its academic advisor and taskmaster (me), Opus 5.5 was able to [prove this](minimality.md) in about a day (Lean kernel-only proof): All convex solids with six or fewer vertices are Rupert. That means that the Septopert is a minimal Nopert (by vertex count). We also proved that no 7-vertex noperts can exist with fewer than 10 faces, strengthening the minimality of the Septopert (there is no "better" shape with 7 vertices). This latter proof is a minor result but took over a month of effort from Opus 5.5/5.6, Fable 5.2, Gemini Carbon, and Astra 6.3. The original proof was about 1.9 million lines of Lean! We were able to simplify it down to merely "large" after the picture became clearer about the best techniques. We found a number of [side results](proof/MinimalityExtra.lean) on the way.

The original nopert proofs had two annoyances: They required large certificates that were too big to reasonably ship with the repository (so you needed to run C++ programs to reproduce them) and they were too big to reasonably check with the kernel (so you needed to instead perform a "verification" with Lean). This achieved a high standard of machine-checkability, but did require trusting the Lean compiler and runtime (similar to a proof that uses native_decide). It also made it awkward to use the theorems to derive other kernel-checked facts. After the initial verifications, we took several more passes over the pipeline to improve the efficiency of search, certificates, and verification.

David Renshaw pushed the efficiency further using OpenAI's Astra 6.3. His "Noperts Roundup" (now in [Rupert.lean](https://github.com/dwrensha/Rupert.lean)) managed to achieve modest-sized kernel proofs for the Archimedean and Catalan noperts. He nicely saved the honors of applying these techniques to the Septopert family. The proofs in this repository now absorb some of those same techniques. We have local [C++ code](search/README.md) for finding the certificates that these proofs use, but they are unnecessary unless you want to make a new proof for a new shape. As of December 26, 2026, all the results in this repository are now proved as normal kernel-checked proofs with nothing fancy going on at all.

## License

Lean code (proof/) is Apache 2.0. The C++ code (search/) is GPLv3
except where noted.

<center><img src="web/septopert-dry-salt-bed.jpg" width="868" height="549" alt ="Septopert Classic on the Dry Salt Bed"></center>
