# How the Nopert proofs work

To prove that a solid is Rupert, you show one way to pass it through itself.
To prove that it's a Nopert, you have to rule out *every* way. This page
explains how we do that, and where the ideas come from. Each solid's own page
says what is special about it.

The proofs all have the same shape:

1. Describe all the ways to try (the [poses](#poses)) with five numbers.
2. Cut the space of poses into boxes.
3. For each box, give a [short reason](#contacts) why no pose in it works.

This is the strategy of Jakob Steininger and Sergey Yurkevich's
[*A convex polyhedron without Rupert's property*](https://arxiv.org/abs/2508.18475)
("SY25"), the first proof that a Nopert exists. Their proof for the
Noperthedron has about 18 million boxes. The Septopert now needs about 3,000.
These are different solids, so that isn't a fair comparison, but our own first
proof for the Septopert also had tables with more than 700,000 rows. The main
difference is that each reason now covers a much larger box. The boxes and the
reasons are part of the Lean source, and Lean's kernel checks all of them.

## Poses

Suppose that the solid passes through a copy of itself. Look along the
direction of motion. Then you see two shadows of the same solid, and the
shadow of the moving copy (the *inner* one) is strictly inside the shadow of
the other (the *outer* one). So a passage is given by:

- the **view**: the direction from which we look at the outer solid (two numbers);
- the **rotation** of the inner solid relative to the outer one (three numbers);
- a **translation**, to slide the inner shadow to the right place.

We never search for the translation. The next section shows how it cancels.

SY25 has five numbers too, but uses them differently: two views, one for each
copy, and an angle. We use one view and one relative rotation, written as a
quaternion. The advantage is that the difficult poses, where the two copies
are nearly aligned, are now all in one place: where the rotation is close to
the identity.

## Contacts

Here are two shadows of the Septopert, at a pose from its actual certificate.
The inner solid (blue) is turned by about 39° relative to the outer one.

![Two placements of the inner shadow. In both of them, the distances by which three corners stick out add up to 8.8.](web/proof-contacts.svg)

On the left, three corners of the inner shadow stick out. Each dashed line
touches the outer shadow, and the thick segment shows how far a corner is
beyond it. Of course, that is only one placement. Perhaps the inner shadow
fits if we slide it?

It doesn't, and there is a simple reason. The three directions (weighted in
the right way) add up to zero. If you slide the inner shadow, some corners go
in and others go out, but *the weighted sum of the three distances stays the
same*. If the shadow fit, all three distances would be negative. The sum is
positive, so it never fits.

We call each pair of an inner corner and a direction a **contact**. For a
single pose, three contacts are always enough (this is Helly's theorem).
With a few more, one reason can sometimes cover a larger box. Nearly all the
boxes of the Septopert use between two and five.

*Where this comes from:* SY25's "global theorem" uses one corner and one
direction. That is enough for the Noperthedron, which is symmetric about its
center: for such solids one can assume that the translation is zero. The
Septopert and many others don't have this symmetry. David Renshaw formalized
the version with balanced directions in July 2026, when he worked on the snub
dodecahedron and candidate #214, and our first proofs used it too.

## From one pose to a box

A reason for one pose is not worth much, since there are infinitely many
poses. We want the same contacts to work for a whole box of them.

SY25 tests the middle of the box, and then bounds how fast everything can
change. That is safe, but it wastes a lot, so the boxes have to be small. We
test the *corners* of the box instead:

![Along one coordinate of the box, the highest outer corner is the maximum of several lines. The inner corner is a line above it.](web/proof-corners.svg)

When we change the view, the height of each corner (in the direction of a
contact) changes linearly. So the highest outer corner is a maximum of linear
functions: it can only bend upwards. If the inner corner is higher at both
ends, it is higher everywhere in between. It doesn't matter if a different
outer corner becomes the highest one along the way.

To make the heights linear, the direction of a contact has to turn with the
view in the right way. We choose a fixed vector *c* in space for each contact,
and use the direction *n* × *c*, where *n* is the view. This is always
perpendicular to the view. If the vectors *c* add up to zero, so do the
directions, for every view at once. And if *c* is parallel to an edge of the
solid, the two ends of this edge stay exactly tied, for every view.

The rotation is a bit more complicated, because its entries are quadratic in
the quaternion. But if the coefficients of the squares have the right sign,
the same argument works for each of its coordinates. In the end, a box is
excluded by checking 32 integers: four corners for the view times eight for
the rotation. The certificate only has to say which corners of the solid to
use, and the vectors *c*, which have small integer coordinates.

*Where this comes from:* Fixed directions for a whole box, and checking the
outer shadow only at the corner views, are from David Renshaw's
[Noperts Roundup](https://github.com/dwrensha/NopertsRoundup) (December
2026), which has kernel-only proofs for four of the solids below, and for the
rhombicosidodecahedron. In his balanced leaves the directions are the *n* × *c*
where the first coordinate of *c* is zero, and for the rotation he checks the
coefficients of a polynomial. (For solids with central symmetry he has another,
even simpler test.) What we added is to allow any *c*, and to check only the
corners for the rotation as well.

## Near the identity

If the rotation is the identity, the two shadows are the same. That isn't a
passage, since a shadow is not *strictly* inside itself. But close to the
identity, the shadows are almost the same, and the inner one sticks out by
almost nothing. A method that loses a fixed amount in each box needs smaller
and smaller boxes there, and never finishes.

SY25 has a second argument for these poses, the "local theorem": it finds
three corners that can't all move inwards at the same time. The proof then
needs both theorems, and it has to switch between them.

With the contacts above, we usually don't need a second argument. At the
identity, each contact compares a corner with itself, so the sum is exactly
zero, not just approximately. When we turn the inner solid a little, the sum
grows, and since nothing was rounded, this growth is all that counts. So a box can
*contain* the identity, and still be excluded by the same test.

![A square cut into boxes. They get smaller towards the middle, where four boxes contain the identity.](web/proof-boxes.svg)

This is a slice through the certificate of the Septopert, for one typical
view. Two of the three coordinates of the rotation vary, and the identity is
in the middle. The boxes get smaller towards it, but they don't go on
forever.

*Where this comes from:* The balanced leaves in Noperts Roundup also work for
boxes with the identity inside. There the rounding errors shrink with the
rotation; here the test is exact.

## Symmetries

The Septopert looks the same if you turn it by a third of a turn around its
axis. This is a gift and a problem.

![Left: a cube, one of whose twelve triangles is highlighted. Right: a circle of turns; a third of it, around 0 degrees, is highlighted.](web/proof-symmetry.svg)

The gift is that we only have to look at a part of the poses. On the left, the
directions of view are drawn on a cube. The mirrors of the Septopert cut its
surface into twelve triangles (six are on the back), and one of them is
enough. The problem is that a rotation by 120° gives exactly the same shadow
as the identity, so the inner shadow very nearly fits there as well.
Fortunately, such a pose is equivalent to one close to the identity. So of all
equivalent rotations, we only treat the smallest one. On the right, that's the
third of the circle around 0°.

We use this in two ways. A box without any smallest rotations needs no other
reason; there is one in the slice above, in gray. And we use it *inside* the
reason: a pose with the smallest rotation satisfies certain inequalities, and
a multiple of these can be added to the sum of the contacts. (If you know
linear programming, these are multipliers.) So the contacts don't have to
work for the whole box, only for the part of it that matters. In an early
experiment with the Septopert, this cut the number of boxes by more than half.

The more symmetric the solid, the fewer boxes. That's why the snub
dodecahedron, with 60 vertices and 60 rotations, takes about as many boxes as
the Septopert.

*Where this comes from:* SY25 uses the symmetry of the Noperthedron to limit
the views of both copies. Taking the smallest rotation is also what Noperts
Roundup does. We added the use of its inequalities inside the reasons.

## Special views

At a few views, even the exact test fails near the identity. For example, the
view may be perpendicular to a mirror of the solid, or run exactly along an
edge or a face. Then the sum of the contacts doesn't grow in proportion
to the rotation, but more slowly, and which contacts work depends on *how* you
approach the special view. The boxes would get smaller forever.

![Left: boxes that shrink without end towards a corner. Right: the same region in other coordinates, with five boxes.](web/proof-blowup.svg)

The remedy is to change the coordinates. Instead of the distance from the
special view and the size of the rotation, we use a common scale *s*, and
their *ratio*. The special point becomes a whole edge of the new box, with a
separate place for every way to approach it. The sum of the contacts now has
*s* as a factor (or *s*²). We divide by it, and what's left stays positive
down to *s* = 0. A few hundred boxes finish the job. This is called
**blowing up** the point, and it's a standard trick in algebraic geometry.

In these coordinates the sum is a polynomial of higher degree, so checking the
corners isn't enough. Instead we write it in the Bernstein basis: if all its
coefficients are positive, it is positive on the whole box.

The Septopert needs this at three views (along its axis, perpendicular to a
mirror, and along an edge of the cube corner at its apex) and along two curves
of views. The snub dodecahedron, the pentagonal hexecontahedron, and #231
don't need it at all.

*Where this comes from:* Our first proofs already had blow-ups at the special
views. David Renshaw also used one in his
[proof](https://github.com/dwrensha/NopertTriakisTetrahedron) for the
eight-vertex solid that [Tony Zeng](https://arxiv.org/abs/2604.26531) proposed.

## Irrational vertices

The vertices of the snub cube and its relatives are irrational, but we'd like
to use only integers. SY25 rounds the vertices to 16 digits, and adds the
possible error to each inequality. We avoid errors completely with another
trick.

![A triangle with a slightly different solid at each corner. The true solid is inside.](web/proof-lists.svg)

Take a few solids with integer vertices that are very close to the true one
(after scaling it up), so that the true solid is a weighted average of them.
In the picture there are three, and the differences are exaggerated. For fixed
contacts and a fixed pose, the inner corners depend linearly on the vertices,
and the highest outer corner can only bend upwards, just like before. So if
the contacts work for each of the integer solids, they also work for every
average of them, and in particular for the true solid. For the third time,
*it's enough to check the corners*.

This needs three lists of vertices for the snub cube, two for the deltoidal
hexecontahedron, and six for the snub dodecahedron and the pentagonal
hexecontahedron. For #231 there are 36. That's slower, but we get more: the
theorem holds for all solids with the same symmetry whose vertices are close
enough to those of #231.

*Where this comes from:* Noperts Roundup checks some leaves of the snub cube
on three nearby models, to keep a tie exact. Here every box of an irrational
solid is treated like this, and no error terms are left.

## Ties

The snub cube and the deltoidal hexecontahedron are even more delicate. They
have poses where two *different* shadows touch: the inner one fits, but with no
room to spare in any direction. This isn't a passage, but it's as close as one
can get. And there isn't just one such pose, but a whole curve of them.

On a tie, the sum of the contacts is exactly zero. If we change the solid a
tiny bit, the tie may turn into a passage, so nothing can be rounded, and the
integer solids from the last section would be wrong. There are two ways out:

- For the deltoidal hexecontahedron, we compute with exact numbers *a* + *bφ*,
  where *a* and *b* are integers and *φ* is the golden ratio.
- For the snub cube, we choose the integer solids carefully. There are seven,
  and all of them have exactly the same ties as the snub cube. So the trick
  from the last section works after all.

The rest is like for a special view: coordinates in which the tie is an edge
of the box, a factor that can be divided out, and a polynomial with positive
coefficients.

*Where this comes from:* The curve of ties was already the hard part of our
first proof for the [snub cube](snub-cube.md). Noperts Roundup has its own exact
treatment of these poses, with contacts designed by hand. Here they come from a
search.

## Finding the certificate

The search is written in C++ (in [search/compact](search/compact)). It starts
with large boxes. For each box it looks for contacts, and if there are none,
it cuts the box in half and continues with the halves. Three things keep the
result small:

- **The best contacts.** To find the contacts with the largest margin for a
  box is a linear program, so we don't have to guess.
- **Looking ahead.** A box can be cut in five ways. The program tries all of
  them, and continues with the one that seems to lead to the smallest
  certificate.
- **Short numbers.** Usually many contacts work. The program takes those that
  can be written down with the fewest digits.

Nothing about the search has to be trusted. If it makes a mistake, the proof
doesn't check.

The proof doesn't store the boxes, only where to cut and which contacts to
use. To check a box quickly, Lean packs many small numbers into one huge
integer, and compares them all with a few operations. The kernel is good at
this, since it has fast arithmetic for large integers. (This is called
Kronecker substitution. We learned from Noperts Roundup how well it works in
Lean's kernel.)

## The solids

| | vertices | symmetries used | lists of vertices | boxes (about) | special views, ties |
|---|---|---|---|---|---|
| [Septopert](septopert.md) | 7 | 3 rotations, 3 mirrors | 1 | 3,000 | special views and curves |
| [SeptopertM12](septopert-m12.md) | 7 | 3 rotations, 3 mirrors | 1 | 3,000 | special views and curves |
| [SeptopertM18](septopert-m18.md) | 7 | 3 rotations, 3 mirrors | 1 | 3,200 | special views and a curve |
| [Septopert Classic](septopert-classic.md) | 7 | 3 rotations, 3 mirrors | 1 | 3,700 | special views and curves |
| [Chipped M18](chipped-m18.md) | 19 | 3 rotations, 3 mirrors | 1 | 3,400 | special views |
| [Snub cube](snub-cube.md) | 24 | 24 rotations | 3 (7 at the ties) | 3,500 | ties |
| [Snub dodecahedron](snub-dodecahedron.md) | 60 | 60 rotations | 6 | 2,700 | none |
| [Pentagonal hexecontahedron](pentagonal-hexecontahedron.md) | 92 | 60 rotations | 6 | 2,700 | none |
| [Deltoidal hexecontahedron](deltoidal-hexecontahedron.md) | 62 | 60 rotations, 60 with reflection | 2 | 3,100 | a special view, ties |
| [Candidate #231](nopert231.md) | 20 | 5 rotations | 36 | 22,000 | none |

The boxes in the special coordinates aren't counted; there are at most a few
hundred for each solid.

## Credits

- Jakob Steininger and Sergey Yurkevich invented the Noperthedron and the
  method: boxes of poses, each excluded by a local reason, with the hard work
  done by a computer. Their [paper](https://arxiv.org/abs/2508.18475) also
  explains why the poses with two nearly equal shadows are the crux.
- Jason Reed, David Renshaw, and others
  [formalized](https://github.com/jcreedcmu/Noperthedron) that proof in Lean.
  Our first proofs were built directly on their work.
- David Renshaw extended the method to solids without central symmetry, and
  then showed in [Noperts Roundup](https://github.com/dwrensha/NopertsRoundup)
  that the certificates can be small enough for Lean's kernel. The code of the
  present proofs is new, but it started from his ideas.
