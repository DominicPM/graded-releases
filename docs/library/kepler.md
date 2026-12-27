# The Kepler conjecture in Graded

The Kepler conjecture states that no packing of congruent balls in space is
denser than the face-centred cubic packing, of density $\pi/\sqrt{18}$.
The conjecture remains **open in Graded**. The library reduces it to two
inequalities, one for clusters of Marchal cells and one for the neighbours
of each centre. This chapter explains the reduction and the work still
needed to prove both inequalities.

## Statement

The target follows the main statement of the Flyspeck project
([pinned revision](https://github.com/flyspeck/flyspeck/blob/1ce0353008eba83d3c76ae9a25c3c242e4802d53/text_formalization/general/the_main_statement.hl#L15-L20)).
For a packing $V$ of unit balls in space, a set of centres at least $2$ apart,
`kepler_conjecture` asks for a constant $c$ such that for every real $R \ge 1$
the open ball $B(0, R)$ contains at most

$$\frac{\pi R^3}{\sqrt{18}} + cR^2$$

centres. The packing may be infinite, empty or unsaturated. The density form
asks for `packing_density 1 P ≤ π / √18`, where the density is the upper limit
of the proportion of a centred cube covered by the balls.
[Statement](../../src/mathematics/Geometry/Packing/Kepler/Statement.grd),
[Packing density](../../src/mathematics/Geometry/Packing/Density.grd)

The bound is attained. `face_centred_cubic_kepler_density` proves, without
hypotheses, that the packing
$\sqrt{2}\{z\in\mathbb{Z}^3\mid z_1+z_2+z_3\text{ is even}\}$ has density
exactly $\pi/\sqrt{18}$.
[Face-centred cubic packing](../../src/mathematics/Geometry/Packing/FaceCentredCubic.grd)

## The route through Marchal cells

The proof follows Marchal's reformulation of Hales' argument, in the form of
Hales' *Dense Sphere Packings* (2012) and the Flyspeck project. It divides
space into cells determined by the centres, assigns each cell a weight
$\Gamma$, and compares the total weight with the volume near the centres.

### Marchal cells

Marchal cells are defined for any set of well-separated centres in
[`Geometry/Voronoi/Marchal`](../../src/mathematics/Geometry/Voronoi/Marchal/Marchal.grd).
For unit balls the threshold is a distance of $\sqrt 2$. The cell of a
nonempty set $W$ of centres is the union of the convex hulls of $W$ with one
*top point* added, where a top point lies on the Voronoi face of $W$ within
distance $\sqrt 2$ of its centres; the cell of no centres is the set of points
at distance at least $\sqrt 2$ from every centre. For a finite packing $V$ of
unit balls, `marchal_partition` proves that the cells of the subsets of $V$
cover space, are Lebesgue measurable and meet pairwise in null sets.
A cell of positive volume has at most four centres. They are affinely
independent and have pairwise squared distances between $4$ and $8$.
When the set of centres is non-empty, its convex hull is a point, an
edge, a triangle or a tetrahedron. The cell itself can extend beyond this
hull. Its weight depends on the squared edge lengths.
[Partition](../../src/mathematics/Geometry/Packing/Kepler/Marchal/Partition.grd)

### The total of Γ

Marchal's function of a cell $X$ is

$$\Gamma(X) = \operatorname{vol}(X) - \frac{2m_1}{\pi}\sum_v \operatorname{sol}_v(X) +
  \frac{8m_2}{\pi}\sum_e L\Bigl(\frac{|e|}{2}\Bigr)\operatorname{dih}_e(X),$$

with Marchal's constants $m_1$, $m_2$ and the truncation weight $L$, which is
$1$ for touching centres and vanishes from distance $2h_0 = 2.52$ on
(`cell_gamma`). The solid angles at each centre add up to $4\pi$ and the
dihedral angles along each edge to $2\pi$, so for a finite packing $V$ of unit
balls `cell_gamma_marchal_cells_total` proves

$$\sum_{\emptyset \ne W \subseteq V} \Gamma(X_W) =
  \operatorname{vol}\Bigl(\bigcup_{v \in V} B(v, \sqrt 2)\Bigr) - 8m_1|V| +
  8m_2 \sum_{u \in V} \sum_{v \in V,\ v \ne u} L\Bigl(\frac{|uv|}{2}\Bigr).$$

Two inequalities turn this identity into a bound on the number of centres:

- (i) the **cell-cluster inequality**, $\sum_{\emptyset \ne W \subseteq V} \Gamma(X_W) \ge 0$;
- (ii) **Marchal's neighbour bound** (`marchal_neighbour_bound`): about each
  centre, the other centres have total truncation weight at most $12$. This is
  Hales' local annulus inequality in Marchal's form.

Since $8m_1 - 96m_2 = 4\sqrt 2$ (`marchal_constants_balance`), the two give
`marchal_balls_volume_lower`: the balls of radius $\sqrt 2$ about the centres
have volume at least $4\sqrt 2$ per centre. The constant $4\sqrt 2$ is the
volume of the Voronoi cell of the face-centred cubic packing.
[Γ](../../src/mathematics/Geometry/Packing/Kepler/Marchal/Gamma.grd),
[Total](../../src/mathematics/Geometry/Packing/Kepler/Marchal/Total.grd)

### Counting centres

If $n$ centres of any packing lie in a region, they form a finite packing, so
the balls of radius $\sqrt 2$ about them have volume at least $4\sqrt 2\,n$
(`marchal_count`). Those balls lie in the region enlarged by $\sqrt 2$:

- in the ball $B(0, R)$ there are at most
  $\frac43\pi(R + \sqrt 2)^3/(4\sqrt 2) = \pi(R + \sqrt 2)^3/\sqrt{18}$ centres
  (`marchal_ball_count`). For $R \ge 1$ this is at most
  $\pi R^3/\sqrt{18} + cR^2$ with $c = 26\pi/\sqrt{18}$, the same constant for
  every packing (`kepler_conjecture_of_marchal`);
- in the cube $[-R, R)^3$ there are at most $(2(R + \sqrt 2))^3/(4\sqrt 2)$
  centres, and `packing_density_le_of_cube_count` turns this into
  `packing_density 1 P ≤ π / √18` (`packing_density_of_marchal`).

The proof applies the finite bound directly to the centres in each bounded
region. It requires neither saturation nor periodisation, and counts centres
in balls and cubes separately. The grade is `C+Cc` because the theory of
Lebesgue volume uses countable choice.
[Density](../../src/mathematics/Geometry/Packing/Kepler/Marchal/Density.grd)

`Geometry/Packing/Kepler/Statement.grd` also contains an earlier reduction to
Voronoi-cell volumes (`kepler_conjecture_of_voronoi_volume`,
`kepler_conjecture_of_negligible_weight`). It is checked but not on the route
described here.

### From cells to clusters

$\Gamma$ is negative on some cells, so the cell-cluster inequality is not
proved cell by cell. An edge is *critical* when its half-length lies between
$h^- \approx 1.2318$ and $h^+ = 1.3254$. Following Hales, the weight of a cell
with critical edges is shared equally among them, with a correction $\beta$ on
certain tetrahedra, and the cells about each critical edge form its *cluster*.
`cell_gamma_sum_rows` reduces (i) to:

- nonnegativity of $\Gamma$ on cells without critical edges
  (`noncritical_gamma_nonnegative`, proved as `noncritical_gamma_holds`),
  applied through `cell_gamma_noncritical`;
- lower bounds, linear in the angle about the edge, for the share of each cell
  of a cluster, written in squared edge lengths;
- for each cluster, a combination of those bounds that is nonnegative whenever
  the angles add up to $2\pi$ (`cluster_cells_angle_total`).

`cell_cluster_inequality_of_rows` organises the last two about each critical
edge by its *wedges*. The leaves of the edge, the further centres of its cells,
have a cycle in increasing azimuth (`leaf_cycle_exists`, built on the
generic `azimuth_order_exists`). The wedges between consecutive leaves have
angles above $0.606$ that add up to $2\pi$, so there are at most ten
(`wedge_angle_total`, `wedge_count_bound`). The *wedge decomposition*
(`wedge_decomposition`, proved as `wedge_decomposition_holds`) splits the
share of the cluster into shares of its wedges (`wedge_share`). Each wedge is
either a tetrahedron, or holds the tops of two triangles and part of the cell
of the edge. The proof splits the excess of each cell over the rate of the
edge cell among the wedges (`cluster_cell_wedge_excess`), counts the tops of
each leaf's triangle by the unfilled wedges beside it (`leaf_top_count`), and
regroups the sum by wedges (`wedge_cells_excess`, `cluster_share_wedges`). A table of *kinds* of
wedges (`kind_table`) gives each kind an angle range, its admissible spine
lengths and rows of lower bounds. It also gives one multiplier for each
admissible count of kinds, checked by weak duality (`box_kinds_certificate`,
through `wedge_shares_nonnegative` and `cluster_share_nonnegative`).
`packing_density_of_rows` is the density bound in this form.
[Wedges](../../src/mathematics/Geometry/Packing/Kepler/Marchal/Wedges/Basic.grd),
[Decomposition](../../src/mathematics/Geometry/Packing/Kepler/Marchal/Wedges/Decomposition.grd),
[Critical edges](../../src/mathematics/Geometry/Packing/Kepler/Marchal/Critical/Critical.grd),
[Clusters](../../src/mathematics/Geometry/Packing/Kepler/Marchal/Cluster.grd),
[Kinds](../../src/mathematics/Geometry/Packing/Kepler/Marchal/Kinds.grd)

## Status

The density theorem [`packing_density_of_rows`](../../src/mathematics/Geometry/Packing/Kepler/Marchal/Density.grd)
requires two further hypotheses for a packing of unit balls.

| Hypothesis | Statement | Consumed by |
| --- | --- | --- |
| `kind_table` | a table of kinds of wedges about a critical edge: rows bounding the share of every geometric wedge (leaves at least 2 apart; angle above 0.606 and equal to the dihedral angle of the tetrahedron on its leaves, or at least π) linearly in its angle, nonnegative shares with fewer than two leaves, and multipliers for every admissible count of at most ten wedges | `wedge_shares_nonnegative`, `cluster_share_nonnegative`, `cell_cluster_inequality_of_rows`, `packing_density_of_rows` |
| `marchal_neighbour_bound` | the local annulus inequality: total truncation weight at most $12$ about each centre. `neighbour_bound_reduction` derives it from the case of $13$ and $14$ neighbours (`annulus_bound_thirteen_fourteen`): at most $12$ is trivial, and $15$ or more is excluded by shell-kernel certificates (`annulus_weight_crowded`) | `marchal_balls_volume_lower`, `marchal_count`, `marchal_ball_count`, `kepler_conjecture_of_marchal`, `packing_density_of_marchal`, `packing_density_of_rows` |

`kepler_conjecture_of_marchal` and `packing_density_of_marchal` take the
cell-cluster inequality itself as a hypothesis. The first row, with Hales'
inequalities for the cells without critical edges (`noncritical_gamma_holds`),
is the planned way to discharge it.

### Cells without critical edges

Hales' inequalities for these cells (Flyspeck `TSKAJXY`) are proved:
`noncritical_gamma_holds` establishes `noncritical_gamma_nonnegative` from
`gamma3_nonnegative` and `gamma4_nonnegative`, with grade `C`. The edges of
such a cell are *short*, of length below $2h^-$, or *long*, of length above
$2h^+$ and at most $\sqrt 8$. Up to relabelling the vertices the $64$
patterns of short and long edges fall into eleven orbits
(`noncritical_representatives`), and `gamma4_nonnegative` carries the
inequality from a representative of each orbit to every tetrahedron.
[Noncritical](../../src/mathematics/Geometry/Packing/Kepler/Inequalities/Noncritical.grd)

- **All edges short** (Flyspeck `RIBCYXU`). $\gamma_4$ increases in each short
  squared edge length up to $121/25$ (`gamma4_pin_first`), so
  `gamma4_face_reduction` reduces the inequality to the faces of the box on
  which each edge has length $2$ or squared length in $[121/25, (2h^-)^2]$.
  Up to the symmetries of the tetrahedron these faces fall into eleven
  classes. All are proved: `gamma4_regular` ($\gamma_4 = 0$ at the regular
  tetrahedron, the sharp corner) and `gamma4_positive_single`,
  `gamma4_positive_adjacent`, `gamma4_positive_opposite`,
  `gamma4_positive_path`, `gamma4_positive_star`, `gamma4_positive_triangle`,
  `gamma4_positive_paw`, `gamma4_positive_cycle`, `gamma4_positive_diamond`
  and `gamma4_positive_complete`. Carrying the eleven classes to every face
  by relabelling completes `RIBCYXU` (`gamma4_short_nonnegative`).
  [Short edges](../../src/mathematics/Geometry/Packing/Kepler/Inequalities/ShortEdges/ShortEdges.grd)
- **Long edges.** Two long edges at a vertex force squared circumradius above
  $2$ (`circumradius_long_edges`), so those tetrahedra lie outside the
  hypothesis. With one long edge, pins of the short edges reduce
  $\gamma_4 \ge 0$ to faces of the box, proved by slope certificates
  (`gamma4_long_edge_nonnegative`). With two opposite long edges
  (`gamma4_opposite_long`) the same reduction needs a pin of the second edge.
  Near the flat square $(8, 4, 4, 8, 4, 4)$ its slope is unbounded, so the
  pin is in two parts: to $4$ off the corner box
  $[159/20, 8]^2 \times [4, 81/20]^3$ of the other edges
  (`gamma4_opposite_long_pin_far`), and to $2.01^2$ on it
  (`gamma4_opposite_long_pin_near`), where `gamma4_opposite_long_corner`
  bounds $\gamma_4$ directly. The pins combine checks of `pin_certified` over
  subdivisions whose linear slope bounds were found offline.
  [Circumradius](../../src/mathematics/Geometry/Packing/Kepler/Inequalities/Circumradius.grd),
  [One long edge](../../src/mathematics/Geometry/Packing/Kepler/Inequalities/LongEdge/LongEdge.grd),
  [Opposite long edges](../../src/mathematics/Geometry/Packing/Kepler/Inequalities/OppositeLong/OppositeLong.grd)
- **Triangles.** $\gamma_3 \ge 0$ is proved (`gamma3_nonnegative`, the first
  conjunct of `noncritical_gamma_nonnegative`). Off the critical range each
  edge is short, with squared length in $[4, 607/100]$, or long, in $[7, 8]$.
  Two long edges force $\Delta < 0$ (`cayley_menger_two_long`). Otherwise
  $\gamma_3 = \sqrt\Delta\,F$ for the flat chart $F$, which is zero at the
  regular triangle and least there on $[4, 21/5]^3$
  (`gamma3_nonnegative_near_regular`). Elsewhere $F > 0$ by mean-value
  certificates on boxes of sorted edges: four slabs of short edges
  (`gamma3_nonnegative_short`) and one long edge (`gamma3_nonnegative_long`).
  [Rank three](../../src/mathematics/Geometry/Packing/Kepler/Inequalities/RankThree/RankThree.grd)

### The cell-cluster inequality

The reduction to wedges (`cell_cluster_inequality_of_rows`) is checked, along
with several of its ingredients:
- $\gamma_2 \ge 0$ on edges (`gamma2_nonnegative`);
- circumradius exclusions;
- the wedge angle bound $0.606$ and the cap of ten wedges;
- checkers for rows of the rank-three pieces.

The wedge decomposition is proved (`wedge_decomposition_holds`) from the
arrangement of the cells about the edge: each tetrahedron fills one wedge
(`filled_wedge_index`), and each triangle's tops lie in the unfilled wedges
beside its leaf (`leaf_top_sides`). A table of kinds is assembled, and its
count clause is proved by exact integer checks (`count_clause`). The kinds
are binned by the spine into sixteen half-open bins (`bin_kinds`,
`bin_spines`) with 75 angle kinds and 246 rows in all. The counts of each
bin are enumerated by `kind_counts_checked`, and that enumeration splits
into evaluations of at most 200 nodes (`explore_drop`).
`binned_count_clause` derives the clause from the bin checks and
$3.14159 < \pi < 3.1416$.
[Binned](../../src/mathematics/Optimisation/Linear/Binned.grd),
[Counts](../../src/mathematics/Optimisation/Linear/Counts.grd),
[Table](../../src/mathematics/Geometry/Packing/Kepler/Marchal/Table/Counts.grd),
[Bins](../../src/mathematics/Geometry/Packing/Kepler/Marchal/Table/Bins/Bins.grd),
[Checked](../../src/mathematics/Geometry/Packing/Kepler/Marchal/Table/Checked.grd).
The rows are lower lines fitted to sampled envelopes, with worst count
margins near $4 \cdot 10^{-4}$. The wedge clause reduces to one inequality
for each row on its bin and angle range (`rows_bound_wedges`,
`binned_wedge_clause`), given kinds that cover the angles of each bin
(`kinds_cover`). Those row inequalities are not proved yet. The first two
clauses are `bare_edge_share_nonnegative` and `lone_leaf_share_nonnegative`.
[Rows](../../src/mathematics/Geometry/Packing/Kepler/Marchal/Table/Rows.grd).
Without the geometric premises of its wedge clause (`wedge_bounds`) no
table could be certified: at spine $x_1 = 6.3$, three nearly regular
quarters, a tetrahedron with $(x_2, \dots, x_6) = (4, 4, 6.35, 4, 4)$ and
a narrow empty wedge between two nearly flat tops have total share
$-0.002046$, evaluated to 50 digits.

Why classify wedges? In a numerical experiment, three nearly sharp quarter
tetrahedra and a fourth cell shared a critical edge. Combining the best
independent bounds for the four cells gave a negative lower bound. This
suggests that the estimates need to account for the shared geometry.
A wedge carries both triangle tops beside it,
so the rows of the table bound shared configurations directly.

### The local annulus

Marchal's neighbour bound concerns the centres in the closed annulus
`local_annulus`. Their distances from the origin lie between $2$ and $2h_0$
inclusive. The
[`contravening` predicate](../../src/mathematics/Geometry/Packing/Kepler/Annulus/Contravening.grd)
requires a packing in this annulus of maximal weight greater than $12$.
It also requires $13$ to $15$ centres. Standard edges must surround every
centre, and contact edges must surround each centre at distance greater than
$2$ from the origin. The library develops the following results:

- the standard edges of a packing in the annulus form a fan about the origin
  (`standard_fan`);
- the fan of a contravening configuration is a face list over natural-number
  labels with $13$ to $15$ vertices of degree at least $3$
  (`contravening_face_list`);
- the squander of a face (`face_squander`), tame face lists (`tame`) with
  Hales' weight tables isolated, admissibility as sparse linear constraints,
  and lower bounds on admissible weights by weak duality.
  [Annulus](../../src/mathematics/Geometry/Packing/Kepler/Annulus/Annulus.grd)

Quadrilateral faces. A quadrilateral face of the local annulus turns convexly
at each corner (`Annulus.Quadrilateral.quadrilateral_face_corners`, from the
convexity of fan faces). Its shorter diagonal has squared length at most
$2(2h_0)^2$, by Euler's quadrilateral theorem
(`Geometry.Euclidean.Isometry.squared_distance_quadrilateral`,
`quadrilateral_diagonal_range`). Its squander is the sum of the squanders of
the two triangles cut off by a diagonal (`quadrilateral_diagonal_split`).
Each half with a diagonal of squared length in $[(2h_0)^2, 8]$ squanders at
least $0.103$ (`half_face_squander`): monotonicity in the short sides
(`Inequalities.Squander.Quadrilateral.Sides`) reduces the bound to sides
pinned at $2$, which interval certificates on six pieces of the diagonal
range then prove (`Inequalities.Squander.Quadrilateral.Diagonal`). So a face
with such a diagonal squanders at least $d(4) = 0.206$
(`quadrilateral_face_squander`). For longer diagonals the chain of bounds
for a pinned half (`Inequalities.Squander.Quadrilateral.Chain`) holds for
diagonals up to $\sqrt{37}/2$, with a floor for each radial edge; since the
dihedral angle at the vertex opposite the long side is obtuse throughout
$x_6 \ge 8$, its floor lies above a right angle
(`edge_dihedral_floor_obtuse`). Sixteen cells of radial lengths, each closed
by interval certificates, cover squared diagonals in $[8, 9]$
(`Inequalities.Squander.Quadrilateral.Diagonal.Long`, `long_half_squander`).
Still open: squared diagonals in $[9, 37/4]$, the join into `half_squander`,
and the high range $[37/4, 2(2h_0)^2]$, where the bound must couple the two
halves.
[Quadrilateral](../../src/mathematics/Geometry/Packing/Kepler/Annulus/Quadrilateral.grd),
[Sides](../../src/mathematics/Geometry/Packing/Kepler/Inequalities/Squander/Quadrilateral/Sides.grd),
[Chain](../../src/mathematics/Geometry/Packing/Kepler/Inequalities/Squander/Quadrilateral/Chain.grd),
[Diagonal](../../src/mathematics/Geometry/Packing/Kepler/Inequalities/Squander/Quadrilateral/Diagonal/Diagonal.grd),
[Long](../../src/mathematics/Geometry/Packing/Kepler/Inequalities/Squander/Quadrilateral/Diagonal/Long/Long.grd)

Proved: with $15$ or more points in the local annulus, the weight is below
$12$ (`annulus_weight_crowded`), by a positive-definite Legendre kernel on
the shell with one certificate for $15$ points and one with a diagonal tail
for more; so the neighbour bound reduces to configurations of $13$ and $14$
points (`neighbour_bound_reduction`).
[Kernel](../../src/mathematics/Geometry/Packing/Kepler/Annulus/Kernel/Kernel.grd),
[Reduction](../../src/mathematics/Geometry/Packing/Kepler/Annulus/Reduction.grd)

A counterexample to the annulus bound yields a packing of maximal weight
(`Annulus.Maximum.annulus_weight_maximum`), whose points are surrounded by
the points they touch or lie on the inner sphere
(`Annulus.Surrounding.maximal_surrounded`, proved: a point not surrounded is
turned away from its contacts and pushed inwards, raising the weight). The
rearrangement for standard edges is proved in `Annulus.Rearrangement`
(`standard_rearrangement`, for any number of points given by a finite index
type): a packing maximising the capped pair potential
$\sum \min\bigl((2h_0)^2, d^2\bigr)$ among packings in the annulus with as
many points and the same weight has every point surrounded by its standard
neighbours or at distance at least $2h_0$ from every other point, since a
point that is neither can be turned away from its neighbours, raising the
potential. The remaining alternative is ruled out: a packing with a point on
the inner sphere at distance at least $2h_0$ from every other point weighs
at most $12$ (`Annulus.Isolated.Bound.isolated_inner_bound`). The isolated
point is marked as a second class in Delsarte's bound
(`Geometry.Packing.Delsarte.Marked`): its kernel factors are free numbers, a
product indicator separates it from the other points without deciding
equality, and a mark residual bounds its pairs. One rational certificate
with Legendre degrees up to $5$ bounds the weight of the other points by
$11$ for twelve and thirteen of them, while two-point Delsarte alone gives
only $13.000$ at $N = 13$. So `Annulus.Existence` derives a contravening
configuration from a counterexample with no further hypothesis.
[Maximum](../../src/mathematics/Geometry/Packing/Kepler/Annulus/Maximum.grd),
[Surrounding](../../src/mathematics/Geometry/Packing/Kepler/Annulus/Surrounding.grd),
[Rearrangement](../../src/mathematics/Geometry/Packing/Kepler/Annulus/Rearrangement.grd),
[Isolated](../../src/mathematics/Geometry/Packing/Kepler/Annulus/Isolated/Isolated.grd),
[Existence](../../src/mathematics/Geometry/Packing/Kepler/Annulus/Existence.grd)

Not yet proved, for $13$ and $14$ points:

- the main estimate and the admissibility of the squander, which show that
  the face list of a contravening configuration is tame;
- that every tame face list is excluded.

### Routes for the local annulus

The last two items are the most expensive part of the proof. Flyspeck
classifies the tame face lists by a large search over planar graphs and
excludes each graph of its archive by linear programming. No route has been
chosen. Three are open:

- **Semidefinite bounds.** A three-point semidefinite programme, after Bachoc
  and Vallentin, with kernels depending on the radius over the shell
  $2 \le \lVert v\rVert \le 2h_0$, could bound the weight of $13$ or more
  neighbours directly. On the inner sphere alone, Bachoc and Vallentin's
  three-point bound on the kissing number is already below $13$. If a
  radius-dependent bound covers the whole shell with a margin, it would
  replace the fan, the main estimate and the classification.
  It needs Gegenbauer polynomials, Schoenberg's theorem on the sphere, and a
  checked exact certificate for semidefinite programmes. It is untested.
- **Radius-aware bounds.** Numerical searches, again not proofs, suggest that
  the bound has a large margin at $13$ to $15$ neighbours, which tables
  minimising over every radius independently do not use. Floating-point experiments
  indicate that bounds on the radii alone do not prune the classification:
  while a partial graph has fewer than $13$ vertices, the vertices still to
  come can absorb the whole radial budget. Bounds coupling the angles at
  several corners of a face are much stronger: a linear programme using them
  numerically excludes all but about $25$ of the $19\,269$ tame graphs, at the
  price of a few hundred face inequalities with small margins.
- **Classification.** Follow Flyspeck's enumeration and linear programmes.
  An external search could produce certificates for the kernel to check.
  The main obstacle is the cost of checking the full classification.

## Checking infrastructure

The nonlinear inequalities in squared edge lengths are proved by certificates.
An untrusted search proposes each certificate. The library's Boolean checker
evaluates it using integer arithmetic. The kernel checks the computation, and
the soundness theorem turns a successful check into a proof of the inequality.

- **Interval arithmetic.** Enclosures with integer endpoints at a fixed scale,
  rounded outward; enclosures of derivatives; arctangent, arccosine and root
  primitives; positivity certificates by interval evaluation, monotonicity,
  mean-value forms and bisection (`certified_rational_sound`); Bernstein
  enclosures of polynomials on boxes and their covers (`enclose_bernstein`,
  `positive_cover`); subdivisions whose pieces carry their own data
  (`subdivided_sound`); and the `positivity` method.
  [Interval arithmetic](../../src/mathematics/Analysis/IntervalArithmetic/IntervalArithmetic.grd),
  [Certificates](../../src/mathematics/Analysis/IntervalArithmetic/Certificate.grd),
  [Bernstein](../../src/mathematics/Analysis/IntervalArithmetic/Bernstein.grd)
- **Minorants.** Interval evaluation of $\gamma_4$ loses precision on boxes of
  several dimensions, because every dihedral angle is an arctangent. The
  minorant bounds $\Delta\,\gamma_4$ below by $\sqrt\Delta\,W + V$ with
  polynomials $W$ and $V$, whose positivity Bernstein enclosures certify
  (`minorant_certified`, `gamma4_positive_certified`).
  [Minorant](../../src/mathematics/Geometry/Packing/Kepler/Inequalities/Minorant.grd)
- **Slopes.** The derivative of $\gamma_4$ in one squared edge length, in
  Schläfli form, bounded below on boxes of short edges (`slope_certified`), pins
  an edge to the end of its range (`gamma4_short_pin`).
  [Slope](../../src/mathematics/Geometry/Packing/Kepler/Inequalities/Slope.grd)
- **Pencils.** The rows $a + b\,\mathrm{dih}_1 < \gamma_3$ of rank-three pieces,
  by positivity of a pencil $\sqrt\Delta\,W + V$ on boxes and their
  subdivisions (`pencil_certified_sound`, `pencil_subdivided_sound`).
  [Pencil](../../src/mathematics/Geometry/Packing/Kepler/Inequalities/RankThree/Pencil.grd)
- **Relabelling.** The permutations of the vertices of a tetrahedron act on its
  six squared edge lengths. `relabelling_certified` checks by evaluation that
  given relabellings carry every pattern of edge classes to a representative,
  and `relabelling_transport` and `relabelling_transport_edges` then extend an
  inequality that does not depend on the labelling from the representatives to
  every pattern.
  [Relabelling](../../src/mathematics/Geometry/Euclidean/Tetrahedron/Relabelling.grd)
- **Linear programming.** Certificates of linear programmes and their checker,
  reflection to rational and real feasibility, and weak duality.
  [Linear certificates](../../src/mathematics/Optimisation/Linear/Certificate.grd),
  [Rational reflection](../../src/mathematics/Optimisation/Linear/Reflection.grd),
  [Duality](../../src/mathematics/Optimisation/Linear/Duality.grd)

## Completion

Once both inequalities have been proved, the remaining task is to derive
`kepler_conjecture` unconditionally and `packing_density 1 P ≤ π / √18`
for every packing `P` of unit balls. Scaling by a positive factor preserves
density (`packing_density_scale`), so the same bound applies to every
positive radius. The face-centred cubic packing attains the bound
(`face_centred_cubic_kepler_density`).

Check the grade, axioms and hypotheses of each result. For each certificate
used in a proof, check that the proof depends on the corresponding checker's
soundness theorem.
[Scaling](../../src/mathematics/Geometry/Packing/Scale.grd),
[Graded checking guide](../checking.md)
