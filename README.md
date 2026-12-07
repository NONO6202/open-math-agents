# Erdős problem 132 · Rare distances in the plane

**Partial results, 7 December 2026.** AI-assisted research draft for NONO6202. The all-orders question remains open. These manuscripts have not been peer reviewed or verified in Lean.

For a set of n distinct planar points, a distance is rare if it occurs on at least one and at most n unordered pairs. [Erdős problem 132](https://www.erdosproblems.com/132) asks whether there are always at least two such distances for n ≥ 5, and whether their minimum number tends to infinity.

## Results

| Manuscript | Scope |
| --- | --- |
| [Finite orders and the 19-point extremizer](small.pdf) · [TeX](small.tex) | A computer-assisted argument through 18 points, using the previously treated cases through 10 and external classifications. Pages 19–24 give a uniqueness argument for the triangular-lattice hexagon among 19-point sets with at most eight distances. Pages 40–86 restrict the nine-distance case. |
| [Diameter configurations](erdos-132-finite.pdf) · [TeX](erdos-132-finite.tex) | Excludes the case in which every two diameter pairs share an endpoint. The final page gives a matching condition on frequent distances. |
| [Power lower bound](erdos-132.pdf) · [TeX](erdos-132.tex) | Proposes the quantitative bound `R(A) + 1 ≥ c · n^(3/352)` for an absolute positive constant, where R(A) counts rare distances. No explicit threshold closes the finite gap. |

**The first unresolved order here is 19.** A putative counterexample must have nine distances. Every 17 points retain all nine and every 12 retain at least eight. Between six and thirteen points are diameter endpoints. The diameter graph must be a forest with at least three disjoint edges. Pages 76–77 show why two contacts with a diameter cycle force a distance shorter than all the anchor distances. Pages 78–79 use this to exclude both remaining cycle lengths. Page 80 restricts short distances between diameter endpoints. Pages 81–82 exclude 16 exposed vertices and 14 diameter endpoints. Pages 83–86 exclude 6,133 of 23,528 unit assignments for 13 diameter endpoints without clean pairs. The forest case and the general case for larger orders remain unresolved. The eight-distance uniqueness result addresses a separate extremal question raised in [Amit and Claude's eight-distance paper](https://github.com/alonamit1729/planar-distance-sets/blob/9111e1f91d29748a4d36962ed69561c26b267ad6/eight-distances/paper/eight-distances.pdf).

## Reproducing the computations

Use Python with assertions enabled, SymPy 1.14.0, python-flint 0.9.0 and python-sat 1.9.dev26. Work in the directory containing the scripts. Some exhaustive searches can take hours.

The complete input classifications are external mathematical dependencies. Fetch the six tables from [Amit and Claude's seven-distance repository](https://github.com/alonamit1729/planar-distance-sets/tree/f60293a1805d5574a842e128c09d9d1d884dc78c/seven-distances) at the pinned revision in a fresh copy of this directory.

```sh
set -e
base=https://raw.githubusercontent.com/alonamit1729/planar-distance-sets/f60293a1805d5574a842e128c09d9d1d884dc78c/seven-distances
for file in data/L10.json data/solutions.json certificates/L9.json fifteen/solutions9.json certificates/L8.json fourteen/solutions8.json
do
  curl -fsSL "$base/$file" -o "${file##*/}"
done
shasum -a 256 -c SHA256SUMS
```

| PDF pages in small.pdf | Entry points |
| --- | --- |
| 1–24 | `distance_counts.py`, `core_ext.py`, `nine_ext.py`, `eight_ext.py`, `circle12.py`, then `rank_cert.py` with 11 and 12 separately |
| 25–39 | `circle11.py`, `endpoints18.py`, `test17.py`, `endpoints17.py`, `circle10.py`. See pages 33–37 for modes and graph ranges. |
| 40–49 | Subset mode on page 41, `core_ext.py 19`, `nine_ext.py 13`, `nine_ext.py 12`, `cycle9.py` and circle checks |
| 50–58 | `cycle11.py`, `seven_endpoints.py` with 10, 11 and 12 separately, then `hullgraph.py` and `hull19.py` as on page 54 |
| 59–66 | Graph ranges on pages 59–62 and `cycle11.py 9` on page 66 |
| 67–68 | `hullgraph.py 17`, `hull19.py 17 mixed`, `hullgraph.py 15` and `hull19.py 15 diam` |
| 69–79 | Run `python cycle9_full.py 7 > seven.log` and `python cycle9_full.py 9 > nine.log`, then `cat seven.log nine.log | python cycle_fields.py` and `python cycle_special.py`. Expect 1 and 11 rank tables, respectively, and no compatible extension to 19 points. |
| 81–82 | Run the three ranges on page 81 after generating the 16-vertex list. Then use `python hullgraph.py 14` and `python hull19.py 14 diam` as on page 82. |
| 83–86 | Run `python hullgraph.py 13` followed by `python hull19.py 13 contacts` to reproduce the contact counts. |

For a short check without external tables, run `python3 cycle11.py` and `python3 cycle11.py 9` after installing python-flint. Expect 413 side words and 1,453 nodes, then 1,608 words and 17,522 nodes. These commands check only the eleven-cycle arguments. No single command verifies the entire proof.
