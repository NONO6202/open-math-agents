# Erdős problem 132 · Rare distances in the plane

**Research closed here on 8 December 2026.** These AI-assisted drafts for NONO6202 leave the all-orders question unresolved. They have not undergone peer review or full Lean verification.

For a set of n distinct planar points, a distance is rare if it occurs on at least one and at most n unordered pairs. [Erdős problem 132](https://www.erdosproblems.com/132) asks whether there are always at least two such distances for n ≥ 5, and whether their minimum number tends to infinity.

## Proposed improvements

**Explicit threshold for two rare distances.** The [seven-page argument](threshold.pdf) ([TeX](threshold.tex)) proposes that every set with n ≥ 2^3600 has at least two rare distances. [Rohan Gupta’s write-up](https://github.com/rohanisgupta/erdos132-large-n) gives 2^(2^(2^65536)). The improvement is the smaller sufficient threshold. The argument counts simultaneous overlaps of sources and images of direct motions. It leaves the intermediate finite orders unresolved.

**Growth for arbitrary planar sets.** The [revised quantitative proof](power.pdf) ([TeX](power.tex)) proposes

$$R(X)+1 \gg \frac{n^{3/76}}{(\log(2n))^{1/4}}.$$

Here R counts rare distances. The [December 3 manuscript by jeanfelixM](https://github.com/jeanfelixM/open-math-agents/blob/62a493db51b5783323257537d4e127db59a72aec/research/erdos-132/dec-layers/rank-budget.md#L51-L57) gives the general comparison rate $n^{2/83}/\log(2n)$. The ratio of the two rates is $n^{97/6308}(\log(2n))^{3/4}$, which tends to infinity. This compares growth rates only. [Polynomial growth was already known in public submissions](https://github.com/lefttosolve2/open-math-agents/pull/167694#issuecomment-7356355200). We make no claim of priority.

The revision spells out the endpoint recurrence, the unequal-size incidence estimate, the stronger hypothesis needed in the circle argument, and the energy absorption. It uses [Sections 3–6 of the earlier draft](erdos-132.pdf#page=4) with the qualifications on pages 1 and 3 of the revision. The qualitative citation on page 3 of the earlier draft uses a different richness convention and is unnecessary here.

## Earlier work in this branch

| Manuscript | Scope |
| --- | --- |
| [Finite orders and the 19-point extremizer](small.pdf) · [TeX](small.tex) | A computer-assisted argument through 18 points, using the previously treated cases through 10 and external classifications. Pages 19–24 give a uniqueness argument for the triangular-lattice hexagon among 19-point sets with at most eight distances. Pages 40–88 restrict the nine-distance case. |
| [Diameter configurations](erdos-132-finite.pdf) · [TeX](erdos-132-finite.tex) | Excludes the case in which every two diameter pairs share an endpoint. The final page gives a matching condition on frequent distances. |
| [Power lower bound](erdos-132.pdf) · [TeX](erdos-132.tex) | Superseded draft. Sections 3–6 supply the circle estimates. Its original claim was `R(A) + 1 ≥ c · n^(3/352)` for an absolute positive constant, where R(A) counts rare distances. This rate is weaker than the [existing general estimate](https://github.com/jeanfelixM/open-math-agents/blob/62a493db51b5783323257537d4e127db59a72aec/research/erdos-132/dec-layers/rank-budget.md). |

**The first unresolved order here is 19.** A counterexample would have nine distances. Every 17 points would see all nine and every 12 at least eight. Its diameter graph would have to be a forest with at least three disjoint edges and between six and thirteen incident vertices.

**New bound on pages 87–88.** Let E consist of the diameter endpoints. A clean pair realizes the second-largest distance and has both ends outside E. Let H consist of E and all endpoints of clean pairs. The mixed-graph search excludes |H| = 15, giving **|H| ≤ 14** with the previous bounds. In particular, if |E| = 13 there can be no clean pair. This leaves the search on page 86 and the smaller forests unresolved.

The eight-distance uniqueness result addresses a separate extremal question raised in [Amit and Claude's eight-distance paper](https://github.com/alonamit1729/planar-distance-sets/blob/9111e1f91d29748a4d36962ed69561c26b267ad6/eight-distances/paper/eight-distances.pdf).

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
| 87–88 | Run `python hullgraph.py 15` and `python hull19.py 15 forest`. The optional half-open ranges in the paper index only entries with clean pairs. |

## Archived checkpoint · 7 December 2026

The searches have stopped. The table describes the December 7 public snapshot only. Later incomplete runs are excluded from the mathematical claims. The [checkpoint](checkpoint13.tsv) records completed work only. No search runs on opening this repository.

| Stage | Assignments |
| --- | ---: |
| Combinatorial list on page 86 | 23,528 |
| Excluded by the minimum-distance argument | 6,133 |
| Passed to rank search | 17,395 |
| Earlier block, graph indices 0 through 299 | 50 |
| Additional individually logged completions | 3,106 |
| **Pending** | **14,239** |

The earlier block recorded 49,103 nodes in aggregate. Each subsequent TSV row contains a zero-based graph index, a hyphen and the dot-separated indices of the selected unit pairs, followed by the node count in the second column. Pairs are ordered lexicographically on vertices 0 through 12. Graph indices count only graphs without clean pairs. The individual records sum to 16,191,662 nodes. They are progress records, not standalone proof certificates.

To check the saved work list without starting any new rank search, run the following from this directory with assertions enabled.

```sh
python hullgraph.py 13
python hull19.py 13 checkpoint
```

In this snapshot the first pending key is `885-7.28.30.38.40.49.55.62`. The checkpoint command reconstructs the assignments and checks membership, uniqueness and positive recorded counts. It does not replay the completed trees.

To continue later, use **one** instance of `python -u hull19.py 13 resume` in a writable copy after generating the graph list. It appends a row only after a candidate closes. If interrupted, run the checkpoint command again and resume from the remaining keys. An assertion failure requires inspection. Never count an incomplete branch as closed. The reference resume command is serial and does not require the original parallel worker environment.

## Verification scope

The two graph lists were regenerated and matched the search inputs. A separate count with forced choices visited first reproduced all five assignment totals on page 88. The 6,092,734 rank nodes are the combined original run logs, split at the restart boundary. A sample replay of mixed indices [15000,15100) reproduced 217 assignments and 217 root closures. The full tree was not run a second time. Three individual log entries with interleaved console output were replayed and reproduced their saved counts of 1,554, 6,476 and 6,391 nodes. The remaining individual counts were compared with the completion logs. Input checksums confirm file identity, not completeness of the external classifications.

For a short check without external tables, run `python3 cycle11.py` and `python3 cycle11.py 9` after installing python-flint. Expect 413 side words and 1,453 nodes, then 1,608 words and 17,522 nodes. These commands check only the eleven-cycle arguments. No single command verifies the entire proof.
