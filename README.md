# Graph canonization parameterized by rank-width

Sebastian Siebertz · University of Bremen

[Read the paper](paper/rankwidth-canonization.pdf) · [LaTeX source](paper/rankwidth-canonization.tex) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25768006) · [Lean proof guide](Verification.md)

Given a vertex-colored graph on $n$ vertices of rank-width $k$, the algorithm constructs a canonical copy in time $2^{O(k^2)}n^{O(1)}$.
It describes all isomorphisms to this copy by giving one labeling and generators of the automorphism group.
No rank decomposition is required as input.

Section 2 gives an outline of the proof.
For the formal result, start with [HighLevel.lean](Rankwidth/HighLevel.lean).
Lean checks output correctness and a bound on the number of high-level operations under the [prediction hypothesis](Rankwidth/FarRule.lean) and the color encoding assumptions described in the [guide](Verification.md).
The paper analyzes the cost of implementing those operations.

## Check the proofs

With [Elan](https://github.com/leanprover/elan) installed, run the following commands at the root of this repository.

```sh
lake exe cache get
sh verify.sh
```

The script builds the proofs, audits their axioms and replays the project modules with Lean's kernel.
The toolchain and dependencies are pinned in the repository.

## Build the paper

The source includes the figures and bibliography.
With a full TeX Live installation, run

```sh
cd paper
latexmk -pdf rankwidth-canonization.tex
```

## License

The paper and its LaTeX source in [paper/](paper/) are © 2026 Sebastian Siebertz and licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
This license applies only to the paper and its source.
