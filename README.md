# Nonexistence of Approximate Nash Equilibria in Two-Player Infinite Games with Eventual Perfect Monitoring: A Fixed-Delay Counterexample and a Lower-Semicontinuous Example with Three Players

Tohid Atashbar. Version 1.1, 25 December 2026. Not yet peer reviewed.

DOI (all versions): [10.5281/zenodo.25633624](https://doi.org/10.5281/zenodo.25633624). Version 1.1: [ZENODO_NEWVERSION_DOI_HERE](https://doi.org/ZENODO_NEWVERSION_DOI_HERE).

We give two complementary counterexamples to the existence of approximate Nash equilibria in infinite games with finite action sets, perfect recall, deterministic eventual perfect monitoring and bounded Borel payoffs. First, there is a game in which two players choose simultaneously from binary action sets, every action is disclosed to the opponent after a fixed delay, which may be any number of stages from two on, and there is no 10^-4-equilibrium in independent behavioral strategies when payoffs are normalized to [0,1]. The payoff depends only on the first departure dates, takes finitely many values and is continuous except at the play in which both wait for ever. The two-player theorem, including the reduction from behavioral strategies to laws of departure dates, has been formalized in Coq, with expected payoffs defined there as limits of truncated payoffs. An explicit rational profile bounds the infimum of the normalized maximum regret from above by 81/167936 < 0.000483. Second, a three-player binary game with a deterministic public signal (the maximum of the three actions) and full disclosure two stages later has no 1/(3·10^6)-equilibrium on the unit payoff scale, even though its payoffs are nonnegative and lower semicontinuous. This game takes the payoff table of an absorbing game of Flesch, Thuijsman and Vrieze (2003) and postpones the responses of the waiting players, so that no action stays hidden for ever. A four-player variant replaces the public signal by fixed pairwise delays, and two finite-horizon consistency tests, each of which can be passed at every single horizon, cannot be passed at all horizons, even at positive tolerances. Whether two players suffice with lower-semicontinuous payoffs is left open.

## Contents

- `paper/`: the text (`nonexistence_equilibria_eventual_perfect_monitoring.pdf`) and its source.
- `replication/`: seven small programs with exact finite checks, and their saved output. See its README.
- `replication/coq/`: the Coq files for the two-player theorem. See the README there.
- `SHA256SUMS`: checksums of all files.

To rebuild the PDF, run `pdflatex` three times on `paper/nonexistence_equilibria_eventual_perfect_monitoring.tex`. To run the programs: `python3 -I replication/run_all.py`.

## Results and their status

All numbered statements are proved in the text.

1. Two players, binary actions, any fixed observation delay of two or more stages: no 10^-4-equilibrium in behavioral strategies, with payoffs in [0,1] (Theorems 1 and 2). The infimum of the normalized maximum regret lies between 10^-4 and 81/167936 (Proposition 4).
2. The same payoffs have an exact equilibrium with perfect monitoring, with one stage at which both players know the past, or with suitable public coins (Propositions 5, 6 and 8).
3. Versions with perturbed payoffs, with more players and with alternating moves (Propositions 9 to 11).
4. Three players, lower-semicontinuous payoffs, full disclosure after two stages: no 1/(3·10^6)-equilibrium on the unit scale (Theorem 14). The payoff table is that of Flesch, Thuijsman and Vrieze (2003). A version with four players and pairwise disclosure only (Theorem 16).
5. Two finite-horizon tests that can be passed at each horizon but not at all horizons by one profile (Propositions 17 and 18).

The Coq files for Theorem 2 were compiled again with Coq 8.20.1 on 25 December 2026 and passed coqchk; the main theorem depends only on three standard-library axioms, sig_not_dec and sig_forall_dec (classical real numbers) and functional_extensionality_dep.

## Limits

The programs check finite cases in exact arithmetic and do not replace the proofs. The Coq files cover the two-player theorem only. It is not known whether there is a two-player example with lower-semicontinuous payoffs. That zero-sum games with eventual perfect monitoring have a value for every bounded Borel payoff is proved in a separate paper, https://github.com/tatashbar/determinacy-eventual-perfect-monitoring, and is not contradicted here.

## How this work was carried out

The modeling work in this text was carried out by the author with the use of three AI systems, Astra 6.3 (OpenAI), and Claude Fable 5.2 and Claude Opus 5.6 (Anthropic), along with his own AI modeling tool, Economic Modeling Studio ("The Studio"), https://github.com/tatashbar/Economic-Modeling-Studio, under the author's direction and step-by-step guidance. The author chose the problem, directed the work at each stage, decided which results to pursue and set the standards of verification. Under that direction the results, their proofs, the programs, the Coq files and the first version of the text were obtained with Astra. Separate checks were then made with Claude Fable 5.2 and Claude Opus 5.6. The text was read completely in six parts, each by one reader, as a referee would read it. No numbered statement was found to be false. The readings led to corrections. Hypotheses that the first version left out were added to Theorem 16 and Remark 12. The results on joint payment bins were stated as Proposition 18, and the floor and the test of Section 11 were given as formulas. The bound of Proposition 10 now includes its end point. The proofs of Lemma 3 and Propositions 4, 8, 11 and 17, and the appendix, were written out in more detail. A sentence of the informal account and the description of Proposition 6 in the introduction were corrected, and the credits to Flesch et al. (2003) and Shmaya (2011) were completed. The programs were read and run again and reproduced the stored output. They check finite cases only. The Coq files for Theorem 2 were compiled again with Coq 8.20.1 on 25 December 2026 and passed coqchk; the main theorem depends only on three standard-library axioms, sig_not_dec and sig_forall_dec (classical real numbers) and functional_extensionality_dep. In version 1.1 the credit for the example behind Shmaya's game without a value was corrected to Rosenberg and Vieille (2000), after a reader pointed out that version 1.0 named the wrong article, and a further paper on stochastic monitoring (https://doi.org/10.5281/zenodo.25638592) was cited; no statement and no proof was changed. The author has read the statements of the results and followed the overall structure of the proofs, but has not checked every argument line by line. The author is responsible for the content and for any errors. The results have not yet been peer reviewed.

See the section of that name in the text.

The views expressed in this text are those of the author and do not necessarily represent the views of the IMF, its Executive Board, or IMF management.

## Licence

Text and saved output: CC BY 4.0. Programs and Coq files: MIT. See `LICENSE`.

## Changes in version 1.1

- The credit for the example behind the game without a value at the end of Section 6 of Shmaya (2011) is corrected: it is now given to Rosenberg and Vieille (2000), https://doi.org/10.1287/moor.25.1.23.15206. Version 1.0 named another article. A reader pointed this out.
- A further paper is cited, which shows that under stochastic eventual perfect monitoring zero-sum games with bounded Borel payoffs need not have a value: https://doi.org/10.5281/zenodo.25638592.
- No statement and no proof is changed. The programs and the Coq files are unchanged.

## How to cite

Atashbar, T. (2026). *Nonexistence of Approximate Nash Equilibria in Two-Player Infinite Games with Eventual Perfect Monitoring: A Fixed-Delay Counterexample and a Lower-Semicontinuous Example with Three Players.* Version 1.1, 25 December 2026. https://doi.org/10.5281/zenodo.25633624 (all versions); https://github.com/tatashbar/nonexistence-equilibria-eventual-perfect-monitoring. See `CITATION.cff`.
