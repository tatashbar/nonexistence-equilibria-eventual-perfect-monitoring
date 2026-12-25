# Coq files for the two-player theorem

Eight files, standard library only, without `Admitted`, `Axiom` or `Parameter`. They formalize Theorem 2 of the text, and with it the nonexistence statement of Theorem 1.

The Coq files for Theorem 2 were compiled again with Coq 8.20.1 on 25 December 2026 and passed coqchk; the main theorem depends only on three standard-library axioms, sig_not_dec and sig_forall_dec (classical real numbers) and functional_extensionality_dep.

## How to compile

`sh build.sh` compiles a copy in a temporary directory in the order `Laws Fubini Core Payoff SharpA Game SharpB Main`, prints the axioms used and checks the compiled files with `coqchk`. It needs `coqc` and `coqchk`. `build.log` is the output of the same commands, run one by one with Coq 8.20.1.

## Main statements (`Main.v`)

- `Sharp_A`, `Sharp_A_normalised`, `Sharp_A_laws`: no pair of laws of departure dates is a 10^-4-equilibrium.
- `Sharp_B`: for every fixed delay d >= 2 no pair of behavioral strategies is a 10^-4-equilibrium for the normalized payoffs; deviations range over all behavioral strategies.
- `Sharp_B_general`: the same for every monitoring with delay at least two.
- `Monitoring`: perfect recall and eventual perfect monitoring for fixed delays.
- `payoffs_exist`: the payoffs of the game exist and lie in [0,1].

## What is not formalized

The payoff of the game is defined as the limit of the expected payoffs over the first m stages. That this limit is the integral over infinite plays, that every law on the dates comes from a strategy (not needed for the theorem), and that the payoffs are Borel, take finitely many values and are continuous except at one play, is proved only in the text. The same holds for all other results of the text, among them the upper bound 81/167936 and the results for three and more players.
