# Exact finite checks

Seven small programs in Python 3. They use only the standard library, exact fractions and fixed random seeds. Run them from the repository root:

```
python3 -I replication/run_all.py
```

`run_all.py` runs the seven programs, prints their output and compares it with `expected_output.txt`. It takes about a minute or less. Each program can also be run alone.

| Program | What it checks | Place in the text |
| --- | --- | --- |
| `two_player_identities.py` | Formulas (1) to (8) on 1500 random pairs of laws; the constants of the three cases; the numbers in the propositions on perfect monitoring, bursts and public coins | Theorem 2; Propositions 5, 7 and 8 |
| `two_player_reduction.py` | The payoff formula of the reduction and the bounds for more players, on finite game trees with random reactive strategies; with delay one the formula fails, as it should | Lemma 3; Proposition 10 |
| `regret_upper_bound.py` | The two laws with maximum regret 81/167936, against all pure dates | Proposition 4 |
| `alternating_moves.py` | The formulas and the reduction for the game with alternating moves | Proposition 11 |
| `more_players.py` | The pathwise claims in the proof for more players; the equilibrium with perfect monitoring | Propositions 10 and 5 |
| `three_player_table.py` | The table inequalities and the constants of the three-player proof | Theorem 14 |
| `three_player_finite_tests.py` | The constants for four players and for the two finite tests; finite cases of the strategy reduction | Theorem 16; Propositions 17 and 18 |

`two_player_game.py` and `alternating_game.py` contain the payoff rules. In the output, (corner), (R), (Q), (ub), (ub2), (bb), (cc) and (ss) are the displays (1) to (8) of the text in this order; "burst", "coin" and "perfect" are Propositions 7, 8 and 5.

All checks are finite. They do not replace the proofs.

The folder `coq` contains the Coq files for the two-player theorem.
