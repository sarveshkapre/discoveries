# Verification record

Archive check on December 4, 2026.

Both standalone Python implementations completed. The symmetry-reduced calculation returns a lower bound of 14 and checks the upper circuit on all 512 graphs. The labeled implementation independently reaches the same lower bound.

```text
Restriction classes: 56
Input edge fixed absent: 9
Input edge fixed present: 12
Unrestricted monotone DAG lower bound: 14
Known 14-gate upper witness: 512/512 inputs passed
```

```text
class count 1665
8 (10, 17, 84, 98, 140, 161) bound 12 depth 4 visits 3666
8 (12, 33, 84, 98, 266, 273) bound 12 depth 4 visits 3721
8 (20, 34, 140, 161, 266, 273) bound 12 depth 4 visits 3890
8 (66, 84, 129, 140, 266, 273) bound 12 depth 4 visits 3694
8 (68, 98, 140, 161, 257, 266) bound 12 depth 4 visits 3823
8 (80, 98, 136, 161, 266, 273) bound 12 depth 4 visits 3867
8 (84, 96, 140, 161, 264, 273) bound 12 depth 4 visits 3865
8 (84, 98, 132, 161, 258, 273) bound 12 depth 4 visits 3992
8 (84, 98, 140, 160, 266, 272) bound 12 depth 4 visits 3917
8 (84, 98, 140, 161) bound 9 depth 1 visits 194
8 (84, 98, 140, 266) bound 9 depth 1 visits 317
8 (84, 98, 161, 273) bound 9 depth 1 visits 357
8 (84, 98, 266, 273) bound 9 depth 1 visits 156
8 (84, 140, 161, 273) bound 9 depth 1 visits 311
8 (84, 140, 266, 273) bound 9 depth 1 visits 234
8 (98, 140, 161, 266) bound 9 depth 1 visits 274
8 (98, 161, 266, 273) bound 9 depth 1 visits 299
8 (140, 161, 266, 273) bound 9 depth 1 visits 317
9 (84, 98, 140, 161, 266, 273) bound 14 depth 1 visits 78
root 14
```

Lean 4.36.0 also compiled the three archived modules against the PEqualNP definitions at `e6bfe1a56efc768d244627b78f175b18de1acd6f`. The mathematical lower bound uses the finite enumeration.
