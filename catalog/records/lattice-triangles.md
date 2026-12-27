# Equilateral triangles on integer spheres up to cubic symmetry

Lattice geometry · 2026-12-26 · Research result

**Question.** How many unordered equilateral triangles in the three-dimensional integer lattice have centre zero and squared radius 2n?

**Result.** A divisor formula counts the triangles for every n. It gives the primitive count and the number up to signed coordinate permutations, with two symmetry corrections. Earlier work already implied which radii occur.

**Verification.** Written proof with independent enumeration through n = 5,000. Author preprint. The mathematical proof is in the paper. The C++ test lists every triangle in each shell independently and reduces it under every signed permutation. It uses no parametrization to identify the solutions. The resulting arithmetic and orbit counts agree for 1 through 5,000.

**Priority unresolved.** Chandler and Ionascu give the possible radii. Oktar proves divisibility by eight. Li Jiacun and Kapre both date their papers December 26. Li’s archived p. 3 gives the same sum with P(d) = 8g(d) for odd d and r = 6h. The DOI timestamps alone do not order public proofs. Kapre also counts symmetry classes. [Literature review](<../../PRIORITY.md#lattice-triangles>) · [OEIS A401850](<https://oeis.org/A401850>) · [Chandler and Ionascu](<https://arxiv.org/abs/0710.0708>) · [Li, first posting](<https://www.alphaxiv.org/abs/2612.lattice-point-equilateral-triangle-countingv1>) · [Li, archived edition](<https://doi.org/10.5281/zenodo.25683643>) · [Kapre’s deposit](<https://doi.org/10.5281/zenodo.25661841>) · [Later squarefree proof](<https://github.com/khaledm115/oeis-A401850/blob/f5fb1e575d905dd74fa6476a8ceef9457f43d362/A401850.lean>) · [Earlier divisibility proof](<https://github.com/yigitefeoktar/lean-verified-conjectures/blob/75312f6e1c67d67851d794c443418d7e481af073/proofs/A401850.md>) · [Li · DOI](<https://doi.org/10.83249/h5r5-6408>)

**Method and credit.** Sarvesh Kapre directed the investigation and reviewed the preprint. OpenAI Codex developed the count, wrote the enumeration and drafted the paper. The support criterion follows from earlier work by Ionascu.

**In this archive.** [Equilateral triangles on integer spheres up to cubic symmetry](<../../solves/lattice-triangles/>)

## Sources

- [M. Elgamal, OEIS A401850](<https://oeis.org/A401850>)
- [Author preprint](<https://github.com/sarveshkapre/discoveries/blob/main/solves/lattice-triangles/paper.pdf>)
- [Proof and verification files](<https://github.com/sarveshkapre/discoveries/tree/main/solves/lattice-triangles>)
- [Zenodo preprint](<https://doi.org/10.5281/zenodo.25661841>)
- [alphaXiv AI Track](<https://www.alphaxiv.org/abs/2612.equilateral-triangles-integer-spheres>)
