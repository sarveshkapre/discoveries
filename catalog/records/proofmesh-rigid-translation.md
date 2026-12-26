# Exact contact times along a translation

Geometry · 2026-12-15 · Verified geometry

**Question.** Can two triangles meet between sampled positions?

**Result.** A rational interval describes every real time of contact for a pair, with reversed endpoints for the empty case. A mesh uses the union over its pairs. Two parallel panels meet only at time 1/3.

**Verification.** Lean proof. Contact concerns the surfaces. Positive tolerance applies separately to each coordinate. A short certificate can prove both endpoints.

**Method and credit.** Helly’s theorem gives the upper bounds. Basu, Chen, Conforti and Jiang study optimization certificates. Sherali, Smith and Selim use linear programming for collisions. The paper credits separating axes, collision culling and prior formalization work. The MIT notice for adapted ProofMesh routines is included. Sarvesh Kapre directed the geometry study. OpenAI Codex assisted with the construction, proof, formalization, checks and writing.

**In this archive.** [Sharp row bounds for contact times of translating simplices](<../../solves/proofmesh-geometry/>)

## Sources

- [Eberly on moving convex objects](<https://www.geometrictools.com/Documentation/MethodOfSeparatingAxes.pdf>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/cf9845d863256ecc461906d12301ea8c12a7ac0d/solves/proofmesh-geometry/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/02ef3cfeef9c83dd628ff037170a4cc2b78b3b2d/solves/proofmesh-geometry>)
- [Helly systems and certificates](<https://arxiv.org/abs/2111.05225>)
- [Collision models](<https://doi.org/10.1016/S0377-2217(00)00324-6>)
- [Formalized duality](<https://doi.org/10.46298/afm.14253>)
- [Subspace self-collision culling](<https://viterbi-web.usc.edu/~jbarbic/selfCD/>)
- [Energy-based self-collision culling](<https://www.cs.cornell.edu/projects/escc/>)
- [IEEE arithmetic](<https://docs.oracle.com/cd/E19957-01/806-3568/ncg_math.html>)
- [PLY format](<https://www.loc.gov/preservation/digital/formats/fdd/fdd000501.shtml>)
- [ProofMesh · proofs and checks v1.0.0](<https://doi.org/10.5281/zenodo.25657305>)
