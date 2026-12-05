# Default attributes on new triangulation edges

Geometry processing · 2026-12-04 · Software contribution

**Question.** Should a newly created mesh diagonal inherit the mark shared by all existing boundary edges?

**Result.** The original triangulation could mark the new diagonal when every boundary edge was marked. The fix gives newly created edges the attribute type’s default and preserves existing edge attributes. The extended test fixture checks both cases.

**Verification.** Published on the contributor’s fork.

**Method and credit.** flayio reported the behavior in Blender issue 162709. Sarvesh Kapre published the C++ change and regression fixture in two commits. Applying the reviewed patch to the recorded base reproduces the published C++ blob, and the test file matches the fork’s Git LFS pointer. The upstream issue was open when checked on December 5.

## Sources

- [Original Blender report by flayio](<https://projects.blender.org/blender/blender/issues/162709>)
- [Geometry fix on the contributor’s fork](<https://projects.blender.org/sarvesh-kapre/blender/commit/8a3b2363633b066ebb4725f9afd2c54c5a5ac001>)
- [Regression fixture on the contributor’s fork](<https://projects.blender.org/sarvesh-kapre/blender/commit/0d774c012de1dee76fcc833e1ced35a7bec3fc1a>)
