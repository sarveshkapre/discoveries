# A root of order seven forces three distinct means

Let `P = ∑ᵢ sᵢ gᵢ³`, where the three real polynomials `gᵢ` each have at most two nonzero terms, all weights are nonzero and `P` is nonzero. At a nonzero real point `r` with every `gᵢ(r) ≠ 0`, define the normalized exponent mean `μᵢ = r gᵢ′(r) / gᵢ(r)`. If any two means coincide, the root multiplicity of `P` at `r` is at most six. This holds for all natural exponents, signed coefficients, monomials and negative as well as positive evaluation points. Pairwise distinct means and vanishing arm values lie outside the result.

[EqualMean.lean](../../EqualMean.lean) states the result using the upstream two-term representation `Arm` and its weighted exponent mean. Evaluating the two terms gives the derivative expression above. Arbitrary nonzero real weights include the original signed-cube weights.

## Argument and provenance

At order seven, the centered Euler moments of `P` through degree six vanish. Write `mᵢ = sᵢ gᵢ(r)³`. The first two equations give `∑ mᵢ = ∑ mᵢ μᵢ = 0`. If two means agree, subtracting their common mean times the first equation from the second leaves the third mass times its mean difference. The mass is nonzero, so all three means agree.

With a common center, each normalized cube has a moment sequence determined by its variance and skew. If the three variances are nonzero, Aargau's `equalMean_mixture` uses degrees at most six to identify the variances and skews. The three normalized sequences then agree in every degree. The masses sum to zero, so every moment of `P` vanishes and the polynomial is zero. The upstream `same_mean_zero` wrapper assumed ten moments even though its mixture lemma uses seven. [Aargau's upstream proof at the replay revision](https://github.com/open-goat/pequalnp-proofs/blob/b268b4137498b0089b15f32291548d70d2311028/lean/PEqualNP/Outside/L_gct_234.lean#L613)

The accompanying proof also treats zero variances. Name two masses `a,b`, their variances `u,v` and their skews `σ,τ`. Relabel the zero-variance arm last. The second- and third-degree equations reduce to `au+bv = auσ+bvτ = 0`. If `u ≠ 0`, these imply `σ=τ`. The fourth-degree equation then gives `au²+bv²=0`. Subtracting `v(au+bv)` shows `u=v`, which contradicts the second-degree equation because `a+b` equals the negative of the nonzero third mass. Hence `u=v=0`. All three centered sequences have value one in degree zero and zero at positive degrees, regardless of skew. This branch includes a monomial represented by two coincident exponents or a zero coefficient.

See [replay instructions](../../REPRODUCE.md) and [kernel checks](../../replay.txt). The import now points at the included extract of the pinned source.
