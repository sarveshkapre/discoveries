module

public import ExactPrefix

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

/-- The residue-class quintic. All coefficients are given by the two digit tables. -/
def quintic (n r : ℕ) : ℤ :=
  let t := prefixAt r n
  let x := exactAt r n
  let a := t.a
  let c := t.h*a+1
  let d := t.m*c+t.m*a+t.e
  let G := t.Q*d+t.V*c+t.U*a+t.J
  x.top*G+x.fourth*d+x.third*c+x.second*a+x.units

theorem value_eq_quintic {n r : ℕ} (hf : Fits n r) : value n r = quintic n r := by
  have hr := hf.radix
  dsimp only at hr
  unfold value quintic
  dsimp only
  rw [hr.g_eq,hr.d_eq,hr.c_eq,←hf.a_eq,←hf.h_eq]

end A369819
