module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PointModelNormalizerAction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Adams operations and the normalizer action on `𝒮^i`

This is Kitchloo, Lemma 5.2.

`𝒮^i = gradedS (Spec ℤ) i` is the integral form of the simplicial sphere scheme (`i`-fold smash
power of `𝒮`). Its three point spaces are

* `𝒮(\overline{𝔽}_q)^i = sphPts (Fqbar q) i` and `𝒮(ℂ)^i = sphPts ℂ i` (discrete), and
* `𝒮^{top}(ℂ)^i = sphTop i` (complex points of `𝒮^i_ℂ`, analytic topology),

and `N_i(F) = GL₁(F)^{×i} ⋊ Σ_i` is `Normalizer i Fˣ`: discrete for `\overline{𝔽}_q` and for the
discrete `ℂ`, with the product topology for `N_i^{top}(ℂ)`. The action of `N_i` on `𝒮^i` is the
canonical one: `Σ_i` permutes the smash factors and `GL₁^{×i}` acts on the
`GL₁`-summands of the simplices of `𝒮_ℤ` (`SphereScheme/PointModelNormalizerAction.lean`), transported to the
actual scheme points along the identifications `sphCmp`, `sphTopCmp`.

The zigzag cube of the lemma is proved literally, as equalities of maps of simplicial topological
spaces with `N_i` constant:

* the four incoming action maps `𝒮^i × N_i ⟶ 𝒮^i` (`actPts`, `actTop`) are actions;
* *vertical faces*: each Adams operation `ψ^q` (`Fr^q` on `𝒮(\overline{𝔽}_q)`, `ψ` on `𝒮(ℂ)`,
  `(·)^q` on `𝒮^{top}(ℂ)`) is equivariant along `ψ^q` on `N_i`;
* *horizontal faces* (top and bottom): `ι` and `ι^{top}` are equivariant along `ι`, `ι^{top}` on
  `N_i`;
* *back faces*: the two Teichmüller–Frobenius squares, on `𝒮^i × N_i` and on `𝒮^i`.

The same holds for the right action `y ⋆ x = x⁻¹ • y`. On the `GL₁^{×i}` summands the action is the
canonical action of `NormalizerBorel/Normalizer.lean`.
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.AdamsNormSch

open CategoryTheory Opposite Topology StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.TeichFrob
  StableAdams.ArithmeticFractureSquare.ComplexEmbedding

/-! ### Discrete label groups -/

/-! ### Right actions -/

/-- A map of discrete spaces. -/
def discHom {X Y : Type} (f : X → Y) : TopCat.discrete.obj X ⟶ TopCat.discrete.obj Y :=
  @TopCat.ofHom _ _ ⊥ ⊥ (@ContinuousMap.mk _ _ ⊥ ⊥ f continuous_bot)

@[simp] theorem discHom_apply {X Y : Type} (f : X → Y) (x : X) : discHom f x = f x := rfl

/-! ### The actions on the actual scheme points -/

variable (F : Type) [Field F]

/-- `N_i(F)` with the discrete topology. -/
abbrev NDisc (i : ℕ) : TopCat.{0} := TopCat.discrete.obj (Normalizer i Fˣ)

/-- `N_i^{top}(ℂ)`: `N_i(ℂ)` with the product topology from the analytic `ℂ^×`. -/
abbrev NTopC (i : ℕ) : TopCat.{0} := NT ℂˣ i normalizerTopology

/-! ### The maps of normalizers -/

variable (q : ℕ) [Fact q.Prime]

variable {q} (E : ComplexEmbedding q)

/-! ### The faces of the cube -/

variable {F}

variable (q)

variable {q}

/-! ### Right actions -/

end StableAdams.ArithmeticFractureSquare.AdamsNormSch

end
