module

public import StableAdams.AlgebraicTopology.AdamsConjecture.NormalizerBorel.Normalizer
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PointModel
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Teichmüller–Frobenius squares (Kitchloo, Remark 21)

Label spaces: `\overline{𝔽}_q^×` discrete, `ℂ^×` discrete (right) and `ℂ^×` analytic (left).
The maps are `Fr^q = adamsFqbar q`, `ψ = E.adamsDisc`, `(·)^q = adamsTop q`, and
`ι = ι^{top} = E.teich` (`a ↦ ι([a])`). Applying the point-space model `sphereModel i` of `𝒮^i`
(`SphereScheme/PointModel.lean`) gives the diagram of Kitchloo, Remark 21, of
simplicial topological spaces.
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.TeichFrob

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ComplexEmbedding

variable (q : ℕ) [Fact q.Prime]

/-- `\overline{𝔽}_q^×` with the discrete topology. -/
abbrev FqDisc : TopCat.{0} := TopCat.discrete.obj (Fqbar q)ˣ

/-- `ℂ^×` with the discrete topology. -/
abbrev CDisc : TopCat.{0} := TopCat.discrete.obj ℂˣ

/-- `ℂ^×` with the analytic topology. -/
abbrev CTop : TopCat.{0} := TopCat.of ℂˣ

/-- `Fr^q` on the discrete `\overline{𝔽}_q^×`. -/
def frob : FqDisc q ⟶ FqDisc q :=
  @TopCat.ofHom _ _ ⊥ ⊥ (@ContinuousMap.mk _ _ ⊥ ⊥ (adamsFqbar q) continuous_bot)

variable {q} (E : ComplexEmbedding q)

/-- `ψ` on the discrete `ℂ^×`. -/
def psiDisc : CDisc ⟶ CDisc :=
  @TopCat.ofHom _ _ ⊥ ⊥ (@ContinuousMap.mk _ _ ⊥ ⊥ E.adamsDisc continuous_bot)

/-- `ι : \overline{𝔽}_q^× → ℂ^×` (discrete target). -/
def iota : FqDisc q ⟶ CDisc :=
  @TopCat.ofHom _ _ ⊥ ⊥ (@ContinuousMap.mk _ _ ⊥ ⊥ E.teich continuous_bot)

/-- Right square on label spaces: `ψ ∘ ι = ι ∘ Fr^q`. -/
theorem iota_psiDisc : iota E ≫ psiDisc E = frob q ≫ iota E :=
  TopCat.ext fun a => by
  change E.adamsDisc (E.teich a) = E.teich (adamsFqbar q a)
  exact DFunLike.congr_fun E.adamsDisc_comp_teich a

end StableAdams.ArithmeticFractureSquare.TeichFrob

end
