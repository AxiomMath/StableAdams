module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.ConstantSymmetryLabels
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.BasepointFixed
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.RowLegs
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The uncompleted points Γ-spaces

* `completionUnit₀_naturality`: the unit `𝟭 ⟶ (-)^_p` of the literal `𝔽_p` completion
  `completionFunctor₀ p` is natural;
* `ptUS`, `ptUEN`, `ptUGL`: the uncompleted points Γ-spaces with rigid sections of `𝒮`, `𝒟¹`,
  `GL(𝒟)`.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

section Unit

open StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine SSet

variable (p : ℕ) [Fact p.Prime]

/-- Naturality of the literal completion unit. -/
theorem completionUnit₀_naturality {X Y : SSet.{0}} (φ : X ⟶ Y) :
    φ ≫ completionUnit₀ p Y = completionUnit₀ p X ≫ (completionFunctor₀ p).map φ := by
  refine (comp_totLift φ _).trans
    (Eq.trans ?_ (totLift_comp _ (resolutionMap (simplicialMonad (ZMod p)) φ)).symm)
  congr 1
  refine NatTrans.ext (funext fun n => ?_)
  change 𝟙 _ ≫ φ ≫ coaug (simplicialMonad (ZMod p)) Y n =
    𝟙 _ ≫ coaug (simplicialMonad (ZMod p)) X n ≫ pwMap _ (n.len + 1) φ
  rw [Category.id_comp, Category.id_comp]
  exact (wordMap_natural (simplicialMonad (ZMod p)) X φ (Fin.elim0 : Fin 0 → Fin (n.len + 1))
    (monotone_elim0 _)).symm

end Unit

variable (p : ℕ) [Fact p.Prime]

/-- The uncompleted points Γ-space of `𝒮`. -/
abbrev ptUS (e : Vtx (ptsF (𝟭 SSet.{0}))) :=
  etRigObj _ goodFactors_SN (basepointFixed_SN specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_SN specC) (ptsF (𝟭 SSet.{0})) e

/-- The uncompleted points Γ-space of `𝒟¹`. -/
abbrev ptUEN (e : Vtx (ptsF (𝟭 SSet.{0}))) :=
  etRigObj _ goodFactors_EN (basepointFixed_EN specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_EN specC) (ptsF (𝟭 SSet.{0})) e

/-- The uncompleted points Γ-space of `GL(𝒟)`. -/
abbrev ptUGL (e : Vtx (ptsF (𝟭 SSet.{0}))) :=
  etRigObj _ goodFactors_DGL (basepointFixed_DGL specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_DGL specC) (ptsF (𝟭 SSet.{0})) e

end StableAdams.ArithmeticFractureSquare.ModP.Et
