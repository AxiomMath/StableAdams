module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.Galois.FullSubcategoryAction
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.PointComparison.FullSubcategory
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The equivariant prescribed `η` on the general locally-finite-type domain

`IntDescent P`: **descent of the entire pointed graded data from `ℤ`** — an integral graded permutative
category `P₀` over `Spec ℤ`, a map `β₀ : BCHom πZ P P₀` (objects, groups, units, multiplication, basepoints,
actions, tensors, symmetries over `πZ`) whose object and group components are pullback squares (the
componentwise base-change isomorphisms), and the Galois structures `βg ρ : BCHom (galSpec ρ) P P` over the
identity of the integral form. Under it:

* `etaLFT_intertwines`: `η` intertwines the semilinear source action `srcGal` and the conjugation
  target action `tgtGal` on every rigid nerve (`etaN_conj`, that is `eta_conj_of_intertwine` via
  `intBCIso β₀`).
-/

universe v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StableAdams.GammaSpaceHomotopyTheory Opposite

set_option maxHeartbeats 4000000

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories

namespace FullDomain

open GradedPermCat StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections EtGamma PointsToEtaleType StableAdams.ArithmeticFractureSquare.Totalization

/-- **Descent of the entire pointed graded data from `ℤ`**, with the Galois structures it induces. -/
structure IntDescent (P : GradedPermCat (Over specC)) where
  /-- the integral form -/
  P₀ : GradedPermCat (Over specZ)
  /-- the comparison over `πZ` (all structure: objects, groups, basepoints, actions, tensors, symmetries) -/
  β₀ : BCHom πZ P P₀
  /-- object components are base changes -/
  hpX : ∀ i s, IsPullback (β₀.φX i s).left ((P.X i).obj s).hom ((P₀.X i).obj s).hom πZ
  /-- group components are base changes -/
  hpG : ∀ i, IsPullback (β₀.φG i).left (P.G i).hom (P₀.G i).hom πZ
  /-- the Galois structures over `Spec ρ` -/
  βg : ∀ ρ : Gal ℂ, BCHom (galSpec ρ) P P
  /-- they lie over the identity of the integral form (objects) -/
  hXρ : ∀ ρ i s, (β₀.φX i s).left = ((βg ρ).φX i s).left ≫ (β₀.φX i s).left
  /-- they lie over the identity of the integral form (groups) -/
  hGρ : ∀ ρ i, (β₀.φG i).left = ((βg ρ).φG i).left ≫ (β₀.φG i).left

variable {P : GradedPermCat (Over specC)} (D : IntDescent P)

variable (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω]

/-- **`η` intertwines the source and target Galois actions on every rigid nerve.** -/
theorem etaLFT_intertwines :
    Intertwines (srcGal D.βg (completionFunctor₀ p)) (tgtGal D.βg Ω (completionFunctor₀ p)) (etaLFT p Ω) :=
  fun ρ _ J S h => etaN_conj D.β₀ D.hpX D.hpG D.βg D.hXρ D.hGρ Ω (completionPP₀ p) ρ J S h

variable (hX : ∀ i k, LocallyOfFiniteType ((P.X i).obj k).hom) (hG : ∀ i, LocallyOfFiniteType (P.G i).hom)
  (e : ((etaSrc p).obj (termC lftC lft_hT)).obj (op (SimplexCategory.mk 0)))

variable (hpt : P.BasepointFixed) (hcs : ConstSymm P)

end FullDomain

end StableAdams.AlgebraicPermutativeCategories
