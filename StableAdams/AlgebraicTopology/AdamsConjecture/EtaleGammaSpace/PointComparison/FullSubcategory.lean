module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.ActionNerveLocallyFiniteType
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.PointComparison.GammaMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.PointComparison.ProductPairing
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The prescribed `η` on the general locally-finite-type full domain

On the domain `lftC` of simplicial complex schemes that are degreewise locally of finite type:

* `etaSrc p = ptsE (completionFunctor₀ p)`: the unbased complex points followed by the `𝔽_p`
  completion; `etaTgt p Ω = toDom ⋙ etE0 Ω (completionFunctor₀ p)`: `Ét_C = Map(K, ét_C(-))`;
* `etaLFT p Ω := EtGamma.etaNat (completionPP₀ p) : etaSrc p ⟶ etaTgt p Ω`, the prescribed `η`;
* `srcGammaLFT p hX hG e`: for `P : GradedPermCat (Over specC)` whose object and group schemes are
  locally of finite type (`hX`, `hG`; no `GoodFactors`), the normalized source Γ-space, the
  gradewise-assembled completed complex points with the global zero-grade quotient at a vertex
  `e`.
-/

universe v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StableAdams.GammaSpaceHomotopyTheory Opposite

set_option maxHeartbeats 4000000

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories

namespace FullDomain

open GradedPermCat StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections EtGamma PointsToEtaleType StableAdams.ArithmeticFractureSquare.Totalization

variable (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω]

/-- The source functor: unbased complex points followed by the literal `𝔽_p` completion. -/
abbrev etaSrc : lftC.FullSubcategory ⥤ SSet.{1} := ptsE (completionFunctor₀ p)

/-- The target functor: `Ét_C = Map(K, ét_C(-))` through the `ℂ`-linear inclusion. -/
abbrev etaTgt : lftC.FullSubcategory ⥤ SSet.{1} := toDom ⋙ etE0 Ω (completionFunctor₀ p)

/-- **The prescribed `η`** as a transformation of the unbased functors on the locally-finite-type domain. -/
abbrev etaLFT : etaSrc p ⟶ etaTgt p Ω := etaNat (Ω := Ω) (completionPP₀ p)

variable {P : GradedPermCat (Over specC)}
  (hX : ∀ i k, LocallyOfFiniteType ((P.X i).obj k).hom) (hG : ∀ i, LocallyOfFiniteType (P.G i).hom)
  (e : ((etaSrc p).obj (termC lftC lft_hT)).obj (op (SimplexCategory.mk 0)))

/-- **The normalized source Γ-space**: gradewise completed complex points, global zero-grade quotient at `e`. -/
abbrev srcGammaLFT : GammaSpace.{1} := normGammaC P lftC (lftF_hD hX hG) (etaSrc p) lft_hT e

variable {p} (hpt : P.BasepointFixed) (hcs : ConstSymm P)

end FullDomain

end StableAdams.AlgebraicPermutativeCategories
