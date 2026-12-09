module

public import StableAdams.AlgebraicTopology.ClassifyingSpace.Circle.NerveLevels
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.GLInclusion
public import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.RationalHomology
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.TopologicalGroupProduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rational homology invariance of singular bars under homotopy equivalences of groups

If a continuous homomorphism `f : H →* G` is the forward map of a homotopy equivalence of spaces,
then every nerve-level map `N_p(*, H) ≅ Hᵖ → Gᵖ ≅ N_p(*, G)` is a homotopy equivalence, so the
induced map of selected singular bars is a rational homology isomorphism. Applied to the polar
deformations, the inclusion-induced arrows `B_sing U(n) → B_sing GL_n`, `B_sing N_n^c → B_sing N_n`
and `B_sing T_n^c → B_sing T_n` are rational homology isomorphisms for every `n ≥ 0`.
-/

noncomputable section

open CategoryTheory StableAdams.SectionedFibrationClassification Opposite ContinuousMap
open scoped Simplicial

namespace StableAdams.ConnectiveComplexKTheory

/-- Level homotopy equivalences given as `ContinuousMap.HomotopyEquiv` with the level maps as forward
maps. -/
theorem quasiIso_singNerveMap_of_level_homotopyEquiv' {A B : ContArrowCat.{0}}
    (Φ : ContArrowFunctor A B)
    (e : ∀ p : ℕ, HomotopyEquiv (A.internalNerve.obj (op ⦋p⦌)) (B.internalNerve.obj (op ⦋p⦌)))
    (he : ∀ p, ⇑(e p).toFun = ⇑(Φ.nerveMap.app (op ⦋p⦌))) :
    QuasiIso (SSet.chainComplexMap Φ.singNerveMap ratCoeff) := by
  refine quasiIso_singNerveMap_of_level_homotopyEquiv Φ (fun p => TopCat.ofHom (e p).invFun)
    (fun p => ?_) (fun p => ?_)
  · refine (e p).left_inv.some.cast ?_ rfl
    ext x
    change (e p).invFun ((e p).toFun x) = (e p).invFun ((Φ.nerveMap.app (op ⦋p⦌)) x)
    rw [he p]
  · refine (e p).right_inv.some.cast ?_ rfl
    ext x
    change (e p).toFun ((e p).invFun x) = (Φ.nerveMap.app (op ⦋p⦌)) ((e p).invFun x)
    rw [he p]

variable {H G : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SequentialSpace H]
  [T2Space H] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SequentialSpace G]
  [T2Space G]

/-- The level homotopy equivalence `N_p(*, H) ≃ₕ N_p(*, G)` induced by `e : H ≃ₕ G`. -/
def barLevelHomotopyEquiv (e : H ≃ₕ G) (p : ℕ)
    [UCompactlyGeneratedSpace.{0} (PUnit.{1} × (Fin p → H))]
    [UCompactlyGeneratedSpace.{0} (PUnit.{1} × (Fin p → G))] :
    HomotopyEquiv ((barCat H).internalNerve.obj (op ⦋p⦌)) ((barCat G).internalNerve.obj (op ⦋p⦌)) :=
  (barLevelHomeomorph H p).toHomotopyEquiv.trans
    ((HomotopyEquiv.piCongrRight fun _ => e).trans (barLevelHomeomorph G p).symm.toHomotopyEquiv)

theorem barLevelHomotopyEquiv_apply (f : H →* G) (hf : Continuous f) (e : H ≃ₕ G)
    (he : ∀ x, e x = f x) (p : ℕ)
    [UCompactlyGeneratedSpace.{0} (PUnit.{1} × (Fin p → H))]
    [UCompactlyGeneratedSpace.{0} (PUnit.{1} × (Fin p → G))] :
    ⇑(barLevelHomotopyEquiv e p).toFun = ⇑((barFunctor f hf).nerveMap.app (op ⦋p⦌)) := by
  funext F
  apply barLevel_ext
  change ((pointAction G).ofLevel ((barLevelHomeomorph G p).symm
      (fun i => e ((barLevelHomeomorph H p) F i)))).2 = fun i => f (((pointAction H).ofLevel F).2 i)
  have : ((pointAction G).ofLevel ((barLevelHomeomorph G p).symm
      (fun i => e ((barLevelHomeomorph H p) F i)))).2 =
      (barLevelHomeomorph G p) ((barLevelHomeomorph G p).symm
        (fun i => e ((barLevelHomeomorph H p) F i))) := rfl
  rw [this, Homeomorph.apply_symm_apply]
  funext i
  exact he _

/-- **Group invariance of the selected bar, rationally.** -/
theorem quasiIso_singBarMap_of_homotopyEquiv (f : H →* G) (hf : Continuous f) (e : H ≃ₕ G)
    (he : ∀ x, e x = f x)
    [∀ p, UCompactlyGeneratedSpace.{0} (PUnit.{1} × (Fin p → H))]
    [∀ p, UCompactlyGeneratedSpace.{0} (PUnit.{1} × (Fin p → G))] :
    QuasiIso (SSet.chainComplexMap (singBarMap f hf) ratCoeff) :=
  quasiIso_singNerveMap_of_level_homotopyEquiv' (barFunctor f hf)
    (fun p => barLevelHomotopyEquiv e p) (fun p => barLevelHomotopyEquiv_apply f hf e he p)

theorem isIso_homologyMap_singBarMap_of_homotopyEquiv (f : H →* G) (hf : Continuous f)
    (e : H ≃ₕ G) (he : ∀ x, e x = f x)
    [∀ p, UCompactlyGeneratedSpace.{0} (PUnit.{1} × (Fin p → H))]
    [∀ p, UCompactlyGeneratedSpace.{0} (PUnit.{1} × (Fin p → G))] (n : ℕ) :
    IsIso (SSet.homologyMap (singBarMap f hf) ratCoeff n) := by
  have := quasiIso_singBarMap_of_homotopyEquiv f hf e he
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).mp inferInstance

/-! ### The maximal-compact comparisons -/

open StableAdams.PolarDeformationRetraction

/-- **`B_sing U(n) → B_sing GL_n` is a rational homology isomorphism** in every degree, for every
`n ≥ 0`; the arrow is induced by the inclusion homomorphism. -/
theorem isIso_homologyMap_unitaryBarComparison (n k : ℕ) :
    IsIso (SSet.homologyMap (unitaryBarComparison n) ratCoeff k) := by
  obtain ⟨e, he⟩ := unitary_inclusion_homotopyEquiv n
  exact isIso_homologyMap_singBarMap_of_homotopyEquiv _ _ e he k

/-- **`B_sing N_n^c → B_sing N_n` is a rational homology isomorphism.** -/
theorem isIso_homologyMap_monomialBarComparison (n k : ℕ) :
    IsIso (SSet.homologyMap (monomialBarComparison n) ratCoeff k) := by
  obtain ⟨e, he⟩ := monomial_inclusion_homotopyEquiv n
  exact isIso_homologyMap_singBarMap_of_homotopyEquiv _ _ e (fun x => Subtype.ext (he x)) k

end StableAdams.ConnectiveComplexKTheory
