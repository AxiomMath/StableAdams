module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.EtaleGammaSpace.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.NormalizedRigidSection
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.NormalizerModelFunctor
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rigid `z`-equivalence at zero grade

At zero grade (every `J t = 0`, in particular for `n = 0`) every degree of the actual rigid diagonal
action nerves of both systems is terminal (`isTerminal_rigN_zero`), so every map between them — in
particular `homL … (sphereZHom specC) J S` — is an isomorphism, and so is `Ét_C` of it, for
**every** coefficient functor `C`. Hence the weak-equivalence predicate for `z` holds there outright
in the Kan–Quillen model (`etZ_weq_of_isZ`), and the remaining obligation is exactly the
nonzero-grade part (`etZ_weq_iff_nonzero`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomotopicalAlgebra MorphismProperty

set_option maxHeartbeats 4000000

namespace StableAdams.AlgebraicPermutativeCategories

namespace EtGamma

open GradedPermCat StrictPermCat

variable {P Q : GradedPermCat (Over specC)} (hP : GoodFactors P) (hQ : GoodFactors Q) (F : GradedPermCat.Hom P Q)

/-- **At zero grade every map of rigid nerves induced by a functor is an isomorphism.** -/
theorem isIso_homL_of_isZ {n : ℕ} (J : Fin n → ℕ) (h : isZ J = true) (S : Finset (Fin n)) :
    IsIso (homL hP hQ F J S) := by
  have hJ := isZ_eq_true.1 h
  let tP := isTerminal_rigN_zero P J hJ S
  let tQ := isTerminal_rigN_zero Q J hJ S
  refine ⟨⟨ObjectProperty.homMk
    { app := fun s => (tP s).from _
      naturality := fun _ _ _ => (tP _).hom_ext _ _ }, ?_, ?_⟩⟩
  · exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun s => (tP s).hom_ext _ _))
  · exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun s => (tQ s).hom_ext _ _))

section systems

variable (Ω : Type) [Field Ω] (C : SSet.{0} ⥤ SSet.{0})

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-- **The rigid `z`-equivalence at zero grade**, for every coefficient functor. -/
theorem etZ_weq_of_isZ {n : ℕ} (J : Fin n → ℕ) (h : isZ J = true) (S : Finset (Fin n)) :
    WeakEquivalence ((etE0L Ω C).map (homL goodFactors_EN goodFactors_SN (sphereZHom specC) J S)) := by
  have := isIso_homL_of_isZ goodFactors_EN goodFactors_SN (sphereZHom specC) J h S
  infer_instance

/-- **The remaining obligation is the nonzero-grade part**: the weak-equivalence predicate for all
`n, J, S` is equivalent to it for the gradings with `isZ J = false`. -/
theorem etZ_weq_iff_nonzero :
    (∀ (n : ℕ) (J : Fin n → ℕ) (S : Finset (Fin n)),
        WeakEquivalence ((etE0L Ω C).map (homL goodFactors_EN goodFactors_SN (sphereZHom specC) J S))) ↔
      (∀ (n : ℕ) (J : Fin n → ℕ), isZ J = false → ∀ S : Finset (Fin n),
        WeakEquivalence ((etE0L Ω C).map (homL goodFactors_EN goodFactors_SN (sphereZHom specC) J S))) := by
  refine ⟨fun h n J _ S => h n J S, fun h n J S => ?_⟩
  cases hz : isZ J
  · exact h n J hz S
  · exact etZ_weq_of_isZ Ω C J hz S

end systems

end EtGamma

end StableAdams.AlgebraicPermutativeCategories
