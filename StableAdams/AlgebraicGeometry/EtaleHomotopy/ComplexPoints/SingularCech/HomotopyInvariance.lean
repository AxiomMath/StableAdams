module

public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.HomotopyInvariance
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.Functoriality
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `SSetW`–Kan–Quillen bridge, homotopy invariance of `holim`, and the augmentation leg

* `kq_weakEquivalence_iff`: in the Kan–Quillen model `StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory`, a
  `WeakEquivalence` is exactly an `SSetW` weak equivalence (definitional);
* `kqInputs`: the Kan–Quillen `keyFacts` supply `HoLim.KQInputs` in every universe;
* `holim_weakEquivalence`: the invariance theorem `HoLim.holim_isWeakEquivalence`, in
  `WeakEquivalence` form;
* `betaRaw_weq_of_pointwise`: the augmentation leg is a weak equivalence as soon as its pointwise
  completed components are, for a coefficient functor with Kan values.

Completed and uncompleted statements are kept separate: every hypothesis here is about the completed
(after `C`) components.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty Opposite

universe w v₁ u₁ u

namespace StableAdams.AlgebraicPermutativeCategories

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

lemma kq_weakEquivalence_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    WeakEquivalence f ↔ StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f :=
  HomotopicalAlgebra.weakEquivalence_iff f

/-- The Kan–Quillen key facts, in the form used by the invariance theorem. -/
theorem kqInputs : StableAdams.EtaleHomotopyType.HoLim.KQInputs.{u} :=
  ⟨fun p hJ hw => StableAdams.GammaSpaceHomotopyTheory.KanQuillen.keyFacts.trivialFibration_of_fibration p hJ hw,
    StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences⟩

/-- **Homotopy invariance of `holim`** in the Kan–Quillen model. -/
theorem holim_weakEquivalence {J : Type u₁} [Category.{v₁} J] {F G : J ⥤ SSet.{w}} (f : F ⟶ G)
    [∀ a, SSet.KanComplex (F.obj a)] [∀ a, SSet.KanComplex (G.obj a)]
    (hf : ∀ a, WeakEquivalence (f.app a)) :
    WeakEquivalence ((StableAdams.EtaleHomotopyType.HoLim.holim J).map f) :=
  (kq_weakEquivalence_iff _).2 (StableAdams.EtaleHomotopyType.HoLim.holim_isWeakEquivalence kqInputs
    StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences f fun a => (kq_weakEquivalence_iff _).1 (hf a))

open SimplicialRigidCover StableAdams.EtaleHomotopyType HoLim

variable (Ω : Type) [Field Ω] (C : SSet.{0} ⥤ SSet.{0}) [hCK : ∀ A, SSet.KanComplex (C.obj A)]

include hCK in
/-- **The augmentation leg after completion and holim**, from its pointwise completed components. -/
theorem betaRaw_weq_of_pointwise (Xo : SimplicialObject (Over SpecC))
    (h : ∀ S : SimplicialRigidCover Ω (Xo ⋙ Over.forget SpecC), WeakEquivalence (C.map (singCechAug.app S))) :
    WeakEquivalence (betaRaw (Ω := Ω) C Xo) := by
  have h1 : ∀ a, SSet.KanComplex ((singRetS Ω Xo ⋙ C).obj a) := fun _ => hCK _
  have h2 : ∀ a, SSet.KanComplex (((fromSkeleton (SimplicialRigidCover Ω (Xo ⋙ Over.forget SpecC)) ⋙
      (Functor.const _).obj ((singBisimp ⋙ bisimplicialDiag).obj Xo)) ⋙ C).obj a) := fun _ => hCK _
  exact holim_weakEquivalence _ fun a => h _

end StableAdams.AlgebraicPermutativeCategories
