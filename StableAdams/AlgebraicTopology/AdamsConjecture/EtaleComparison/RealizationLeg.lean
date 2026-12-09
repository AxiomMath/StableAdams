module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Descent.Realization
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.BetaTarget
public import StableAdams.AlgebraicTopology.Completion.Product.Pairing
public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.Fibrant
public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.KanQuillen
public import StableAdams.AlgebraicTopology.Completion.ModPHomotopyInvariance
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realization leg: `diag Sing(X^{an}) ⟶ Sing |X^{an}|` after completion

* `weq_of_preserves_rlpI`: a functor `G : SSet.{w} ⥤ SSet.{w'}` that preserves trivial fibrations takes
  weak equivalences between Kan complexes to weak equivalences. This is K. S. Brown's factorization,
  the argument of `ihom_isWeakEquivalence` stated for any such functor. It applies to
  `SSet.uliftFunctor` (`HoLim.rlp_I_uliftFunctor_map`).
* `cMap_isWeak`: the strict comparison `cMap X : diag Sing(X^{an}) ⟶ Sing |X^{an}|` is a weak
  equivalence for a CGWH proper analytic simplicial space.
* `realLeg X C := ulift C(cMap X)`: a strict **forward** arrow
  `liftTarget C X ⟶ ulift C(Sing |X^{an}|)`. For the literal completion and a CGWH proper analytic
  simplicial space it is a weak equivalence (`realLeg_isWeak`).
-/

noncomputable section

universe w w'

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory
  MonoidalClosed HomotopicalAlgebra SSet

open SSet.modelCategoryQuillen (I)

namespace StableAdams.EtaleHomotopyType

namespace RigidNerveEtaleComparison

open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover HoLim
  StableAdams.ArithmeticFractureSquare.Totalization AnalyticMiddle

/-- **A functor preserving trivial fibrations preserves weak equivalences between Kan complexes.** -/
theorem weq_of_preserves_rlpI (G : SSet.{w} ⥤ SSet.{w'})
    (hG : ∀ {X Y : SSet.{w}} (p : X ⟶ Y), I.rlp p → I.rlp (G.map p))
    {X Y : SSet.{w}} [hX : KanComplex X] [hY : KanComplex Y] (f : X ⟶ Y)
    (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (G.map f) := by
  let F : Discrete PUnit.{1} ⥤ SSet.{w} := (Functor.const _).obj X
  let G' : Discrete PUnit.{1} ⥤ SSet.{w} := (Functor.const _).obj Y
  let ff : F ⟶ G' := (Functor.const _).map f
  have : ∀ a, KanComplex (F.obj a) := fun _ => hX
  have : ∀ a, KanComplex (G'.obj a) := fun _ => hY
  let a : Discrete PUnit.{1} := ⟨⟨⟩⟩
  have hsq : (HoLim.mps ff).app a ≫ (HoLim.mpq ff).app a = 𝟙 _ := by
    rw [← NatTrans.comp_app, HoLim.mps_mpq]; rfl
  have hsr : (HoLim.mps ff).app a ≫ (HoLim.mpr ff).app a = f := by
    rw [← NatTrans.comp_app, HoLim.mps_mpr]; rfl
  have hqI := HoLim.rlp_I_mpq ff a
  have hrJ := HoLim.rlp_J_mpr ff a
  have hq : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((HoLim.mpq ff).app a) :=
    HoLim.kqInputs.{w}.rlp_I_le_weakEquivalences _ hqI
  have hs : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((HoLim.mps ff).app a) :=
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left hq (by rw [hsq]; exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _)
  have hr : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((HoLim.mpr ff).app a) :=
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_right hs (by rw [hsr]; exact hf)
  have hrI := HoLim.kqInputs.{w}.trivialFibration_of_fibration _ hrJ hr
  have hQ : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (G.map ((HoLim.mpq ff).app a)) :=
    HoLim.kqInputs.{w'}.rlp_I_le_weakEquivalences _ (hG _ hqI)
  have hR : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (G.map ((HoLim.mpr ff).app a)) :=
    HoLim.kqInputs.{w'}.rlp_I_le_weakEquivalences _ (hG _ hrI)
  have hS : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (G.map ((HoLim.mps ff).app a)) := by
    refine StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left hQ ?_
    rw [← CategoryTheory.Functor.map_comp, hsq, CategoryTheory.Functor.map_id]
    exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _
  rw [← hsr, CategoryTheory.Functor.map_comp]
  exact hS.comp hR

/-- `ulift` preserves weak equivalences between Kan complexes. -/
theorem ulift_isWeak {X Y : SSet.{0}} [KanComplex X] [KanComplex Y] (f : X ⟶ Y)
    (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (SSet.uliftFunctor.{1, 0}.map f) :=
  weq_of_preserves_rlpI SSet.uliftFunctor.{1, 0} (fun p hp => rlp_I_uliftFunctor_map.{0, 1} p hp) f hf

variable (X : SimplicialObject (Over SpecC))

/-- **The realization comparison is a weak equivalence** for a CGWH proper analytic simplicial space. -/
theorem cMap_isWeak (hZ : StableAdams.SimplicialSpaceRealization.IsCGWHSimplicial (Zan X))
    (hP : StableAdams.SimplicialSpaceRealization.IsProperSimplicialSpace (Zan X)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (cMap X) :=
  (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakEquivalence_unit _).comp
    (sing_weq (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.qZ (Zan X))) (StableAdams.SimplicialSpaceRealization.isWeak_qZ hZ hP))

variable (C : SSet.{0} ⥤ SSet.{0})

/-- The realization leg `ulift C(diag Sing) ⟶ ulift C(Sing |X^{an}|)`. -/
def realLeg : liftTarget C X ⟶ SSet.uliftFunctor.{1, 0}.obj (C.obj (TopCat.toSSet.obj (realAn X))) :=
  SSet.uliftFunctor.map (C.map (cMap X))

variable (p : ℕ) [Fact p.Prime]

theorem realLeg_isWeak (hZ : StableAdams.SimplicialSpaceRealization.IsCGWHSimplicial (Zan X))
    (hP : StableAdams.SimplicialSpaceRealization.IsProperSimplicialSpace (Zan X)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (realLeg X (completionFunctor₀ p)) := by
  have := StableAdams.ArithmeticFractureSquare.BKCoefficient.completion₀_kanComplex p
  exact ulift_isWeak _ (StableAdams.ArithmeticFractureSquare.BKCoefficient.completion₀_map_isWeakEquivalence p _ (cMap_isWeak X hZ hP))

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

end RigidNerveEtaleComparison

end StableAdams.EtaleHomotopyType
