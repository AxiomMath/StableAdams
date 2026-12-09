module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.SphereFiber.SmashComparison
import StableAdams.AlgebraicTopology.Hurewicz.Whitehead.WeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.SphereFiber.HomologyIso
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.SphereSimplyConnected
import StableAdams.AlgebraicTopology.Postnikov.StageFiber
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.GLInclusionRealization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The quotient comparison `qfSphere` is a weak equivalence once `|QF|` is simply connected

* `simplyConnectedSpace_of_cubicalWeq`: simple connectivity pulls back along a cubical weak equivalence
  (`DiskSphere.simplyConnectedSpace_of_weq_rev`, in universe `0`);
* **`simplyConnectedSpace_realSing_cs`**: `|Sing (ℂ^m)⁺|` is simply connected for `m ≥ 1` (the counit is a weak
  homotopy equivalence; `(ℂ^m)⁺ = 𝕊^{2m}` is simply connected, `sc_onePoint`);
* `one_le_smashN`: a block with a positive-rank index has `N ≥ 1`;
* **`isWeakEquivalence_qfSphere`**: by the integral Whitehead theorem, the actual quotient comparison
  `qfSphere : QF ⟶ Sing 𝕊^{2N}` is a weak equivalence, given that the realization `|QF|` is simply connected (carried as an explicit instance hypothesis).
-/

open CategoryTheory Limits Opposite Topology OnePoint Simplicial StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

/-- Simple connectivity pulls back along a cubical weak equivalence. -/
theorem simplyConnectedSpace_of_cubicalWeq {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [SimplyConnectedSpace B] (g : C(A, B)) (hg : StableAdams.ArithmeticFractureSquare.Serre.IsCubicalWeakEquivalence g) :
    SimplyConnectedSpace A := by
  obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
  obtain ⟨a₀, -⟩ := hg.1 b₀
  have hpc : PathConnectedSpace A :=
    ⟨⟨a₀⟩, fun a a' => hg.2.1 a a' (PathConnectedSpace.joined (g a) (g a'))⟩
  have h2 : Subsingleton (HomotopyGroup (Fin 1) A a₀) := by
    have h1 : Subsingleton (HomotopyGroup (Fin 1) B (g a₀)) :=
      StableAdams.ArithmeticFractureSquare.SphereDegreeGen.subsingleton_pi1_of_simplyConnected (g a₀)
    exact (hg.2.2 1 a₀).1.subsingleton
  exact StableAdams.ArithmeticFractureSquare.SphereDegreeGen.simplyConnectedSpace_of_subsingleton_pi1 fun a =>
    StableAdams.ArithmeticFractureSquare.PostnikovFibers.subsingleton_homotopyGroup_of_joined (PathConnectedSpace.joined a₀ a) 1 h2

/-- **`|Sing (ℂ^m)⁺|` is simply connected** for `m ≥ 1`. -/
theorem simplyConnectedSpace_realSing_cs (m : ℕ) (hm : 1 ≤ m) :
    SimplyConnectedSpace (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of (CS (Fin m))))) := by
  exact @simplyConnectedSpace_of_cubicalWeq _ _ _ _ (DiskSphere.sc_onePoint m hm) _
    (isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence _
      (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakHomotopyEquivalence_counit (TopCat.of (CS (Fin m)))))

variable {n : ℕ} (I : Fin n → ℕ) (A : Finset (Fin n))

theorem one_le_smashN [Nonempty (PosIdx I A)] : 1 ≤ smashN I A := by
  obtain ⟨t⟩ := (inferInstance : Nonempty (PosIdx I A))
  exact Fintype.card_pos_iff.2 ⟨⟨t, ⟨0, t.2.2⟩⟩⟩

/-- **The actual quotient comparison is a weak equivalence** (given simple connectivity of `|QF|`). -/
theorem isWeakEquivalence_qfSphere [Nonempty (PosIdx I A)]
    [SimplyConnectedSpace (SSet.toTop.obj (quotFibre I A))] :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (qfSphere I A) := by
  have := simplyConnectedSpace_realSing_cs (smashN I A) (one_le_smashN I A)
  obtain ⟨p⟩ : Nonempty (SSet.toTop.obj (quotFibre I A)) := inferInstance
  exact isWeakEquivalence_of_integralHomology (qfSphere I A) p
    (fun k => isIso_homologyMap_qfSphere I A (ModuleCat.of RZ RZ) k)

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
