module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.SingularNerve
public import StableAdams.Topology.Homotopy.Cofibration.CompactlyGenerated
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Tactic.Measurability.Init
public import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homeomorphic internal functors induce isomorphisms of singular nerves

If a continuous internal functor `Φ : A ⟶ B` is a homeomorphism on objects and on arrows, its
inverse functions form a continuous internal functor (`inverseOf`), and `B_sing Φ` is an
isomorphism of simplicial sets (`isIso_singNerveMap_of_homeomorph`).
-/

noncomputable section

open StableAdams.SectionedFibrationClassification CategoryTheory

namespace StableAdams.ConnectiveComplexKTheory.Graded

variable {A B : ContArrowCat.{0}} (Φ : ContArrowFunctor A B) (eo : A.Ob ≃ₜ B.Ob)
  (em : A.Mor ≃ₜ B.Mor) (ho : ∀ a, eo a = Φ.obMap a) (hm : ∀ f, em f = Φ.morMap f)

theorem fext {Φ Ψ : ContArrowFunctor A B} (hob : ∀ a, Φ.obMap a = Ψ.obMap a)
    (hmor : ∀ f, Φ.morMap f = Ψ.morMap f) : Φ = Ψ := by
  cases Φ; cases Ψ
  dsimp only at hob hmor
  obtain rfl := funext hob
  obtain rfl := funext hmor
  rfl

theorem comp_congr_args (C : ContArrowCat.{0}) {f f' g g' : C.Mor} (hf : f = f') (hg : g = g')
    (h : C.tgt f = C.src g) (h' : C.tgt f' = C.src g') : C.comp f g h = C.comp f' g' h' := by
  subst hf hg; rfl

include ho hm in
theorem src_symm (g : B.Mor) : A.src (em.symm g) = eo.symm (B.src g) := by
  apply eo.injective
  rw [eo.apply_symm_apply, ho, ← Φ.src_morMap, ← hm, em.apply_symm_apply]

include ho hm in
theorem tgt_symm (g : B.Mor) : A.tgt (em.symm g) = eo.symm (B.tgt g) := by
  apply eo.injective
  rw [eo.apply_symm_apply, ho, ← Φ.tgt_morMap, ← hm, em.apply_symm_apply]

/-- **The inverse internal functor.** -/
def inverseOf : ContArrowFunctor B A where
  obMap := eo.symm
  morMap := em.symm
  continuous_obMap := eo.symm.continuous
  continuous_morMap := em.symm.continuous
  src_morMap g := src_symm Φ eo em ho hm g
  tgt_morMap g := tgt_symm Φ eo em ho hm g
  morMap_ident b := by
    apply em.injective
    rw [em.apply_symm_apply, hm, Φ.morMap_ident, ← ho, eo.apply_symm_apply]
  morMap_comp f g h := by
    apply em.injective
    rw [em.apply_symm_apply, hm, Φ.morMap_comp]
    exact comp_congr_args B (by rw [← hm, em.apply_symm_apply]) (by rw [← hm, em.apply_symm_apply])
      _ _

include eo em ho hm in
/-- **A homeomorphic internal functor induces an isomorphism of singular nerves.** -/
theorem isIso_singNerveMap_of_homeomorph : IsIso Φ.singNerveMap := by
  refine ⟨(inverseOf Φ eo em ho hm).singNerveMap, ?_, ?_⟩
  · rw [← ContArrowFunctor.singNerveMap_comp]
    rw [show Φ.comp (inverseOf Φ eo em ho hm) = ContArrowFunctor.id A from
      fext (fun a => by
        change eo.symm (Φ.obMap a) = a
        rw [← ho, eo.symm_apply_apply])
      (fun f => by
        change em.symm (Φ.morMap f) = f
        rw [← hm, em.symm_apply_apply])]
    exact ContArrowFunctor.singNerveMap_id
  · rw [← ContArrowFunctor.singNerveMap_comp]
    rw [show (inverseOf Φ eo em ho hm).comp Φ = ContArrowFunctor.id B from
      fext (fun b => by
        change Φ.obMap (eo.symm b) = b
        rw [← ho, eo.apply_symm_apply])
      (fun g => by
        change Φ.morMap (em.symm g) = g
        rw [← hm, em.apply_symm_apply])]
    exact ContArrowFunctor.singNerveMap_id

/-- The k-ification of a homeomorphism. -/
def kHomeo {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₜ Z) : KSpace Y ≃ₜ KSpace Z where
  toFun y := e (show Y from y)
  invFun z := e.symm (show Z from z)
  left_inv y := e.symm_apply_apply (show Y from y)
  right_inv z := e.apply_symm_apply (show Z from z)
  continuous_toFun := StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous.{0, 0} ⟨e, e.continuous⟩
  continuous_invFun := StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous.{0, 0} ⟨e.symm, e.symm.continuous⟩

end StableAdams.ConnectiveComplexKTheory.Graded
