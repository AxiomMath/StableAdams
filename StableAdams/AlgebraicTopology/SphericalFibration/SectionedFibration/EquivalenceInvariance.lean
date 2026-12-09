module

public import StableAdams.AlgebraicTopology.GammaSpace.Special.LevelEquivalenceInvariance
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Category
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Special
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.FiberModelInvariance
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SingletonProductInvariance
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.StructuralSmashInvariance
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.MayGamma
open StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.SectionedFibrationInvariance
attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

theorem rigid_level_weak {A B : RigSObj.{u}} (f : A ⟶ B) (hf : RigSObj.IsEquiv f) :
    GammaSpace.IsLevelWeakEquivalence f.base.f.hom := by
  apply GradedHom.level_weak
  intro n I
  have he := f.φ_emb n I (fullRS n)
  have h := (hf n I (fullRS n)).comp
    (SSetW.isWeakEquivalence_of_isIso (B.X.fullIso n I).hom)
  change SSetW.IsWeakEquivalence (f.φ n I (fullRS n) ≫ B.X.emb n I (fullRS n)) at h
  rw [he] at h
  exact SSetW.IsWeakEquivalence.of_comp_right
    (SSetW.isWeakEquivalence_of_isIso (A.X.fullIso n I).hom) h

theorem special_iff {A B : RigSObj.{u}} (f : A ⟶ B) (hf : RigSObj.IsEquiv f) :
    A.G.E.IsSpecial ↔ B.G.E.IsSpecial :=
  GammaSpace.isSpecial_iff_of_isLevelWeakEquivalence _ (rigid_level_weak f hf)

theorem isSectioned_iff {A B : RigSObj.{u}} (f : A ⟶ B) (hf : RigSObj.IsEquiv f)
    (hA : ∀ (n : ℕ) (I : Vec n) (S : RS n),
      SSet.modelCategoryQuillen.J.rlp (rretr A.X I S))
    (hB : ∀ (n : ℕ) (I : Vec n) (S : RS n),
      SSet.modelCategoryQuillen.J.rlp (rretr B.X I S))
    (X : SmashPow.PtSSet.{u}) :
    IsSectioned X A ↔ IsSectioned X B := by
  have hm := hasFibreModel_iff f hf hA hB X
  have hp := fun n I ↦ clause2_iff n I f hA hB hf
  have hs := fun {m k} (d : FinPt.of m ⟶ FinPt.of k) (I : Vec m) s ↦
    clause3_iff d I s f hA hB hf
  constructor
  · intro h
    exact ⟨(special_iff f hf).1 h.special, hB, fun n I ↦ (hm n I).1 (h.fibreModel n I),
      fun n I ↦ (hp n I).1 (h.singletonProduct n I),
      fun d I s hz ↦ (hs d I s).1 (h.structuralSmash d I s hz)⟩
  · intro h
    exact ⟨(special_iff f hf).2 h.special, hA, fun n I ↦ (hm n I).2 (h.fibreModel n I),
      fun n I ↦ (hp n I).2 (h.singletonProduct n I),
      fun d I s hz ↦ (hs d I s).2 (h.structuralSmash d I s hz)⟩

def sectionedHomOfEquivalence {X : SmashPow.PtSSet.{u}} {A B : Sectioned X}
    (f : A.underlying ⟶ B.underlying) (hf : RigSObj.IsEquiv f) : A ⟶ B :=
  ⟨f, rigid_fibrewise_of_equivalence f hf A.property.fibration B.property.fibration⟩

end StableAdams.SectionedFibrationInvariance
