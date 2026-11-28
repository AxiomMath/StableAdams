module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.StructureMap
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.RealizedFactors
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.RigidSubsetLattice
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration

noncomputable section
universe u

namespace StableAdams.BlockQuotientDescent

abbrev factors (X : SmashPow.PtSSet.{u}) {m : ℕ} (I : Vec m) :=
  realizedFactors X (fun i : Fin m ↦ I.val i.succ)

abbrev sections {G : GradedGamma.{u}} (A : RigS G) (m : ℕ) (I : Vec m) :=
  A.sec m I ⋙ SSet.toTop

def sourceSupport {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (S : RS n) : RS m :=
  RigidSubset.pullback d.toFun 0 S

theorem sourceSupport_mem {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    (S : RS n) (a : Fin (m + 1)) :
    a ∈ (sourceSupport d S).carrier ↔ a = 0 ∨ (d.toFun a ∈ S.carrier ∧ d.toFun a ≠ 0) :=
  mem_pullback

theorem image_sourceSupport_le {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    (I : Vec m) (S : RS n) :
    (imageRS d I (sourceSupport d S)).carrier ⊆ S.carrier := by
  intro b hb
  rcases mem_rigidImage.mp hb with rfl | ⟨hb, ⟨a, ha, rfl⟩, _⟩
  · exact S.base_mem
  · rcases (sourceSupport_mem d S a).mp ha with rfl | ha
    · exact (hb d.map_zero).elim
    · exact ha.1

def eraseInput {m : ℕ} (U : RS m) (j : Fin (m + 1)) (hj : j ≠ 0) : RS m :=
  ⟨U.carrier.erase j, Finset.mem_erase.mpr ⟨Ne.symm hj, U.base_mem⟩⟩

theorem eraseInput_le {m : ℕ} (U : RS m) (j : Fin (m + 1)) (hj : j ≠ 0) :
    (eraseInput U j hj).carrier ⊆ U.carrier :=
  Finset.erase_subset _ _

def eraseBlock {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (s : Fin (n + 1))
    (hs : s ≠ 0) (U : RS m) : RS m :=
  ⟨U.carrier.filter (fun a ↦ d.toFun a ≠ s),
    Finset.mem_filter.mpr ⟨U.base_mem, by simpa only [d.map_zero] using Ne.symm hs⟩⟩

theorem eraseBlock_le {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    (s : Fin (n + 1)) (hs : s ≠ 0) (U : RS m) :
    (eraseBlock d s hs U).carrier ⊆ U.carrier :=
  Finset.filter_subset _ _

def resetTo {m : ℕ} (Y : CWFactors.{u} m) (U V : RS m) (h : V.carrier ⊆ U.carrier) :
    C(Fobj Y U, Fobj Y U) :=
  ⟨Fmap Y (retr h ≫ incl h), continuous_Fmap Y _⟩

def resetBlock (X : SmashPow.PtSSet.{u}) {m n : ℕ}
    (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (s : Fin (n + 1))
    (hs : s ≠ 0) (U : RS m) : C(Fobj (factors X I) U, Fobj (factors X I) U) :=
  resetTo (factors X I) U (eraseBlock d s hs U) (eraseBlock_le d s hs U)

def structural {G : GradedGamma.{u}} (A : RigS G) {m n : ℕ}
    (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m) (V : RS n)
    (h : (imageRS d I U).carrier ⊆ V.carrier) :
    C((sections A m I).obj U, (sections A n (MonoidGamma.push d I)).obj V) :=
  (SSet.toTop.map (SectionMaps.liftTo A d I U V h)).hom

theorem structural_apply {G : GradedGamma.{u}} (A : RigS G) {m n : ℕ}
    (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m) (V : RS n)
    (h : (imageRS d I U).carrier ⊆ V.carrier) (x : (sections A m I).obj U) :
    structural A d I U V h x = SSet.toTop.map (SectionMaps.liftTo A d I U V h) x := rfl

end StableAdams.BlockQuotientDescent
