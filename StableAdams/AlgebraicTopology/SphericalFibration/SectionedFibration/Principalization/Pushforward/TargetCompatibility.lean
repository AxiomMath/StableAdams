module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.DescentNatTrans
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.TargetNaturality
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.FiberwiseEquivalence
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.ArithmeticFractureSquare.CompactTest
noncomputable section
universe u
namespace StableAdams.BlockQuotientDescent

instance sections_generated {G : GradedGamma.{u}} (A : RigS G) (n : ℕ) (I : Vec n) :
    ∀ S, IsGeneratedBy tests.{u} ((sections A n I).obj S) :=
  fun S ↦ by
    change IsGeneratedBy tests.{u} (SSet.toTop.obj ((A.sec n I).obj S))
    exact isGeneratedBy_of_uCompactlyGeneratedSpace.{u} _

def postNE {n : ℕ} {Y : CWFactors.{u} n} {E E' : Rig n ⥤ TopCat.{u}}
    [∀ S, IsGeneratedBy tests.{u} (E.obj S)]
    [∀ S, IsGeneratedBy tests.{u} (E'.obj S)] (φ : E ⟶ E') :
    C(NE Y E, NE Y E') :=
  kifyMap.{u} ⟨postSet (Yf := Y) φ, continuous_postSet φ⟩

theorem postNE_apply {n : ℕ} {Y : CWFactors.{u} n} {E E' : Rig n ⥤ TopCat.{u}}
    [∀ S, IsGeneratedBy tests.{u} (E.obj S)]
    [∀ S, IsGeneratedBy tests.{u} (E'.obj S)] (φ : E ⟶ E') (p : NE Y E)
    (S : Rig n) (x : Fobj Y S) :
    (nat (postNE φ p)).val S x = φ.app S ((nat p).val S x) := rfl

def targetSections {G G' : GradedGamma.{u}} {A : RigS G} {A' : RigS G'}
    (f : RigSHom A A') (n : ℕ) (I : Vec n) :
    sections A n I ⟶ sections A' n I :=
  Fibrewise.realSections (A := ⟨G, A⟩) (B := ⟨G', A'⟩) f n I

theorem structural_target {G G' : GradedGamma.{u}} {A : RigS G} {A' : RigS G'}
    (f : RigSHom A A') {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    (I : Vec m) (U : RS m) (S : RS n) (hS : (imageRS d I U).carrier ⊆ S.carrier)
    (x : (sections A m I).obj U) :
    structural A' d I U S hS ((targetSections f m I).app U x) =
      (targetSections f n (MonoidGamma.push d I)).app S (structural A d I U S hS x) := by
  have h := congrArg (fun g ↦ SSet.toTop.map g)
    (SectionMaps.liftTo_natural A d I U S hS f)
  simpa [Functor.map_comp, structural, targetSections, Fibrewise.realSections,
    Fibrewise.sections] using ConcreteCategory.congr_hom h x

theorem rawComponent_target {G G' : GradedGamma.{u}} {A : RigS G} {A' : RigS G'}
    (f : RigSHom A A') (X : SmashPow.PtSSet.{u}) {m n : ℕ}
    (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (S : RS n)
    (p : NE (factors X I) (sections A m I))
    (y : Fobj (factors X (MonoidGamma.push d I)) S) :
    WithGeneratedByTopology.equiv
        (rawComponent A' X d I S (postNE (targetSections f m I) p)) y =
      (targetSections f n (MonoidGamma.push d I)).app S
        (WithGeneratedByTopology.equiv (rawComponent A X d I S p) y) := by
  obtain ⟨x, rfl⟩ := (isQuotientMap_blockMap X d I S).surjective y
  rw [rawComponent_blockMap, rawComponent_blockMap, postNE_apply]
  exact structural_target f d I (sourceSupport d S) S _ _

theorem structural_base {G : GradedGamma.{u}} (A : RigS G) {m n : ℕ}
    (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m) (S : RS n)
    (hS : (imageRS d I U).carrier ⊆ S.carrier)
    (x : (sections A m I).obj U) :
    pr (sections A n (MonoidGamma.push d I)) S (structural A d I U S hS x) =
      SSet.toTop.map (SectionMaps.baseAct A d I) (pr (sections A m I) U x) := by
  have h := congrArg (fun g ↦ SSet.toTop.map g)
    (SectionMaps.liftTo_base A d I U S hS)
  rw [Functor.map_comp, Functor.map_comp] at h
  change SSet.toTop.map (StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.rretr A (MonoidGamma.push d I) S)
      (SSet.toTop.map (SectionMaps.liftTo A d I U S hS) x) =
    SSet.toTop.map (SectionMaps.baseAct A d I)
      (SSet.toTop.map (StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.rretr A I U) x)
  exact ConcreteCategory.congr_hom h x

theorem rawComponent_base {G : GradedGamma.{u}} (A : RigS G)
    (X : SmashPow.PtSSet.{u}) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    (I : Vec m) (S : RS n) (p : NE (factors X I) (sections A m I))
    (y : Fobj (factors X (MonoidGamma.push d I)) S) :
    pr (sections A n (MonoidGamma.push d I)) S
        (WithGeneratedByTopology.equiv (rawComponent A X d I S p) y) =
      SSet.toTop.map (SectionMaps.baseAct A d I) (bOf (factors X I) (sections A m I) p) := by
  obtain ⟨x, rfl⟩ := (isQuotientMap_blockMap X d I S).surjective y
  rw [rawComponent_blockMap, structural_base, pr_eval]
  rfl

theorem rawNatural_target {G G' : GradedGamma.{u}} {A : RigS G} {A' : RigS G'}
    (f : RigSHom A A') (X : SmashPow.PtSSet.{u}) {m n : ℕ}
    (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
    (p : NE (factors X I) (sections A m I)) :
    rawNatural A' X d I (postNE (targetSections f m I) p) =
      postNE (targetSections f n (MonoidGamma.push d I)) (rawNatural A X d I p) := by
  apply WithGeneratedByTopology.equiv.injective
  apply Subtype.ext
  funext S
  apply DFunLike.ext
  intro y
  change (nat (rawNatural A' X d I (postNE (targetSections f m I) p))).val S y =
    (nat (postNE (targetSections f n (MonoidGamma.push d I)) (rawNatural A X d I p))).val S y
  rw [rawNatural_apply, postNE_apply, rawNatural_apply]
  exact rawComponent_target f X d I S p y

theorem rawNatural_base {G : GradedGamma.{u}} (A : RigS G)
    (X : SmashPow.PtSSet.{u}) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    (I : Vec m) (p : NE (factors X I) (sections A m I)) :
    bOf (factors X (MonoidGamma.push d I)) (sections A n (MonoidGamma.push d I))
        (rawNatural A X d I p) =
      SSet.toTop.map (SectionMaps.baseAct A d I) (bOf (factors X I) (sections A m I) p) := by
  have h := rawComponent_base A X d I (zero n) p
    (ptF (factors X (MonoidGamma.push d I)) (zero n))
  have he : retr0 (zero n) = 𝟙 (zero n) := RigidSubset.hom_ext rfl
  change pr (sections A n (MonoidGamma.push d I)) (zero n)
      ((nat (rawNatural A X d I p)).val (zero n)
        (ptF (factors X (MonoidGamma.push d I)) (zero n))) = _ at h
  simpa [pr, he, bOf] using h

theorem rawFromPE_base {G : GradedGamma.{u}} (A : RigS G)
    (X : SmashPow.PtSSet.{u}) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    (I : Vec m) (p : PE (factors X I) (sections A m I)) :
    bOf (factors X (MonoidGamma.push d I)) (sections A n (MonoidGamma.push d I))
        (rawFromPE A X d I p) =
      SSet.toTop.map (SectionMaps.baseAct A d I) (bP (factors X I) (sections A m I) p) :=
  rawNatural_base A X d I (PtoNE (factors X I) (sections A m I) p)

end StableAdams.BlockQuotientDescent
