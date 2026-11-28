module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.CollapseQuotient.Naturality
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.CollapseIndices
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Basify
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration.SectionMaps

variable {G : GradedGamma.{u}} (X : RigS G) {m n : ℕ}
  (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)

theorem image_zero_le :
    (imageRS d I (zeroRS m)).carrier ⊆ (zeroRS n).carrier := by
  rw [imageRS_zero]

def baseAct : (X.sec m I).obj (zeroRS m) ⟶
    (X.sec n (MonoidGamma.push d I)).obj (zeroRS n) :=
  X.lift d I (zeroRS m) ≫ (X.sec n _).map (incl (image_zero_le d I))

variable (U : RS m) (V : RS n) (h : (imageRS d I U).carrier ⊆ V.carrier)

def liftTo : (X.sec m I).obj U ⟶ (X.sec n (MonoidGamma.push d I)).obj V :=
  X.lift d I U ≫ (X.sec n _).map (incl h)

theorem liftTo_base :
    liftTo X d I U V h ≫ rretr X (MonoidGamma.push d I) V =
      rretr X I U ≫ baseAct X d I := by
  have e : (incl h : imageRS d I U ⟶ V) ≫ retr (zeroRS_le n V) =
      retr (rigidImage_mono (zeroRS_le m U)) ≫ incl (image_zero_le d I) := by
    apply RigidSubset.hom_ext
    simp only [comp_supp, incl, retr]
    rw [Finset.inter_eq_right.2 (zeroRS_le n _),
      imageRS_zero,
      Finset.inter_self]
  dsimp [liftTo, rretr, baseAct]
  rw [Category.assoc, ← Functor.map_comp, e, Functor.map_comp,
    ← Category.assoc, ← X.lift_lower d I (zeroRS_le m U), Category.assoc]

theorem liftTo_section :
    rzsec X I U ≫ liftTo X d I U V h =
      baseAct X d I ≫ rzsec X (MonoidGamma.push d I) V := by
  have e : (incl (rigidImage_mono (zeroRS_le m U)) : imageRS d I (zeroRS m) ⟶ imageRS d I U) ≫ incl h =
      incl (image_zero_le d I) ≫ incl (zeroRS_le n V) := by
    apply RigidSubset.hom_ext
    simp only [comp_supp, incl]
    rw [imageRS_zero, Finset.inter_eq_left.2 (zeroRS_le n _), Finset.inter_self]
  dsimp [liftTo, baseAct, rzsec]
  rw [← Category.assoc, X.lift_raise d I (zeroRS_le m U),
    Category.assoc, ← Functor.map_comp, e, Functor.map_comp, Category.assoc]

def pdTo : rQuot X d I U ⟶ (X.sec n (MonoidGamma.push d I)).obj V :=
  pd X d I U ≫ (X.sec n _).map (incl h)

theorem quotient_pdTo :
    rQuotMap X d I U ≫ pdTo X d I U V h = liftTo X d I U V h := by
  rw [pdTo, ← Category.assoc, quotMap_pd, liftTo]

theorem pdTo_section :
    rQuotSec X d I U ≫ pdTo X d I U V h =
      baseAct X d I ≫ rzsec X (MonoidGamma.push d I) V := by
  rw [← rzsec_quotMap X d I U, Category.assoc, quotient_pdTo, liftTo_section]

theorem pdTo_base :
    pdTo X d I U V h ≫ rretr X (MonoidGamma.push d I) V =
      rQuotProj X d I U ≫ baseAct X d I := by
  apply pushout.hom_ext
  · simp only [← Category.assoc, quotient_pdTo, rQuotMap_proj]
    exact liftTo_base X d I U V h
  · change rQuotSec X d I U ≫ (pdTo X d I U V h ≫ rretr X _ V) =
      rQuotSec X d I U ≫ (rQuotProj X d I U ≫ baseAct X d I)
    rw [← Category.assoc, pdTo_section, Category.assoc, rzsec_rretr,
      Category.comp_id, ← Category.assoc, rQuotSec_proj, Category.id_comp]

theorem block_image_le (s : Fin (n + 1)) :
    (imageRS d I (blockSubset d.toFun s)).carrier ⊆
      (⟨{0, s}, by simp⟩ : RS n).carrier := by
  intro z hz
  rcases mem_rigidImage.1 hz with rfl | ⟨_, ⟨a, ha, rfl⟩, _⟩
  · simp
  · change a ∈ insert 0 (Finset.univ.filter fun a ↦ d.toFun a = s) at ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · simp [d.map_zero]
    · simp [Finset.mem_filter.1 ha |>.2]

variable {G' : GradedGamma.{u}} {Y : RigS G'} (f : RigSHom X Y)

theorem baseAct_natural :
    f.φ m I (zeroRS m) ≫ baseAct Y d I =
      baseAct X d I ≫ f.φ n (MonoidGamma.push d I) (zeroRS n) := by
  rw [baseAct, baseAct, ← Category.assoc, ← f.φ_lift,
    Category.assoc, ← f.φ_natural, Category.assoc]

theorem liftTo_natural :
    f.φ m I U ≫ liftTo Y d I U V h =
      liftTo X d I U V h ≫ f.φ n (MonoidGamma.push d I) V := by
  rw [liftTo, liftTo, ← Category.assoc, ← f.φ_lift,
    Category.assoc, ← f.φ_natural, Category.assoc]

theorem pdTo_natural :
    rQuotMapH f d I U ≫ pdTo Y d I U V h =
      pdTo X d I U V h ≫ f.φ n (MonoidGamma.push d I) V := by
  rw [pdTo, pdTo, ← Category.assoc, rQuotMapH_pd,
    Category.assoc, ← f.φ_natural, Category.assoc]

end StableAdams.SectionedSmashFibration.SectionMaps
