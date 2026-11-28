module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.SourceSupport
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.NaturalTransformationSpace
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration

noncomputable section
universe u

namespace StableAdams.BlockQuotientDescent

theorem image_eraseInput_le_eraseBlock {m n : ℕ}
    (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)
    (s : Fin (n + 1)) (hs : s ≠ 0) (j : Fin (m + 1)) (hj : j ≠ 0)
    (hdj : d.toFun j = s) (hpos : 0 < I.val j) :
    (imageRS d I (eraseInput U j hj)).carrier ⊆
      (imageRS d I (eraseBlock d s hs U)).carrier := by
  intro b hb
  rcases mem_rigidImage.mp hb with rfl | ⟨hb, ⟨a, ha, hab⟩, hall⟩
  · exact base_mem_rigidImage
  · have hbs : b ≠ s := by
      intro heq
      rcases hall j (hdj.trans heq.symm) with hjV | hjzero
      · exact (Finset.mem_erase.mp hjV).1 rfl
      · omega
    apply mem_rigidImage.mpr
    refine Or.inr ⟨hb, ⟨a, ?_, hab⟩, ?_⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp ha).2, hab ▸ hbs⟩
    · intro a' ha'
      rcases hall a' ha' with haV | haz
      · exact Or.inl (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp haV).2, ha' ▸ hbs⟩)
      · exact Or.inr haz


theorem coord_resetTo {m : ℕ} (Y : CWFactors.{u} m) (U V : RS m)
    (h : V.carrier ⊆ U.carrier) (x : Fobj Y U) (i : Crd U) :
    coord Y (resetTo Y U V h x) i =
      if i.val.succ ∈ V.carrier then coord Y x i else Y.y₀ i.val := by
  change (if h : i.val.succ ∈ V.carrier ∩ V.carrier then coord Y x _ else Y.y₀ i.val) = _
  rw [Finset.inter_self]
  split_ifs <;> rfl

theorem coord_resetBlock (X : SmashPow.PtSSet.{u}) {m n : ℕ}
    (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (s : Fin (n + 1))
    (hs : s ≠ 0) (U : RS m) (x : Fobj (factors X I) U) (i : Crd U) :
    coord (factors X I) (resetBlock X d I s hs U x) i =
      if d.toFun i.val.succ = s then (factors X I).y₀ i.val
      else coord (factors X I) x i := by
  rw [resetBlock, coord_resetTo]
  change (if i.val.succ ∈ U.carrier.filter (fun a ↦ d.toFun a ≠ s) then _ else _) = _
  by_cases hi : d.toFun i.val.succ = s <;> simp only [Finset.mem_filter, i.property,
    true_and, hi, ne_eq, not_true_eq_false, ite_false, ite_true, not_false_eq_true]

theorem resetTo_eraseInput {m : ℕ} (Y : CWFactors.{u} m) (U : RS m)
    (j : Crd U) (x : Fobj Y U) (hx : coord Y x j = Y.y₀ j.val) :
    resetTo Y U (eraseInput U j.val.succ (Fin.succ_ne_zero _))
      (eraseInput_le U j.val.succ (Fin.succ_ne_zero _)) x = x := by
  funext i
  change (if h : i.val.succ ∈
      (eraseInput U j.val.succ (Fin.succ_ne_zero _)).carrier ∩
        (eraseInput U j.val.succ (Fin.succ_ne_zero _)).carrier
    then coord Y x _ else Y.y₀ i.val) = coord Y x i
  by_cases hi : i.val.succ = j.val.succ
  · have hij : i = j := Subtype.ext (Fin.succ_injective _ hi)
    subst i
    have hm : j.val.succ ∉
        (eraseInput U j.val.succ (Fin.succ_ne_zero _)).carrier ∩
          (eraseInput U j.val.succ (Fin.succ_ne_zero _)).carrier := by
      change j.val.succ ∉ U.carrier.erase j.val.succ ∩ U.carrier.erase j.val.succ
      simp only [Finset.mem_inter, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
        and_self, not_false_eq_true]
    rw [dite_eq_right hm]
    exact hx.symm
  · have hm : i.val.succ ∈
        (eraseInput U j.val.succ (Fin.succ_ne_zero _)).carrier ∩
          (eraseInput U j.val.succ (Fin.succ_ne_zero _)).carrier := by
      change i.val.succ ∈ U.carrier.erase j.val.succ ∩ U.carrier.erase j.val.succ
      exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hi, i.property⟩,
        Finset.mem_erase.mpr ⟨hi, i.property⟩⟩
    rw [dite_eq_left hm]

theorem liftTo_reset_on_section {G : GradedGamma.{u}} (A : RigS G) {m n : ℕ}
    (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U V W : RS m)
    (hV : V.carrier ⊆ U.carrier) (hW : W.carrier ⊆ U.carrier)
    (hVW : (imageRS d I V).carrier ⊆ (imageRS d I W).carrier)
    (S : RS n) (hS : (imageRS d I U).carrier ⊆ S.carrier) :
    (A.sec m I).map (incl hV) ≫
        (A.sec m I).map (retr hW ≫ incl hW) ≫
          SectionMaps.liftTo A d I U S hS =
      (A.sec m I).map (incl hV) ≫ SectionMaps.liftTo A d I U S hS := by
  have he : (incl (rigidImage_mono hV) : imageRS d I V ⟶ imageRS d I U) ≫
      (retr (rigidImage_mono hW) : imageRS d I U ⟶ imageRS d I W) ≫
        (incl (rigidImage_mono hW) : imageRS d I W ⟶ imageRS d I U) ≫ incl hS =
      (incl (rigidImage_mono hV) : imageRS d I V ⟶ imageRS d I U) ≫ incl hS := by
    apply RigidSubset.hom_ext
    simp only [comp_supp, incl, retr]
    ext a
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨ha, _, _, haS⟩
      exact ⟨ha, haS⟩
    · rintro ⟨ha, haS⟩
      exact ⟨ha, hVW ha, hVW ha, haS⟩
  simp only [SectionMaps.liftTo, Functor.map_comp, Category.assoc]
  rw [← Category.assoc ((A.sec m I).map (incl hW)), A.lift_raise,
    Category.assoc, ← Category.assoc ((A.sec m I).map (retr hW)), A.lift_lower,
    Category.assoc, ← Category.assoc ((A.sec m I).map (incl hV)), A.lift_raise]
  simp only [Category.assoc]
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, he]
  simp only [Functor.map_comp]
  rw [← Category.assoc ((A.sec m I).map (incl hV)), A.lift_raise, Category.assoc]

theorem structural_reset_of_section {G : GradedGamma.{u}} (A : RigS G) {m n : ℕ}
    (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (Y : CWFactors.{u} m)
    (U V W : RS m) (hV : V.carrier ⊆ U.carrier) (hW : W.carrier ⊆ U.carrier)
    (hVW : (imageRS d I V).carrier ⊆ (imageRS d I W).carrier)
    (S : RS n) (hS : (imageRS d I U).carrier ⊆ S.carrier)
    (p : NE Y (sections A m I)) (z : Fobj Y V) :
    structural A d I U S hS
        ((nat p).val U (resetTo Y U W hW (Fmap Y (incl hV) z))) =
      structural A d I U S hS ((nat p).val U (Fmap Y (incl hV) z)) := by
  rw [show resetTo Y U W hW (Fmap Y (incl hV) z) =
    Fmap Y (retr hW ≫ incl hW) (Fmap Y (incl hV) z) from rfl]
  rw [← nat_natural p (retr hW ≫ incl hW), ← nat_natural p (incl hV)]
  have he := congrArg (fun f ↦ SSet.toTop.map f)
    (liftTo_reset_on_section A d I U V W hV hW hVW S hS)
  simpa [structural, sections, Functor.map_comp] using
    ConcreteCategory.congr_hom he ((nat p).val V z)

theorem positive_block_reset {G : GradedGamma.{u}} (A : RigS G)
    (X : SmashPow.PtSSet.{u}) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    (I : Vec m) (U : RS m) (S : RS n)
    (hS : (imageRS d I U).carrier ⊆ S.carrier)
    (s : Fin (n + 1)) (hs : s ≠ 0) (j : Crd U)
    (hdj : d.toFun j.val.succ = s) (hpos : 0 < I.val j.val.succ)
    (p : NE (factors X I) (sections A m I)) (x : Fobj (factors X I) U)
    (hx : coord (factors X I) x j = (factors X I).y₀ j.val) :
    structural A d I U S hS ((nat p).val U (resetBlock X d I s hs U x)) =
      structural A d I U S hS ((nat p).val U x) := by
  let V := eraseInput U j.val.succ (Fin.succ_ne_zero _)
  let hV := eraseInput_le U j.val.succ (Fin.succ_ne_zero _)
  have hx' : Fmap (factors X I) (incl hV) (Fmap (factors X I) (retr hV) x) = x := by
    rw [← Fmap_comp]
    exact resetTo_eraseInput (factors X I) U j x hx
  have h := structural_reset_of_section A d I (factors X I) U V
    (eraseBlock d s hs U) hV (eraseBlock_le d s hs U)
    (image_eraseInput_le_eraseBlock d I U s hs j.val.succ (Fin.succ_ne_zero _) hdj hpos)
    S hS p (Fmap (factors X I) (retr hV) x)
  rw [hx'] at h
  exact h

end StableAdams.BlockQuotientDescent
