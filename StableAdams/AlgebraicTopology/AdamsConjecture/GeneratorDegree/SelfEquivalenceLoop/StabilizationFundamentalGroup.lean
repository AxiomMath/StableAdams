module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.ColimitBasepoint
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.SequentialUnion
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.FilteredColimit
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.StabilizationMono
import StableAdams.Tactic.Extensions

@[expose] public section

/-! The actual positive-grade inclusions induce isomorphisms on the marked fundamental group. -/

open CategoryTheory Limits Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open StableAdams.SectionedFibrationClassification.CBar StableAdams.EvenPicardSpectrum StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison

universe u v

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.MonoidalStableHomotopyCategory

/-- A stage in a filtered diagram of monomorphisms retains its realized based
homotopy group if every transition from it induces a bijection. -/
theorem homotopyGroup_colimit_ι_bijective {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ SSet.{u}) (hF : ∀ ⦃i j : J⦄ (a : i ⟶ j), Mono (F.map a))
    (i : J) (x : |F.obj i|) {N : Type v}
    (hPi : ∀ ⦃j : J⦄ (a : i ⟶ j),
      Function.Bijective (basedHomotopyGroupMap (N := N) (SSet.toTop.map (F.map a)).hom
        (x := x) rfl)) :
    Function.Bijective
      (basedHomotopyGroupMap (N := N) (SSet.toTop.map (colimit.ι F i)).hom (x := x) rfl) := by
  constructor
  · intro b c h
    obtain ⟨j, a, ha⟩ := homotopyGroup_eq_eventually F hF i x h
    exact (hPi a).injective ha
  · intro b
    obtain ⟨j, a, c, h⟩ := homotopyGroup_factor_stage F hF i x b
    obtain ⟨d, rfl⟩ := (hPi a).surjective c
    refine ⟨d, ?_⟩
    exact (basedHomotopyGroupMap_eq_comp _ _ _ (fun z => (realized_colimit_w F a z).symm)
      rfl rfl (realized_colimit_w F a x) d).trans h

end StableAdams.MonoidalStableHomotopyCategory

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]

local notation "X" => singularLocalTwoSphere p
local notation "D" => mayZeroSectionGammaGradeSeq X
local notation "D↑" => OmegaSpectrumReplacement.downF.{1} ⋙ D
local notation "mark(" m ")" => originalMayLiteralPositiveGradeMark p m

private theorem transitions_mono {i j : ℕ} (a : i ⟶ j) : Mono ((D).map a) := by
  apply StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.Seq.mono_map_of_succ D _ a
  intro n
  simpa only [mayZeroSectionGammaGradeSeq, Functor.ofSequence_map_homOfLE_succ] using
    originalMayLiteralGradeTensorMap_mono p n

private theorem markedBijective_congr {A B : SSet.{1}} {f g : A ⟶ B} (e : f = g)
    (x : |A|) (y : |B|) :
    (∃ h : rz f x = y, Function.Bijective (basedHomotopyGroupMap (N := Fin 1) (rz f) h)) ↔
    (∃ h : rz g x = y, Function.Bijective (basedHomotopyGroupMap (N := Fin 1) (rz g) h)) := by
  subst g
  rfl

private theorem positive_transition_bijective (m n : ℕ) (hmn : m ≤ n) :
    ∃ h : rz ((D).map (homOfLE (Nat.succ_le_succ hmn))) (mark(m)) = mark(n),
      Function.Bijective (basedHomotopyGroupMap (N := Fin 1) _ h) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    apply (markedBijective_congr ((D).map_id (m+1)) (mark(m)) (mark(m))).2
    have hi : ∀ z : |(D).obj (m+1)|, rz (𝟙 ((D).obj (m+1))) z = z := fun z => by
      change SSet.toTop.map (𝟙 ((D).obj (m+1))) z = z
      exact congrArg (fun f : SSet.toTop.obj ((D).obj (m+1)) ⟶ _ => f z)
        (SSet.toTop.map_id ((D).obj (m+1)))
    let h := hi (mark(m))
    have heq : basedHomotopyGroupMap (N := Fin 1) _ h = id :=
      funext (basedHomotopyGroupMap_eq_self _ hi h)
    exact ⟨h, heq.symm ▸ Function.bijective_id⟩
  | succ n hmn ih =>
    let f := (D).map (homOfLE (Nat.succ_le_succ hmn))
    let g := mayZeroSectionGammaGradeTensorMap X (n+1)
    have hcomp : (D).map (homOfLE (Nat.succ_le_succ (hmn.trans (Nat.le_succ n)))) = f ≫ g := by
      rw [show homOfLE (Nat.succ_le_succ (hmn.trans (Nat.le_succ n))) =
        homOfLE (Nat.succ_le_succ hmn) ≫ homOfLE (Nat.le_succ (n+1)) from Subsingleton.elim _ _,
        Functor.map_comp]
      exact congrArg (f ≫ ·) (Functor.ofSequence_map_homOfLE_succ (mayZeroSectionGammaGradeTensorMap X) (n+1))
    apply (markedBijective_congr hcomp (mark(m)) (mark(n+1))).2
    obtain ⟨hf, hbij⟩ := ih
    let hg := originalMayLiteralPositiveGradeMark_stabilize p n
    let h := (rz_comp_apply f g (mark(m))).symm.trans ((congrArg (rz g) hf).trans hg)
    refine ⟨h, ?_⟩
    have heq := funext (basedHomotopyGroupMap_eq_comp (N := Fin 1)
      _ _ _ (fun z => (rz_comp_apply f g z).symm) h hf hg)
    rw [heq]
    exact (originalMayLiteralPositiveGradePiOne_stabilize_bijective p n).comp hbij

private theorem positive_transition_derived_bijective (m n : ℕ) (a : m+1 ⟶ n) :
    Function.Bijective (basedHomotopyGroupMap (N := Fin 1) (rz ((D).map a))
      (x := mark(m)) rfl) := by
  have hn : m+1 ≤ n := leOfHom a
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hmj : m ≤ j := Nat.le_of_succ_le_succ hn
  have ha : a = homOfLE (Nat.succ_le_succ hmj) := Subsingleton.elim _ _
  subst a
  obtain ⟨h, hb⟩ := positive_transition_bijective p m j hmj
  exact (show ∀ {y : |(D).obj (j+1)|} (e : _ = y),
      Function.Bijective (basedHomotopyGroupMap (N := Fin 1) _ e) →
        Function.Bijective (basedHomotopyGroupMap (N := Fin 1)
          (rz ((D).map (homOfLE (Nat.succ_le_succ hmj)))) (x := mark(m)) rfl) from
    fun e => by cases e; exact id) h hb

/-- Each actual positive-grade inclusion into the stabilized May space
is bijective on the based fundamental group at its prescribed mark. -/
theorem originalMayLiteralGradeColimitPiOneInclusion_bijective (m : ℕ) :
    Function.Bijective (basedHomotopyGroupMap (N := Fin 1)
      (rz (colimit.ι D (m+1))) (StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree.psiFrameLabel_literalGradeColimit_mark p m)) := by
  let i : ULift.{1} ℕ := ⟨m+1⟩
  let c : colimit D↑ ⟶ colimit D := colimit.pre D OmegaSpectrumReplacement.downF.{1}
  let : IsIso c := Functor.Final.colimit_pre_isIso _
  have hcomp : colimit.ι D↑ i ≫ c = colimit.ι D (m+1) := colimit.ι_pre D OmegaSpectrumReplacement.downF.{1} i
  have hi := StableAdams.MonoidalStableHomotopyCategory.homotopyGroup_colimit_ι_bijective D↑
    (fun _ _ a => transitions_mono p (OmegaSpectrumReplacement.downF.map a)) i (mark(m)) (N := Fin 1)
    (fun _ a => positive_transition_derived_bijective p m _ (OmegaSpectrumReplacement.downF.map a))
  let y := rz (colimit.ι D↑ i) (mark(m))
  let h := StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree.psiFrameLabel_literalGradeColimit_mark p m
  have hpre (z : |(D).obj (m+1)|) : rz (colimit.ι D (m+1)) z = rz c (rz (colimit.ι D↑ i) z) :=
    (congrArg (fun f => rz f z) hcomp).symm.trans (rz_comp_apply _ _ z).symm
  let hc := (hpre (mark(m))).symm.trans h
  have hj : Function.Bijective (basedHomotopyGroupMap (N := Fin 1) (rz c) (x := y) hc) :=
    bijective_basedHomotopyGroupMap _ _ ((IsWeakHomotopyEquivalence.of_homeomorph
      (TopCat.homeoOfIso (SSet.toTop.mapIso (asIso c)))).2 0 y)
  have heq := funext (basedHomotopyGroupMap_eq_comp (N := Fin 1) _ _ _ hpre h rfl hc)
  rw [heq]
  exact hj.comp hi

end StableAdams.EvenPicardSpectrum.MayRectification
