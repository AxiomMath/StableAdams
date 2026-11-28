module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.SignLaw.SuspensionCube
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.SimplicialLoopTowerIso
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.CategoryTheory.Iso
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.LevelKan
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realized loop shifts detect homotopy classes

* `unc g`, **`sLoop_unc`**: the loop shift along an uncurried path-valued map `g : A → Ω B` is the
  one-step cubical loop shift (`PuncturedCellRetraction.LoopSpaceHomotopyGroupShift.loopShiftHomeo`) of `g ∘ p`;
  **`cls_sLoop_inj`**: for a weak homotopy equivalence `g`, the loop shift is injective on classes
  `π_{r+1}(A) → π_{r+2}(B)`;
* **`ev1_theta`**, **`rEv1_eq`**: the realized evaluation `rEv1 Y` of `Map_*(C, Y)` is the
  realized Kan loop evaluation `e_{U Y}` after `|θ_Y|`; **`rEv1P_weak`**: for Kan `Y` it is a
  weak homotopy equivalence `|Map_*(C, Y)| → Ω|Y|`;
* **`rEv2_phi`**, **`cube2L_phi`**: the two-loop cube of `Map_*(C ∧ C, X)` is, through the currying
  isomorphism `IhomComp.phi`, the coordinate swap of the iterated loop shift along `rEv1`;
* **`cls_cube2L_inj`**: for Kan `X`, the two-loop cube detects classes in `π_{r+1} |Map_*(C ∧ C, X)|`;
* `isIso_Ψ`: the twist-coordinate map `TwistBlock.Ψ Z` is an isomorphism.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Simplicial Topology unitInterval

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.RealizedLoopShiftTwist

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.TowerLevel StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ConnectiveComplexKTheory.SymStab.SuspCube StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open scoped Topology.Homotopy

attribute [-instance] CategoryTheory.catToReflQuiver

local notation "C" => PointedSSet.circle

/-! ### Generic: loop shifts along weak equivalences -/

section Gen

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {a₀ : A} {b₀ : B}

/-- The uncurried map `A × I → B` of a path-valued map. -/
def unc (g : ContinuousMap A (Path b₀ b₀)) : ContinuousMap (A × I) B :=
  ⟨fun v => g v.1 v.2, Path.continuous_uncurry_iff.mpr g.continuous⟩

lemma unc_base (g : ContinuousMap A (Path b₀ b₀)) (h0 : g a₀ = Path.refl b₀) (t : I) :
    unc g (a₀, t) = b₀ := by
  change g a₀ t = b₀
  rw [h0]
  rfl

lemma unc_end (g : ContinuousMap A (Path b₀ b₀)) (a : A) (t : I) (ht : t = 0 ∨ t = 1) :
    unc g (a, t) = b₀ := by
  rcases ht with rfl | rfl
  · exact (g a).source
  · exact (g a).target

/-- **The loop shift along `unc g` is the cubical loop shift of `g ∘ p`.** -/
lemma sLoop_unc (g : ContinuousMap A (Path b₀ b₀)) (h0 : g a₀ = Path.refl b₀) {r : ℕ}
    (q : Ω^ (Fin (r + 1)) A a₀) :
    sLoop (unc g) (unc_base g h0) (unc_end g) q = PuncturedCellRetraction.LoopSpaceHomotopyGroupShift.loopShiftHomeo r b₀ (basedLoopMap g h0 q) := by
  apply Subtype.ext
  ext y
  exact (PuncturedCellRetraction.LoopSpaceHomotopyGroupShift.loopShiftHomeo_apply r b₀ (basedLoopMap g h0 q) y).symm

lemma cls_based_inj (g : ContinuousMap A (Path b₀ b₀)) (hg : IsWeakHomotopyEquivalence g) {r : ℕ} :
    ∀ (y : Path b₀ b₀) (hy : g a₀ = y) (p q : Ω^ (Fin (r + 1)) A a₀),
      CubeSwap.cls (basedLoopMap g hy p) = CubeSwap.cls (basedLoopMap g hy q) →
        CubeSwap.cls p = CubeSwap.cls q := by
  intro y hy p q h
  subst hy
  apply (hg.2 r a₀).1
  change homotopyGroupMap _ g a₀ ⟦p⟧ = homotopyGroupMap _ g a₀ ⟦q⟧
  rw [homotopyGroupMap_mk, homotopyGroupMap_mk]
  exact h

/-- **Loop shifts along a weak equivalence are injective on classes.** -/
theorem cls_sLoop_inj (g : ContinuousMap A (Path b₀ b₀)) (hg : IsWeakHomotopyEquivalence g)
    (h0 : g a₀ = Path.refl b₀) {r : ℕ} (p q : Ω^ (Fin (r + 1)) A a₀)
    (h : CubeSwap.cls (sLoop (unc g) (unc_base g h0) (unc_end g) p) =
      CubeSwap.cls (sLoop (unc g) (unc_base g h0) (unc_end g) q)) :
    CubeSwap.cls p = CubeSwap.cls q := by
  rw [sLoop_unc g h0, sLoop_unc g h0] at h
  refine cls_based_inj g hg _ h0 p q ?_
  apply (PuncturedCellRetraction.LoopSpaceHomotopyGroupShift.homotopyGroupEquivOfHomeomorph (PuncturedCellRetraction.LoopSpaceHomotopyGroupShift.loopShiftHomeo r b₀)).injective
  exact h

/-- Transport of weak equivalences of path-valued maps along an equality of base points. -/
lemma weak_transport {b b' : B} (hb : b = b') (g : ContinuousMap A (Path b b))
    (g' : ContinuousMap A (Path b' b')) (hgg : ∀ a t, g a t = g' a t)
    (hg : IsWeakHomotopyEquivalence g) : IsWeakHomotopyEquivalence g' := by
  subst hb
  have : g = g' := by
    ext a t
    exact hgg a t
  rwa [← this]

end Gen

/-! ### The realized evaluation is the Kan loop evaluation -/

/-- **`ev1 Y = (θ ▷ Δ[1]) ≫ evalSimplicial (U Y)`.** -/
lemma ev1_theta (Y : PointedSSet.{0}) :
    ev1 Y = (StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.map (thetaP Y) ▷ (Δ[1] : SSet.{0})) ≫
      StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.evalSimplicial (PointedSSet.toSimplicialPointed.obj Y) := by
  ext d ⟨φ, a⟩
  change ((ihom.ev PointedSSet.circle).app Y).right.app d (PointedSSet.smashMk (SSet.S1.quotient.app d a) φ) =
    (StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.evalSimplicial (PointedSSet.toSimplicialPointed.obj Y)).app d ((theta Y).app d φ, a)
  rw [StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.evalSimplicial_app]
  have hq : circleIsoSSet.inv.app d (CircleQuotient.quot.app d a) = SSet.S1.quotient.app d a :=
    congrArg (fun f => f.app d a) quot_circleIsoSSet_inv
  change _ = (φ.1.app d (𝟙 d)) (circleIsoSSet.inv.app d (CircleQuotient.quot.app d a))
  rw [hq]
  exact rfl

open ProdSimplex in
/-- **`rEv1 Y (w, t) = e_{U Y}(|θ| w)(t)`.** -/
lemma rEv1_eq (Y : PointedSSet.{0}) (w : |((ihom C).obj Y).right|) (t : I) :
    rEv1 Y (w, t) = StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.kanLoopEval (PointedSSet.toSimplicialPointed.obj Y)
      (SSet.toTop.map (StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.map (thetaP Y)) w) t := by
  rw [rEv1_apply, StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.kanLoopEval_apply]
  change SSet.toTop.map (ev1 Y) ((coordEquiv _ (Δ[1] : SSet.{0})).symm (w, TwistCube.ι t)) =
    SSet.toTop.map (StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.evalSimplicial (PointedSSet.toSimplicialPointed.obj Y))
      ((coordEquiv _ (Δ[1] : SSet.{0})).symm
        (SSet.toTop.map (StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.map (thetaP Y)) w, TwistCube.ι t))
  have e : ((SSet.toTop.map (StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.map (thetaP Y)) w, TwistCube.ι t) : _ × _) =
      Prod.map (SSet.toTop.map (StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.map (thetaP Y))) (SSet.toTop.map (𝟙 _))
        (w, TwistCube.ι t) := by
    simp only [CategoryTheory.Functor.map_id]
    rfl
  rw [e, coordEquiv_symm_naturality, ← ConcreteCategory.comp_apply, ← Functor.map_comp, tensorHom_id,
    ← ev1_theta]
  rfl

/-- `rEv1 Y` as a based-loop-valued map. -/
def rEv1P (Y : PointedSSet.{0}) : ContinuousMap (|((ihom C).obj Y).right|) (Path (TwistCube.rbase Y) (TwistCube.rbase Y)) :=
  ⟨fun w => ⟨⟨fun t => rEv1 Y (w, t), (rEv1 Y).continuous.comp (continuous_const.prodMk continuous_id)⟩,
      rEv1_end Y w (Or.inl rfl), rEv1_end Y w (Or.inr rfl)⟩,
    Path.continuous_uncurry_iff.mp (rEv1 Y).continuous⟩

lemma rEv1P_base (Y : PointedSSet.{0}) : rEv1P Y (TwistCube.rbase _) = Path.refl _ := by
  ext t
  exact rEv1_base Y t

/-- The realized base point of `U Y` is that of `Y`. -/
lemma realBase_U (L : PointedSSet.{0}) :
    StableAdams.GammaSpaceHomotopyTheory.PtSSet.realBase (PointedSSet.toSimplicialPointed.obj L) = TwistCube.rbase L := by
  change SSet.toTop.map (StableAdams.GammaSpaceHomotopyTheory.PtSSet.basepoint (PointedSSet.toSimplicialPointed.obj L))
      (stdSimplexHomeo 0 default) = SSet.toTop.map L.hom (stdSimplexHomeo 0 default)
  have e : StableAdams.GammaSpaceHomotopyTheory.PtSSet.basepoint (PointedSSet.toSimplicialPointed.obj L) = L.hom := by
    ext K a
    exact (PointedSSet.hom_app _ K a).symm
  rw [e]
  rfl

/-- **For Kan `Y`, `rEv1 Y : |Map_*(C, Y)| → Ω|Y|` is a weak homotopy equivalence.** -/
theorem rEv1P_weak (Y : PointedSSet.{0}) [SSet.KanComplex Y.right] : IsWeakHomotopyEquivalence (rEv1P Y) := by
  have : SSet.KanComplex (StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.obj (PointedSSet.toSimplicialPointed.obj Y)) :=
    ‹SSet.KanComplex Y.right›
  let e := TopCat.homeoOfIso (asIso (SSet.toTop.map (StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.map (thetaP Y))))
  have h := (StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.isWeakHomotopyEquivalence_kanLoopEval
    (PointedSSet.toSimplicialPointed.obj Y)).comp (IsWeakHomotopyEquivalence.of_homeomorph e)
  exact weak_transport (realBase_U Y) _ _ (fun w t => (rEv1_eq Y w t).symm) h

lemma unc_rEv1P (Y : PointedSSet.{0}) {r : ℕ} (q : Ω^ (Fin r) (|((ihom C).obj Y).right|) (TwistCube.rbase _)) :
    sLoop (rEv1 Y) (rEv1_base Y) (fun w _ ht => rEv1_end Y w ht) q =
      sLoop (unc (rEv1P Y)) (unc_base _ (rEv1P_base Y)) (unc_end _) q := by
  apply Subtype.ext
  ext y
  rfl

/-- **The loop shift along `rEv1` detects classes (Kan `Y`).** -/
theorem cls_sLoop_rEv1_inj (Y : PointedSSet.{0}) [SSet.KanComplex Y.right] {r : ℕ}
    (p q : Ω^ (Fin (r + 1)) (|((ihom C).obj Y).right|) (TwistCube.rbase _))
    (h : CubeSwap.cls (sLoop (rEv1 Y) (rEv1_base Y) (fun w _ ht => rEv1_end Y w ht) p) =
      CubeSwap.cls (sLoop (rEv1 Y) (rEv1_base Y) (fun w _ ht => rEv1_end Y w ht) q)) :
    CubeSwap.cls p = CubeSwap.cls q := by
  rw [unc_rEv1P, unc_rEv1P] at h
  exact cls_sLoop_inj _ (rEv1P_weak Y) (rEv1P_base Y) p q h

/-! ### The two-loop cube through the currying isomorphism -/

/-- The currying isomorphism `Map_*(C, Map_*(C, X)) ⟶ Map_*(C ∧ C, X)`. -/
abbrev phiC (X : PointedSSet.{0}) : (ihom C).obj ((ihom C).obj X) ⟶ (ihom (C ⊗ C)).obj X :=
  IhomComp.phi C C X

lemma phi_ev (X : PointedSSet.{0}) :
    ((C ⊗ C) ◁ phiC X) ≫ (ihom.ev (C ⊗ C)).app X =
      (α_ C C _).hom ≫ (C ◁ (ihom.ev C).app ((ihom C).obj X)) ≫ (ihom.ev C).app X := by
  rw [← uncurry_eq, IhomComp.uncurry_phi]

/-- **The two-loop evaluation of the currying isomorphism.** -/
lemma phi_ev2 (X : PointedSSet.{0}) :
    ((phiC X).right ▷ TwistCube.D2) ≫ TwistCube.ev2 X =
      shuf _ ≫ (ev1 ((ihom C).obj X) ▷ (Δ[1] : SSet.{0})) ≫ ev1 X := by
  ext d ⟨f, a, b⟩
  change ((ihom.ev (C ⊗ C)).app X).right.app d (PointedSSet.smashMk (PointedSSet.smashMk
      (SSet.S1.quotient.app d a) (SSet.S1.quotient.app d b)) ((phiC X).right.app d f)) =
    ((ihom.ev C).app X).right.app d (PointedSSet.smashMk (SSet.S1.quotient.app d a)
      (((ihom.ev C).app ((ihom C).obj X)).right.app d (PointedSSet.smashMk (SSet.S1.quotient.app d b) f)))
  exact congrArg (fun φ => φ.right.app d (PointedSSet.smashMk (PointedSSet.smashMk
    (SSet.S1.quotient.app d a) (SSet.S1.quotient.app d b)) f)) (phi_ev X)

open ProdSimplex in
/-- **`rEv2 X (|φ| u, (a, b)) = rEv1 X (rEv1 (u, b), a)`.** -/
theorem rEv2_phi (X : PointedSSet.{0}) (w : |((ihom C).obj ((ihom C).obj X)).right|) (a b : I) :
    TwistCube.rEv2 X (SSet.toTop.map (phiC X).right w, (a, b)) =
      rEv1 X (rEv1 ((ihom C).obj X) (w, b), a) := by
  rw [TwistCube.rEv2_apply, rEv1_apply X, rEv1_apply]
  have e1 : ((SSet.toTop.map (phiC X).right w,
      (coordEquiv (Δ[1] : SSet.{0}) Δ[1]).symm (TwistCube.ι a, TwistCube.ι b)) : _ × _) =
      Prod.map (SSet.toTop.map (phiC X).right) (SSet.toTop.map (𝟙 _))
        (w, (coordEquiv (Δ[1] : SSet.{0}) Δ[1]).symm (TwistCube.ι a, TwistCube.ι b)) := by simp
  have e2 : (((SSet.toTop.map (ev1 ((ihom C).obj X)) ((coordEquiv _ (Δ[1] : SSet.{0})).symm (w, TwistCube.ι b))),
      TwistCube.ι a) : _ × _) =
      Prod.map (SSet.toTop.map (ev1 ((ihom C).obj X))) (SSet.toTop.map (𝟙 _))
        ((coordEquiv _ (Δ[1] : SSet.{0})).symm (w, TwistCube.ι b), TwistCube.ι a) := by simp
  rw [e1, e2, coordEquiv_symm_naturality, coordEquiv_symm_naturality, ← shuf_coord,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, tensorHom_id, tensorHom_id,
    phi_ev2]

open TwistCube TwistSign in
/-- **The two-loop cube of the currying isomorphism is the swap of the iterated loop shift.** -/
theorem cube2L_phi (X : PointedSSet.{0}) {r : ℕ}
    (p : Ω^ (Fin r) (|((ihom C).obj ((ihom C).obj X)).right|) (rbase _)) :
    cube2L X (basedLoopMap (SSet.toTop.map (phiC X).right).hom (rbase_map _) p) =
      GenLoop.congr _ (swL r) (sLoop (rEv1 X) (rEv1_base X) (fun y _ ht => rEv1_end X y ht)
        (sLoop (rEv1 _) (rEv1_base _) (fun w _ ht => rEv1_end _ w ht) p)) := by
  apply Subtype.ext
  ext y
  change rEv2 X (SSet.toTop.map (phiC X).right (p (fun j => y (Fin.castSucc (Fin.castSucc j)))),
      (y (Fin.castSucc (Fin.last r)), y (Fin.last (r + 1)))) =
    rEv1 X (rEv1 _ (p (Fin.init (Fin.init fun i => y (swL r i))), (Fin.init fun i => y (swL r i)) (Fin.last r)),
      (fun i => y (swL r i)) (Fin.last (r + 1)))
  have hj : (Fin.init (Fin.init fun i => y (swL r i))) = fun j => y (Fin.castSucc (Fin.castSucc j)) :=
    funext fun j => congrArg y (swL_cc j)
  rw [rEv2_phi, hj]
  simp only [Fin.init, swL, Equiv.swap_apply_left, Equiv.swap_apply_right]

open TwistCube in
/-- Classes are preserved and reflected by an isomorphism of pointed simplicial sets. -/
lemma cls_blm_iso_inj {L L' : PointedSSet.{0}} (g : L ⟶ L') [IsIso g] {N : Type} [DecidableEq N]
    (p q : Ω^ N (|L.right|) (rbase L))
    (h : CubeSwap.cls (basedLoopMap (SSet.toTop.map g.right).hom (rbase_map g) p) =
      CubeSwap.cls (basedLoopMap (SSet.toTop.map g.right).hom (rbase_map g) q)) :
    CubeSwap.cls p = CubeSwap.cls q := by
  have k : ∀ x : Ω^ N (|L.right|) (rbase L),
      basedLoopMap (SSet.toTop.map (inv g).right).hom (rbase_map (inv g))
        (basedLoopMap (SSet.toTop.map g.right).hom (rbase_map g) x) = x := fun x => by
    rw [blm_comp, blm_congr (IsIso.hom_inv_id g)]
    apply Subtype.ext
    ext y
    change SSet.toTop.map (Under.Hom.right (𝟙 L)) (x y) = x y
    rw [Under.id_right, CategoryTheory.Functor.map_id]
    rfl
  have h2 := congrArg (basedHomotopyGroupMap (N := N) (SSet.toTop.map (inv g).right).hom (rbase_map (inv g))) h
  rw [CubeSwap.cls, CubeSwap.cls] at h2
  change CubeSwap.cls (basedLoopMap _ _ (basedLoopMap _ _ p)) =
    CubeSwap.cls (basedLoopMap _ _ (basedLoopMap _ _ q)) at h2
  rwa [k, k] at h2

open TwistCube TwistSign in
/-- **The two-loop cube detects classes (Kan `X`).** -/
theorem cls_cube2L_inj (X : PointedSSet.{0}) [SSet.KanComplex X.right] {r : ℕ}
    (P Q : Ω^ (Fin (r + 1)) (|((ihom (C ⊗ C)).obj X).right|) (rbase _))
    (h : CubeSwap.cls (cube2L X P) = CubeSwap.cls (cube2L X Q)) : CubeSwap.cls P = CubeSwap.cls Q := by
  have := ihomC_kan X
  have k : ∀ x : Ω^ (Fin (r + 1)) (|((ihom (C ⊗ C)).obj X).right|) (rbase _),
      basedLoopMap (SSet.toTop.map (phiC X).right).hom (rbase_map _)
        (basedLoopMap (SSet.toTop.map (inv (phiC X)).right).hom (rbase_map _) x) = x := fun x => by
    rw [blm_comp, blm_congr (IsIso.inv_hom_id (phiC X))]
    apply Subtype.ext
    ext y
    change SSet.toTop.map (Under.Hom.right (𝟙 ((ihom (C ⊗ C)).obj X))) (x y) = x y
    rw [Under.id_right, CategoryTheory.Functor.map_id]
    rfl
  rw [← k P, ← k Q, cube2L_phi, cube2L_phi, CubeSwap.congr_swap_eq_inv _ _ (swL_ne (r + 1)),
    CubeSwap.congr_swap_eq_inv _ _ (swL_ne (r + 1)), inv_inj] at h
  have h1 := cls_sLoop_rEv1_inj X _ _ h
  have h2 := cls_sLoop_rEv1_inj _ _ _ h1
  have h3 := congrArg (basedHomotopyGroupMap (N := Fin (r + 1))
    (SSet.toTop.map (phiC X).right).hom (rbase_map _)) h2
  rw [CubeSwap.cls, CubeSwap.cls] at h3
  change CubeSwap.cls (basedLoopMap _ _ _) = CubeSwap.cls (basedLoopMap _ _ _) at h3
  rwa [k, k] at h3

/-! ### `Ψ` is an isomorphism -/

instance isIso_pre_inv_app {A B : SymmetricSpectrum} (e : A ≅ B) (Z : SymmetricSpectrum) :
    IsIso ((pre e.inv).app Z) :=
  ⟨⟨(pre e.hom).app Z, by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.hom_inv_id, MonoidalClosed.pre_id]
      rfl, by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.inv_hom_id, MonoidalClosed.pre_id]
      rfl⟩⟩

instance isIso_Ψ (Z : SymmetricSpectrum) : IsIso (TwistBlock.Ψ Z) := by
  unfold TwistBlock.Ψ
  infer_instance

end StableAdams.ConnectiveComplexKTheory.SymStab.RealizedLoopShiftTwist
