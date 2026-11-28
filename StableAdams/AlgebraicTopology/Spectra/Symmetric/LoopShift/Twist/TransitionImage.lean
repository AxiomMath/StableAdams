module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Twist.Iterate
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.SignLaw.SuspensionCube
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Twist.RealizedLoopShift
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.LevelKan
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The iterated twist on transition images: reduction to the single twist of each iterate

* `PiAgree g h`: two maps of symmetric spectra induce the same map on every positive homotopy group of
  every realized level (at the realized base point); `PiAgree.trans`;
* `ev1_post`, `rEv1_post`, `sLoop_post`: naturality of the realized loop evaluation;
* **`R_piAgree`**, **`Rpow_piAgree`**: `R = [F_1C, -]` and its iterates preserve `PiAgree` between maps
  into level-Kan spectra (`cotLevelIso 1 C n`, `RealizedLoopShiftTwist.cls_sLoop_rEv1_inj`);
* `TwQ Z`: the twist of `R (R Z)` fixes the transition image (`PiAgree (R r_Z ≫ τ) (R r_Z)`);
* **`twistPow_agree`**: if `Z` is level Kan and every iterate `R^j Z` satisfies `TwQ`, then for every `i`,
  `R^{i+1}(r_Z) ≫ twistPow (i+1) Z` and `R^{i+1}(r_Z)` agree on all positive homotopy groups of all
  levels (`twistPow_succ`, `rMap_R_eq`);
* `surj_of_levelW`: a level weak map induces surjections on the realized homotopy groups of every
  level.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Simplicial Topology unitInterval

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.TwistIter

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.TowerLevel StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ConnectiveComplexKTheory.SymStab.SuspCube StableAdams.ConnectiveComplexKTheory.SymStab.TwistCube StableAdams.ConnectiveComplexKTheory.SymStab.RealizedLoopShiftTwist
open StableAdams.ConnectiveComplexKTheory.SymStab.RTwistIter
open StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open scoped Topology.Homotopy

attribute [-instance] CategoryTheory.catToReflQuiver

local notation "C" => PointedSSet.circle

/-- Agreement on all positive homotopy groups of all realized levels. -/
def PiAgree {A B : SymmetricSpectrum} (g h : A ⟶ B) : Prop :=
  ∀ (n r : ℕ) (p : Ω^ (Fin (r + 1)) (|((evSpectrum n).obj A).right|) (rbase _)),
    CubeSwap.cls (basedLoopMap (SSet.toTop.map ((evSpectrum n).map g).right).hom (rbase_map _) p) =
      CubeSwap.cls (basedLoopMap (SSet.toTop.map ((evSpectrum n).map h).right).hom (rbase_map _) p)

lemma PiAgree.trans {A B : SymmetricSpectrum} {g h k : A ⟶ B} (H1 : PiAgree g h) (H2 : PiAgree h k) :
    PiAgree g k := fun n r p => (H1 n r p).trans (H2 n r p)

lemma blm_ev_comp {A B D : SymmetricSpectrum} (g : A ⟶ B) (k : B ⟶ D) (n : ℕ) {N : Type}
    (p : Ω^ N (|((evSpectrum n).obj A).right|) (rbase _)) :
    basedLoopMap (SSet.toTop.map ((evSpectrum n).map (g ≫ k)).right).hom (rbase_map _) p =
      basedLoopMap (SSet.toTop.map ((evSpectrum n).map k).right).hom (rbase_map _)
        (basedLoopMap (SSet.toTop.map ((evSpectrum n).map g).right).hom (rbase_map _) p) :=
  (blm_congr ((evSpectrum n).map_comp g k) p).trans (blm_comp _ _ p).symm

/-! ### Naturality of the realized evaluation -/

lemma ev1_post {Y Y' : PointedSSet.{0}} (g : Y ⟶ Y') :
    (((ihom C).map g).right ▷ (Δ[1] : SSet.{0})) ≫ ev1 Y' = ev1 Y ≫ g.right := by
  unfold ev1
  rw [← whisker_exchange_assoc, Category.assoc]
  exact congrArg (fun x => _ ◁ SSet.S1.quotient ≫ x) (evS_post C g)

lemma rEv1_post {Y Y' : PointedSSet.{0}} (g : Y ⟶ Y') (w : |((ihom C).obj Y).right|) (t : I) :
    rEv1 Y' (SSet.toTop.map ((ihom C).map g).right w, t) = SSet.toTop.map g.right (rEv1 Y (w, t)) := by
  rw [rEv1_apply, rEv1_apply]
  have e1 : ((SSet.toTop.map ((ihom C).map g).right w, ι t) : _ × _) =
      Prod.map (SSet.toTop.map ((ihom C).map g).right) (SSet.toTop.map (𝟙 _)) (w, ι t) := by simp
  rw [e1, coordEquiv_symm_naturality, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp, tensorHom_id, ev1_post]

lemma sLoop_post {Y Y' : PointedSSet.{0}} (g : Y ⟶ Y') {r : ℕ}
    (w : Ω^ (Fin r) (|((ihom C).obj Y).right|) (rbase _)) :
    sLoop (rEv1 Y') (rEv1_base Y') (fun w _ ht => rEv1_end Y' w ht)
        (basedLoopMap (SSet.toTop.map ((ihom C).map g).right).hom (rbase_map _) w) =
      basedLoopMap (SSet.toTop.map g.right).hom (rbase_map _)
        (sLoop (rEv1 Y) (rEv1_base Y) (fun w _ ht => rEv1_end Y w ht) w) := by
  apply Subtype.ext
  ext y
  exact rEv1_post g _ _

/-! ### `R` preserves agreement -/

lemma kan_lev {B : SymmetricSpectrum} (hB : IsLevelKan B) (m : ℕ) :
    SSet.KanComplex ((evSpectrum m).obj B).right :=
  kanComplex_of_isLevelKan hB m

/-- **`R` preserves agreement on homotopy groups** (level-Kan target). -/
theorem R_piAgree {A B : SymmetricSpectrum} {g h : A ⟶ B} (hB : IsLevelKan B) (H : PiAgree g h) :
    PiAgree ((ihom F1C).map g) ((ihom F1C).map h) := by
  intro n r p
  have := kan_lev hB (1 + n)
  have nat : ∀ k : A ⟶ B, (evSpectrum n).map ((ihom F1C).map k) ≫ (cotLevelIso 1 C n).hom.app B =
      (cotLevelIso 1 C n).hom.app A ≫ (ihom C).map ((evSpectrum (1 + n)).map k) :=
    fun k => (cotLevelIso 1 C n).hom.naturality k
  apply cls_blm_iso_inj ((cotLevelIso 1 C n).hom.app B)
  rw [blm_comp, blm_comp, blm_congr (nat g), blm_congr (nat h), ← blm_comp, ← blm_comp]
  apply cls_sLoop_rEv1_inj
  rw [sLoop_post, sLoop_post]
  exact H (1 + n) (r + 1) _

/-- **`R^i` preserves agreement on homotopy groups** (level-Kan target). -/
theorem Rpow_piAgree (i : ℕ) : ∀ {A B : SymmetricSpectrum} {g h : A ⟶ B}, IsLevelKan B → PiAgree g h →
    PiAgree ((Rpow i).map g) ((Rpow i).map h) := by
  induction i with
  | zero => intro A B g h _ H; exact H
  | succ i ih =>
    intro A B g h hB H
    exact ih (R_isLevelKan hB) (R_piAgree hB H)

/-! ### The iterated twist -/

/-- The twist of `R (R Z)` fixes the transition image on all positive homotopy groups. -/
def TwQ (Z : SymmetricSpectrum) : Prop :=
  PiAgree ((ihom F1C).map (rMap Z) ≫ (RTwist.twist Z).hom) ((ihom F1C).map (rMap Z))

/-- **The iterated twist fixes the transition images**, given the single twist on every iterate. -/
theorem twistPow_agree : ∀ (i : ℕ) (Z : SymmetricSpectrum), IsLevelKan Z →
    (∀ j, TwQ ((Rpow j).obj Z)) →
    PiAgree ((Rpow (i + 1)).map (rMap Z) ≫ (twistPow (i + 1) Z).hom) ((Rpow (i + 1)).map (rMap Z)) := by
  intro i
  induction i with
  | zero =>
    intro Z _ hQ
    change PiAgree ((ihom F1C).map (rMap Z) ≫ ((RTwist.twist Z).hom ≫ 𝟙 _)) ((ihom F1C).map (rMap Z))
    rw [Category.comp_id]
    exact hQ 0
  | succ i ih =>
    intro Z hZ hQ
    have hRZ := R_isLevelKan hZ
    have IH := ih ((ihom F1C).obj Z) hRZ (fun j => hQ (j + 1))
    have hA : PiAgree ((Rpow (i + 1)).map ((ihom F1C).map (rMap Z) ≫ (RTwist.twist Z).hom))
        ((Rpow (i + 1)).map ((ihom F1C).map (rMap Z))) :=
      Rpow_piAgree (i + 1) (R_isLevelKan hRZ) (hQ 0)
    have e1 : (Rpow (i + 1)).map (rMap ((ihom F1C).obj Z)) =
        (Rpow (i + 1)).map ((ihom F1C).map (rMap Z) ≫ (RTwist.twist Z).hom) := by
      rw [RTwist.rMap_R_eq]
    have e2 : (Rpow (i + 1 + 1)).map (rMap Z) ≫ (twistPow (i + 1 + 1) Z).hom =
        (Rpow (i + 1)).map (rMap ((ihom F1C).obj Z)) ≫ (twistPow (i + 1) ((ihom F1C).obj Z)).hom := by
      rw [twistPow_succ, e1, Functor.map_comp]
      exact (Category.assoc _ _ _).symm
    rw [e2]
    refine IH.trans ?_
    rw [e1]
    exact hA

/-- A level weak map induces surjections on the realized homotopy groups of every level. -/
lemma surj_of_levelW {X Z : SymmetricSpectrum} {f : X ⟶ Z} (hf : levelW f) (m q : ℕ) :
    Function.Surjective (basedHomotopyGroupMap (N := Fin (q + 1))
      (Spectrum.realMap (forgetSeq.map f) m).f (Spectrum.realMap (forgetSeq.map f) m).map_pt) :=
  (StableAdams.GammaSpaceHomotopyTheory.bijective_basedHomotopyGroupMap _ _ ((hf m).2 _ _)).2

end StableAdams.ConnectiveComplexKTheory.SymStab.TwistIter
