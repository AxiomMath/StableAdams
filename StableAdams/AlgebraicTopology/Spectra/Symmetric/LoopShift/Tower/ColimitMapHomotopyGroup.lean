module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.KanHomotopyGroup
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Twist.TransitionImage
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Twist.RealizedLoopShift
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.SignLaw.Iterate
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy groups of colimit maps of towers that agree from the first stage on

* **`colim_hπ_agree`** (generic, pointed simplicial sets with Kan values): if `α β : D ⟶ D'` induce the
  same map on `π_r` (realized, at the base point) at every stage `i + 1`, then `colimMap α` and
  `colimMap β` induce the same map on `π_r |colim D|` (`exists_stage_rep`, pushed one stage);
* `bijective_of_agree`: hence `colimMap α` is bijective on `π_r` as soon as `colimMap β` is;
* **`hπ_of_piAgree`**: `PiAgree g h` (classes at `rbase`, cube form) gives equality of the induced
  maps `hπMap` on `π_{r+1}` of the pointed levels `U(ev_n -)` (basepoint transport `realBase_U`).
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Simplicial Topology unitInterval

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.TowerPi

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.ConnectiveComplexKTheory.SymStab.TwistCube StableAdams.ConnectiveComplexKTheory.SymStab.TwistIter StableAdams.ConnectiveComplexKTheory.SymStab.RealizedLoopShiftTwist
open scoped Topology.Homotopy

attribute [-instance] CategoryTheory.catToReflQuiver

section Gen

variable (r : ℕ) {D D' : ℕ ⥤ PtSSet.{0}} [∀ j, SSet.KanComplex (toSSet.obj (D.obj j))]

/-- **Agreement from the first stage gives agreement on the colimit.** -/
theorem colim_hπ_agree (α β : D ⟶ D')
    (h : ∀ (i : ℕ) (z : hπ r (rp (D.obj (i + 1)))),
      hπMap r (rmap (α.app (i + 1))) z = hπMap r (rmap (β.app (i + 1))) z)
    (y : hπ r (rp (colimit D))) :
    hπMap r (rmap (colimMap α)) y = hπMap r (rmap (colimMap β)) y := by
  obtain ⟨j, z, rfl⟩ := exists_stage_rep r D y
  have hι : colimit.ι D j = D.map (homOfLE (Nat.le_succ j)) ≫ colimit.ι D (j + 1) :=
    (colimit.w D (homOfLE (Nat.le_succ j))).symm
  have e : ∀ γ : D ⟶ D', hπMap r (rmap (colimMap γ)) (hπMap r (rmap (colimit.ι D j)) z) =
      hπMap r (rmap (colimit.ι D' (j + 1)))
        (hπMap r (rmap (γ.app (j + 1))) (hπMap r (rmap (D.map (homOfLE (Nat.le_succ j)))) z)) := by
    intro γ
    rw [← hπMap_comp, ← hπMap_comp, ← hπMap_comp, ← rmap_comp, ← rmap_comp, ← rmap_comp, hι,
      Category.assoc, ι_colimMap]
  rw [e α, e β, h j]

theorem bijective_of_agree (α β : D ⟶ D')
    (h : ∀ (i : ℕ) (z : hπ r (rp (D.obj (i + 1)))),
      hπMap r (rmap (α.app (i + 1))) z = hπMap r (rmap (β.app (i + 1))) z)
    (hb : Function.Bijective (hπMap r (rmap (colimMap β)))) :
    Function.Bijective (hπMap r (rmap (colimMap α))) := by
  have : hπMap r (rmap (colimMap α)) = hπMap r (rmap (colimMap β)) := funext (colim_hπ_agree r α β h)
  rw [this]
  exact hb

end Gen

/-! ### From `PiAgree` to `hπMap` -/

/-- The pointed level functor `U ∘ ev_n`. -/
abbrev Lv (n : ℕ) : SymmetricSpectrum ⥤ PtSSet.{0} := evSpectrum n ⋙ PointedSSet.toSimplicialPointed

lemma rmap_f {L L' : PointedSSet.{0}} (g : L ⟶ L') :
    (rmap (PointedSSet.toSimplicialPointed.map g)).f = (SSet.toTop.map g.right).hom := rfl

/-- Basepoint transport of class equalities. -/
lemma agree_transport {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {N : Type} (g h : C(X, Y))
    {x x' : X} (e : x' = x) {y y' : Y} (hg : g x = y) (hh : h x = y) (hg' : g x' = y') (hh' : h x' = y')
    (H : ∀ p : Ω^ N X x', CubeSwap.cls (basedLoopMap g hg' p) = CubeSwap.cls (basedLoopMap h hh' p))
    (p : Ω^ N X x) : CubeSwap.cls (basedLoopMap g hg p) = CubeSwap.cls (basedLoopMap h hh p) := by
  subst e
  subst hg
  have : g x' = y' := hg'
  subst this
  exact H p

/-- **`PiAgree` gives equal maps on realized homotopy groups of the pointed levels.** -/
theorem hπ_of_piAgree {A B : SymmetricSpectrum} {g h : A ⟶ B} (H : PiAgree g h) (n r : ℕ)
    (z : hπ (r + 1) (rp ((Lv n).obj A))) :
    hπMap (r + 1) (rmap ((Lv n).map g)) z = hπMap (r + 1) (rmap ((Lv n).map h)) z := by
  induction z using Quotient.inductionOn with
  | h p =>
    change CubeSwap.cls (basedLoopMap (rmap ((Lv n).map g)).f (rmap ((Lv n).map g)).map_pt p) =
      CubeSwap.cls (basedLoopMap (rmap ((Lv n).map h)).f (rmap ((Lv n).map h)).map_pt p)
    have hb : rbase ((evSpectrum n).obj A) = realBase ((Lv n).obj A) := (realBase_U _).symm
    exact agree_transport (rmap ((Lv n).map g)).f (rmap ((Lv n).map h)).f hb _ _
      (rbase_map ((evSpectrum n).map g)) (rbase_map ((evSpectrum n).map h)) (fun q => H n r q) p

/-! ### The two tower maps of the `R^∞` tower -/

section Tower

open StableAdams.ConnectiveComplexKTheory.SymStab.RTwistIter StableAdams.ConnectiveComplexKTheory.SymStab.SignAll

variable (E : SymmetricSpectrum)

/-- The shifted tower `i ↦ R^{i+1} E`. -/
abbrev sh : ℕ ⥤ SymmetricSpectrum :=
  (show Monotone (fun i : ℕ => i + 1) from fun _ _ h => Nat.add_le_add_right h 1).functor ⋙ rTower E

lemma rTower_map_succ (i : ℕ) : (rTower E).map (homOfLE (Nat.le_succ i)) = rTrans E i :=
  Functor.ofSequence_map_homOfLE_succ _ i

lemma sh_map_succ (i : ℕ) : (sh E).map (homOfLE (Nat.le_succ i)) = rTrans E (i + 1) :=
  Functor.ofSequence_map_homOfLE_succ _ (i + 1)

/-- The tower transitions as a map of towers `R^• E ⟶ R^{•+1} E`. -/
def betaT : rTower E ⟶ sh E :=
  NatTrans.ofSequence (fun i => rTrans E i) (fun i => by
    rw [rTower_map_succ, sh_map_succ])

/-- The maps `r_{R^i E} ≫ cmpR i E` as a map of towers. -/
def alphaT : rTower E ⟶ sh E :=
  NatTrans.ofSequence (fun i => rMap ((Rpow i).obj E) ≫ (cmpR i E).hom) (fun i => by
    rw [rTower_map_succ, sh_map_succ]
    change rTrans E i ≫ rMap ((Rpow (i + 1)).obj E) ≫ (cmpR (i + 1) E).hom =
      (rMap ((Rpow i).obj E) ≫ (cmpR i E).hom) ≫ rTrans E (i + 1)
    rw [← Category.assoc, rMap_nat (rTrans E i), Category.assoc, Category.assoc]
    exact congrArg (rMap ((Rpow i).obj E) ≫ ·) (cmpR_natural i (rMap E)))

lemma alphaT_app (i : ℕ) : (alphaT E).app i = rMap ((Rpow i).obj E) ≫ (cmpR i E).hom :=
  NatTrans.ofSequence_app _ _ i

lemma betaT_app (i : ℕ) : (betaT E).app i = rTrans E i := NatTrans.ofSequence_app _ _ i

/-- **The two tower maps agree on positive homotopy groups from the first stage on.** -/
theorem alpha_beta_piAgree (K : PointedSSet.{0}) (f : (StableAdams.SectionedFibrationClassification.SymSp.freeSpectrum 0).obj K ⟶ E)
    (hf : levelW f) (hE : IsLevelKan E) (i : ℕ) :
    PiAgree ((alphaT E).app (i + 1)) ((betaT E).app (i + 1)) := by
  rw [alphaT_app, betaT_app, rMap_Rpow_eq]
  exact twistPow_agree_E K f hf hE i

end Tower

/-! ### The shift is an isomorphism on colimits -/

section Shift

variable {Cc : Type*} [Category Cc] [HasColimitsOfShape ℕ Cc]

/-- The successor functor `ℕ ⥤ ℕ`. -/
abbrev succF : ℕ ⥤ ℕ := (show Monotone (fun i : ℕ => i + 1) from fun _ _ h => Nat.add_le_add_right h 1).functor

instance : succF.Final := by
  rw [Monotone.final_functor_iff]
  exact fun j => ⟨j, Nat.le_succ j⟩

/-- **The colimit of the transition map of towers is an isomorphism.** -/
theorem isIso_colimMap_shift (D : ℕ ⥤ Cc) (β : D ⟶ succF ⋙ D)
    (hβ : ∀ i, β.app i = D.map (homOfLE (Nat.le_succ i))) : IsIso (colimMap β) := by
  have hpre : colimMap β ≫ colimit.pre D succF = 𝟙 _ := by
    apply colimit.hom_ext
    intro i
    rw [ι_colimMap_assoc, colimit.ι_pre, hβ, Category.comp_id]
    exact colimit.w D (homOfLE (Nat.le_succ i))
  have : IsIso (colimit.pre D succF) := Functor.Final.colimit_pre_isIso _
  have e : colimMap β = inv (colimit.pre D succF) := by
    rw [← Category.comp_id (colimMap β), ← IsIso.hom_inv_id (colimit.pre D succF), ← Category.assoc, hpre,
      Category.id_comp]
  rw [e]
  infer_instance

end Shift

lemma rmap_id0 (K : PtSSet.{0}) : rmap (𝟙 K) = 𝟙 (rp K) := by
  apply PtTop.hom_ext
  change (SSet.toTop.map (toSSet.map (𝟙 K))).hom = _
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

lemma hπMap_bijective_of_iso (r : ℕ) {K L : PtSSet.{0}} (g : K ⟶ L) [IsIso g] :
    Function.Bijective (hπMap r (rmap g)) := by
  refine ⟨fun a b h => ?_, fun a => ⟨hπMap r (rmap (inv g)) a, ?_⟩⟩
  · have k : ∀ c, hπMap r (rmap (inv g)) (hπMap r (rmap g) c) = c := fun c => by
      rw [← hπMap_comp, ← rmap_comp, IsIso.hom_inv_id, hπMap_congr r (rmap_id0 K), hπMap_id]
    rw [← k a, ← k b, h]
  · rw [← hπMap_comp, ← rmap_comp, IsIso.inv_hom_id, hπMap_congr r (rmap_id0 L), hπMap_id]

section Level

open StableAdams.ConnectiveComplexKTheory.SymStab.RTwistIter StableAdams.ConnectiveComplexKTheory.SymStab.SignAll

/-- **At every level, the colimit of the maps `r_{R^i E}` is bijective on positive realized homotopy
groups at the base point.** -/
theorem colim_alpha_bijective (E : SymmetricSpectrum) (K : PointedSSet.{0})
    (f : (StableAdams.SectionedFibrationClassification.SymSp.freeSpectrum 0).obj K ⟶ E) (hf : levelW f) (hE : IsLevelKan E) (n r : ℕ) :
    haveI : ∀ j, SSet.KanComplex (toSSet.obj ((rTower E ⋙ Lv n).obj j)) := fun j =>
      kanComplex_of_isLevelKan (Rpow_isLevelKan j hE) n
    Function.Bijective (hπMap (r + 1) (rmap (colimMap (Functor.whiskerRight (alphaT E) (Lv n))))) := by
  have : ∀ j, SSet.KanComplex (toSSet.obj ((rTower E ⋙ Lv n).obj j)) := fun j =>
    kanComplex_of_isLevelKan (Rpow_isLevelKan j hE) n
  refine bijective_of_agree (r + 1) _ (Functor.whiskerRight (betaT E) (Lv n)) (fun i z => ?_) ?_
  · exact hπ_of_piAgree (alpha_beta_piAgree E K f hf hE i) n r z
  · have : IsIso (colimMap (Functor.whiskerRight (betaT E) (Lv n))) :=
      isIso_colimMap_shift (rTower E ⋙ Lv n) (Functor.whiskerRight (betaT E) (Lv n)) (fun i => by
        rw [Functor.whiskerRight_app, betaT_app, Functor.comp_map, rTower_map_succ])
    exact hπMap_bijective_of_iso _ _

end Level

end StableAdams.ConnectiveComplexKTheory.SymStab.TowerPi
