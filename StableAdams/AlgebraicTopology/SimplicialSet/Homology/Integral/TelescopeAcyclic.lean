module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Integral.BisimplicialDiagonal
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Integral.ProductQuasiIso
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

namespace StableAdams.McDuffSegalGroupCompletion.IntegralBar

abbrev chZ : SSet.{1} ⥤ ChainComplex (ModuleCat.{1} (ULift.{1} ℤ)) ℕ :=
  (SSet.chainComplexFunctor _).obj liftedIntegerCoefficient

instance chZ_preservesColimitsOfShape (J : Type) [SmallCategory J] :
    PreservesColimitsOfShape J chZ := by
  refine HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n => ?_
  have : PreservesColimitsOfShape J (sigmaConst.obj liftedIntegerCoefficient) :=
    (sigmaConstAdj liftedIntegerCoefficient).leftAdjoint_preservesColimits.preservesColimitsOfShape
  exact (inferInstance : PreservesColimitsOfShape J
    ((evaluation SimplexCategoryᵒᵖ (Type 1)).obj (op ⦋n⦌) ⋙ sigmaConst.obj liftedIntegerCoefficient))

/-! ### Sequential colimits with invertible transitions -/

theorem map_zero_bijective {F : ℕ ⥤ ModuleCat.{1} (ULift.{1} ℤ)}
    (h : ∀ n, Function.Bijective (F.map (homOfLE (Nat.le_add_right n 1)))) (k : ℕ) :
    Function.Bijective (F.map (homOfLE (Nat.zero_le k))) := by
  induction k with
  | zero =>
    rw [show (homOfLE (Nat.zero_le 0) : (0 : ℕ) ⟶ 0) = 𝟙 0 from Subsingleton.elim _ _, F.map_id]
    exact Function.bijective_id
  | succ k ih =>
    rw [show (homOfLE (Nat.zero_le (k + 1)) : (0 : ℕ) ⟶ k + 1) =
      homOfLE (Nat.zero_le k) ≫ homOfLE (Nat.le_add_right k 1) from Subsingleton.elim _ _, F.map_comp]
    exact (h k).comp ih

theorem bijective_ι_zero {F : ℕ ⥤ ModuleCat.{1} (ULift.{1} ℤ)}
    (h : ∀ n, Function.Bijective (F.map (homOfLE (Nat.le_add_right n 1)))) {c : Cocone F} (hc : IsColimit c) :
    Function.Bijective (c.ι.app 0) := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{1} (ULift.{1} ℤ))) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  have hw : ∀ (j : ℕ) (y : F.obj 0), c.ι.app j (F.map (homOfLE (Nat.zero_le j)) y) = c.ι.app 0 y :=
    fun j y => by rw [← ConcreteCategory.comp_apply, c.w]
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · obtain ⟨k, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq F hc x y hxy
    rw [Subsingleton.elim f (homOfLE (Nat.zero_le k)), Subsingleton.elim g (homOfLE (Nat.zero_le k))] at hfg
    exact (map_zero_bijective h k).1 hfg
  · obtain ⟨k, w, rfl⟩ := Concrete.isColimit_exists_rep F hc z
    obtain ⟨v, rfl⟩ := (map_zero_bijective h k).2 w
    exact ⟨v, (hw k v).symm⟩

/-- **The first leg of a sequential colimit with quasi-isomorphic transitions is a quasi-isomorphism.** -/
theorem quasiIso_leg_zero {F : ℕ ⥤ SSet.{1}}
    (h : ∀ n, QuasiIso (SSet.chainComplexMap (F.map (homOfLE (Nat.le_add_right n 1))) liftedIntegerCoefficient))
    {c : Cocone F} (hc : IsColimit c) : QuasiIso (SSet.chainComplexMap (c.ι.app 0) liftedIntegerCoefficient) := by
  rw [quasiIso_iff]
  intro q
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  have hH := homology_isColimit (isColimitOfPreserves chZ hc) q
  refine bijective_ι_zero (F := (F ⋙ chZ) ⋙ HomologicalComplex.homologyFunctor _ _ q) (fun n => ?_) hH
  have := (quasiIsoAt_iff_isIso_homologyMap _ q).1 ((quasiIso_iff _).1 (h n) q)
  exact (ConcreteCategory.isIso_iff_bijective _).1 this

/-! ### Bisimplicial telescopes -/

/-- The diagonal as a functor. -/
def diagF : StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.BisSet.{1} ⥤ SSet.{1} where
  obj := StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj
  map := StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map
  map_id _ := rfl
  map_comp _ _ := rfl

variable {X Y : StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.BisSet.{1}} (τ : X ⟶ X) (σ : Y ⟶ Y) (g : X ⟶ Y) (hg : τ ≫ g = g ≫ σ)

/-- The sequence `X →τ X →τ ⋯`. -/
abbrev seqB : ℕ ⥤ StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.BisSet.{1} := Functor.ofSequence (X := fun _ => X) (fun _ => τ)

/-- The map of sequences induced by `g`. -/
def seqMap : seqB τ ⟶ seqB σ :=
  NatTrans.ofSequence (fun _ => g) (fun n => by
    simp only [Functor.ofSequence_map_homOfLE_succ]
    exact hg)

/-- The induced map of telescopes. -/
abbrev telMap : colimit (seqB τ) ⟶ colimit (seqB σ) := colimMap (seqMap τ σ g hg)

/-- **The diagonal of the colimit is the colimit of the diagonals.** -/
def diag_isColimit (F : ℕ ⥤ StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.BisSet.{1}) : IsColimit (diagF.mapCocone (colimit.cocone F)) :=
  evaluationJointlyReflectsColimits _ fun n => by
    have h := isColimitOfPreserves ((evaluation _ _).obj n)
      (isColimitOfPreserves ((evaluation _ _).obj n) (colimit.isColimit F))
    exact h

lemma toPt_comp {A B : SSet.{1}} (f : A ⟶ B) : f ≫ toPt B = toPt A :=
  SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

lemma acyclic_of_comp {A B : SSet.{1}} (f : A ⟶ B) (hf : QuasiIso (SSet.chainComplexMap f liftedIntegerCoefficient)) (hA : Acyclic A) :
    Acyclic B := by
  unfold Acyclic at *
  rw [← toPt_comp f, cmap_comp] at hA
  exact quasiIso_of_comp_left (SSet.chainComplexMap f liftedIntegerCoefficient) (SSet.chainComplexMap (toPt B) liftedIntegerCoefficient)

lemma acyclic_of_comp' {A B : SSet.{1}} (f : A ⟶ B) (hf : QuasiIso (SSet.chainComplexMap f liftedIntegerCoefficient)) (hB : Acyclic B) :
    Acyclic A := by
  unfold Acyclic at *
  rw [← toPt_comp f, cmap_comp]
  infer_instance

/-- **Acyclicity through a telescope.** -/
theorem acyclic_of_telescope (hX : Acyclic (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj X))
    (hσ : QuasiIso (SSet.chainComplexMap (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map σ) liftedIntegerCoefficient))
    (hrow : ∀ p : ℕ, QuasiIso (SSet.chainComplexMap ((telMap τ σ g hg).app (op ⦋p⦌)) liftedIntegerCoefficient)) :
    Acyclic (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj Y) := by
  have hτ : QuasiIso (SSet.chainComplexMap (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map τ) liftedIntegerCoefficient) := by
    have h0 : QuasiIso (SSet.chainComplexMap (toPt (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj X)) liftedIntegerCoefficient) := hX
    have h1 : QuasiIso (SSet.chainComplexMap (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map τ) liftedIntegerCoefficient ≫ SSet.chainComplexMap (toPt (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj X)) liftedIntegerCoefficient) := by
      rw [← cmap_comp, toPt_comp]; exact h0
    exact quasiIso_of_comp_right (SSet.chainComplexMap (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map τ) liftedIntegerCoefficient) (SSet.chainComplexMap (toPt (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj X)) liftedIntegerCoefficient)
  have legX : QuasiIso (SSet.chainComplexMap ((diagF.mapCocone (colimit.cocone (seqB τ))).ι.app 0) liftedIntegerCoefficient) :=
    quasiIso_leg_zero (fun n => by
      change QuasiIso (SSet.chainComplexMap (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map ((seqB τ).map (homOfLE (Nat.le_add_right n 1)))) liftedIntegerCoefficient)
      rw [Functor.ofSequence_map_homOfLE_succ]
      exact hτ) (diag_isColimit (seqB τ))
  have legY : QuasiIso (SSet.chainComplexMap ((diagF.mapCocone (colimit.cocone (seqB σ))).ι.app 0) liftedIntegerCoefficient) :=
    quasiIso_leg_zero (fun n => by
      change QuasiIso (SSet.chainComplexMap (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map ((seqB σ).map (homOfLE (Nat.le_add_right n 1)))) liftedIntegerCoefficient)
      rw [Functor.ofSequence_map_homOfLE_succ]
      exact hσ) (diag_isColimit (seqB σ))
  have hT : QuasiIso (SSet.chainComplexMap (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (telMap τ σ g hg)) liftedIntegerCoefficient) :=
    quasiIso_diagMap_cols _ hrow
  have hTX : Acyclic (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (colimit (seqB τ))) := acyclic_of_comp _ legX hX
  have hTY : Acyclic (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (colimit (seqB σ))) := acyclic_of_comp _ hT hTX
  exact acyclic_of_comp' _ legY hTY

end StableAdams.McDuffSegalGroupCompletion.IntegralBar
