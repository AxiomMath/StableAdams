module

public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.Acyclic
public import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.EilenbergMacLane.GroupCompletion.PositiveConeNerve
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeHomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Acyclicity through bisimplicial telescopes (the homological core of the McDuff–Segal argument)

Integral coefficients, universe `0`.

* `bijective_ι_zero`: the first leg of a sequential colimit of modules with bijective transitions is bijective;
* **`quasiIso_leg_zero`**: the first leg of a sequential colimit of simplicial sets whose transitions are integral
  quasi-isomorphisms is one (homology commutes with filtered colimits, `HomFilt.hc_homology_isColimit`);
* **`quasiIso_whiskerLeft`**: `L × g` is an integral quasi-isomorphism when `g` is (columns of `(i, j) ↦ L_i × K_j`
  are disjoint unions of copies of `g`, then the column theorem);
* `seqB τ`, `telMap g`: the strict sequential telescope `X →τ X →τ ⋯` of a bisimplicial set and the induced map of
  colimits; `diagF`, **`diag_isColimit`**: the diagonal of the colimit is the colimit of the diagonals;
* **`acyclic_of_telescope`**: let `g : X ⟶ Y` intertwine endomorphisms `τ`, `σ`. If `diag X` is acyclic, `diag σ`
  is a quasi-isomorphism, and every row of the induced map of telescopes is a quasi-isomorphism, then `diag Y` is
  acyclic.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.TelAcyc

open StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.HomologicalFibre StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

/-! ### Sequential colimits with invertible transitions -/

theorem map_zero_bijective {F : ℕ ⥤ ModuleCat.{0} ℤ}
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

theorem bijective_ι_zero {F : ℕ ⥤ ModuleCat.{0} ℤ}
    (h : ∀ n, Function.Bijective (F.map (homOfLE (Nat.le_add_right n 1)))) {c : Cocone F} (hc : IsColimit c) :
    Function.Bijective (c.ι.app 0) := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{0} ℤ)) :=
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
theorem quasiIso_leg_zero {F : ℕ ⥤ SSet.{0}}
    (h : ∀ n, QuasiIso (SSet.chainComplexMap (F.map (homOfLE (Nat.le_add_right n 1))) Zc))
    {c : Cocone F} (hc : IsColimit c) : QuasiIso (SSet.chainComplexMap (c.ι.app 0) Zc) := by
  rw [quasiIso_iff]
  intro q
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  have hH := HomFilt.hc_homology_isColimit (isColimitOfPreserves chZ hc) q
  refine bijective_ι_zero (F := (F ⋙ chZ) ⋙ HomologicalComplex.homologyFunctor _ _ q) (fun n => ?_) hH
  have := (quasiIsoAt_iff_isIso_homologyMap _ q).1 ((quasiIso_iff _).1 (h n) q)
  exact (ConcreteCategory.isIso_iff_bijective _).1 this

/-! ### Products with a quasi-isomorphism -/

section Prod

variable (L : SSet.{0}) {K K' : SSet.{0}} (g : K ⟶ K')

/-- The map `(i, j) ↦ L_i × g_j` of product bisimplicial sets. -/
def prodBisMap : prodBis L K ⟶ prodBis L K' where
  app i := cst (L.obj i) ◁ g
  naturality _ _ _ := (whisker_exchange _ _).symm

theorem quasiIso_cst_whiskerLeft (S : Type) (hg : QuasiIso (SSet.chainComplexMap g Zc)) :
    QuasiIso (SSet.chainComplexMap (cst S ◁ g) Zc) := by
  have e : cst S ◁ g = (cstTensorIso K S).hom ≫ sigMap (fun _ : S => g) ≫ (cstTensorIso K' S).inv := rfl
  rw [e, cmap_comp, cmap_comp]
  have : QuasiIso (SSet.chainComplexMap (sigMap (fun _ : S => g)) Zc) := quasiIso_sigMap _ fun _ => hg
  have : QuasiIso (SSet.chainComplexMap (cstTensorIso K S).hom Zc) := inferInstance
  have : QuasiIso (SSet.chainComplexMap (cstTensorIso K' S).inv Zc) := inferInstance
  infer_instance

/-- **`L × g` is an integral quasi-isomorphism when `g` is.** -/
theorem quasiIso_whiskerLeft (hg : QuasiIso (SSet.chainComplexMap g Zc)) :
    QuasiIso (SSet.chainComplexMap (L ◁ g) Zc) := by
  have hd : QuasiIso (SSet.chainComplexMap (diagSSetMap (prodBisMap L g)) Zc) :=
    HZ.ConeBar.quasiIso_diagSSetMap_cols _ fun p => quasiIso_cst_whiskerLeft g (L.obj (op ⦋p⦌)) hg
  have e : L ◁ g = (diagProdBisIso L K).inv ≫ diagSSetMap (prodBisMap L g) ≫ (diagProdBisIso L K').hom := rfl
  rw [e, cmap_comp, cmap_comp]
  infer_instance

end Prod

/-! ### Bisimplicial telescopes -/

/-- The diagonal as a functor. -/
def diagF : BisimpSet ⥤ SSet.{0} where
  obj := diagSSet
  map := diagSSetMap
  map_id _ := rfl
  map_comp _ _ := rfl

variable {X Y : BisimpSet} (τ : X ⟶ X) (σ : Y ⟶ Y) (g : X ⟶ Y) (hg : τ ≫ g = g ≫ σ)

/-- The sequence `X →τ X →τ ⋯`. -/
abbrev seqB : ℕ ⥤ BisimpSet := Functor.ofSequence (X := fun _ => X) (fun _ => τ)

/-- The map of sequences induced by `g`. -/
def seqMap : seqB τ ⟶ seqB σ :=
  NatTrans.ofSequence (fun _ => g) (fun n => by
    simp only [Functor.ofSequence_map_homOfLE_succ]
    exact hg)

/-- The induced map of telescopes. -/
abbrev telMap : colimit (seqB τ) ⟶ colimit (seqB σ) := colimMap (seqMap τ σ g hg)

/-- **The diagonal of the colimit is the colimit of the diagonals.** -/
def diag_isColimit (F : ℕ ⥤ BisimpSet) : IsColimit (diagF.mapCocone (colimit.cocone F)) :=
  evaluationJointlyReflectsColimits _ fun n => by
    have h := isColimitOfPreserves ((evaluation _ _).obj n)
      (isColimitOfPreserves ((evaluation _ _).obj n) (colimit.isColimit F))
    exact h

lemma toPt_comp {A B : SSet.{0}} (f : A ⟶ B) : f ≫ toPt B = toPt A :=
  SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

lemma acyclic_of_comp {A B : SSet.{0}} (f : A ⟶ B) (hf : QuasiIso (SSet.chainComplexMap f Zc)) (hA : Acyclic A) :
    Acyclic B := by
  unfold Acyclic at *
  rw [← toPt_comp f, cmap_comp] at hA
  exact quasiIso_of_comp_left (SSet.chainComplexMap f Zc) (SSet.chainComplexMap (toPt B) Zc)

lemma acyclic_of_comp' {A B : SSet.{0}} (f : A ⟶ B) (hf : QuasiIso (SSet.chainComplexMap f Zc)) (hB : Acyclic B) :
    Acyclic A := by
  unfold Acyclic at *
  rw [← toPt_comp f, cmap_comp]
  infer_instance

/-- **Acyclicity through a telescope.** -/
theorem acyclic_of_telescope (hX : Acyclic (diagSSet X))
    (hσ : QuasiIso (SSet.chainComplexMap (diagSSetMap σ) Zc))
    (hrow : ∀ p : ℕ, QuasiIso (SSet.chainComplexMap ((telMap τ σ g hg).app (op ⦋p⦌)) Zc)) :
    Acyclic (diagSSet Y) := by
  have hτ : QuasiIso (SSet.chainComplexMap (diagSSetMap τ) Zc) := by
    have h0 : QuasiIso (SSet.chainComplexMap (toPt (diagSSet X)) Zc) := hX
    have h1 : QuasiIso (SSet.chainComplexMap (diagSSetMap τ) Zc ≫ SSet.chainComplexMap (toPt (diagSSet X)) Zc) := by
      rw [← cmap_comp, toPt_comp]; exact h0
    exact quasiIso_of_comp_right (SSet.chainComplexMap (diagSSetMap τ) Zc) (SSet.chainComplexMap (toPt (diagSSet X)) Zc)
  have legX : QuasiIso (SSet.chainComplexMap ((diagF.mapCocone (colimit.cocone (seqB τ))).ι.app 0) Zc) :=
    quasiIso_leg_zero (fun n => by
      change QuasiIso (SSet.chainComplexMap (diagSSetMap ((seqB τ).map (homOfLE (Nat.le_add_right n 1)))) Zc)
      rw [Functor.ofSequence_map_homOfLE_succ]
      exact hτ) (diag_isColimit (seqB τ))
  have legY : QuasiIso (SSet.chainComplexMap ((diagF.mapCocone (colimit.cocone (seqB σ))).ι.app 0) Zc) :=
    quasiIso_leg_zero (fun n => by
      change QuasiIso (SSet.chainComplexMap (diagSSetMap ((seqB σ).map (homOfLE (Nat.le_add_right n 1)))) Zc)
      rw [Functor.ofSequence_map_homOfLE_succ]
      exact hσ) (diag_isColimit (seqB σ))
  have hT : QuasiIso (SSet.chainComplexMap (diagSSetMap (telMap τ σ g hg)) Zc) :=
    HZ.ConeBar.quasiIso_diagSSetMap_cols _ hrow
  have hTX : Acyclic (diagSSet (colimit (seqB τ))) := acyclic_of_comp _ legX hX
  have hTY : Acyclic (diagSSet (colimit (seqB σ))) := acyclic_of_comp _ hT hTX
  exact acyclic_of_comp' _ legY hTY

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.TelAcyc
