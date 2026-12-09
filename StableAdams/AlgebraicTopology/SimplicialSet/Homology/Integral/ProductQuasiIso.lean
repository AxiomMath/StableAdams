module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.SkeletalFiltration.Basic
public import Mathlib.Algebra.Homology.QuasiIso
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.FoldAction.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
import Mathlib.Algebra.Category.ModuleCat.AB
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Integral.BisimplicialDiagonal
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

namespace StableAdams.McDuffSegalGroupCompletion.IntegralBar

theorem cmap_comp {X Y Z : SSet.{1}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    SSet.chainComplexMap (f ≫ g) liftedIntegerCoefficient = SSet.chainComplexMap f liftedIntegerCoefficient ≫ SSet.chainComplexMap g liftedIntegerCoefficient :=
  Functor.map_comp _ _ _

local instance {X Y : SSet.{1}} (f : X ⟶ Y) [IsIso f] : QuasiIso (SSet.chainComplexMap f liftedIntegerCoefficient) := by
  have : IsIso (SSet.chainComplexMap f liftedIntegerCoefficient) := Functor.map_isIso _ f
  infer_instance

/-! ### Chains of a disjoint union -/

section Sig

variable {J : Type 1}

/-- The summand inclusions of chains. -/
def sigChainCofan (X : J → SSet.{1}) : Cofan fun j => (X j).chainComplex liftedIntegerCoefficient :=
  Cofan.mk ((sig X).chainComplex liftedIntegerCoefficient) fun j => SSet.chainComplexMap (sigι X j) liftedIntegerCoefficient

/-- **Chains of a disjoint union are the coproduct of the chains.** -/
def sigChainIsColimit (X : J → SSet.{1}) : IsColimit (sigChainCofan X) := by
  refine HomologicalComplex.isColimitOfEval _ _ (fun m => ?_)
  refine (isColimitMapCoconeCofanMkEquiv (HomologicalComplex.eval _ (ComplexShape.down ℕ) m)
    (fun j => (X j).chainComplex liftedIntegerCoefficient) (fun j => SSet.chainComplexMap (sigι X j) liftedIntegerCoefficient)).symm ?_
  exact StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.isColimitCofanOfSigma
    (Cofan.mk (((sig X).chainComplex liftedIntegerCoefficient).X m) (fun j => (SSet.chainComplexMap (sigι X j) liftedIntegerCoefficient).f m))
    (fun j x => SSet.ιChainComplex (X := X j) (n := m) x)
    (fun j => coproductIsCoproduct (fun _ : (X j) _⦋m⦌ => liftedIntegerCoefficient))
    (Equiv.refl _) (fun x => SSet.ιChainComplex (X := sig X) (n := m) x)
    (coproductIsCoproduct (fun _ : (sig X) _⦋m⦌ => liftedIntegerCoefficient))
    (fun j x => SSet.ι_chainComplexMap_f (X := X j) (Y := sig X) (f := sigι X j) (R := liftedIntegerCoefficient) x)

/-- A map of coproduct cofans which is componentwise a homology isomorphism is a homology isomorphism. -/
theorem isIso_homologyMap_of_cofans {K K' : J → ChainComplex (ModuleCat.{1} (ULift.{1} ℤ)) ℕ} {c : Cofan K} {c' : Cofan K'}
    (hc : IsColimit c) (hc' : IsColimit c') (g : ∀ j, K j ⟶ K' j) (φ : c.pt ⟶ c'.pt)
    (hφ : ∀ j, c.inj j ≫ φ = g j ≫ c'.inj j) (n : ℕ)
    (hg : ∀ j, IsIso (HomologicalComplex.homologyMap (g j) n)) :
    IsIso (HomologicalComplex.homologyMap φ n) := by
  have h1 := StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.isColimitCofanHomology c hc n
  have h2 := StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.isColimitCofanHomology c' hc' n
  let ψ : c'.pt.homology n ⟶ c.pt.homology n := Cofan.IsColimit.desc h2
    (fun j => inv (HomologicalComplex.homologyMap (g j) n) ≫ HomologicalComplex.homologyMap (c.inj j) n)
  have hh : ∀ j, HomologicalComplex.homologyMap (c.inj j) n ≫ HomologicalComplex.homologyMap φ n =
      HomologicalComplex.homologyMap (g j) n ≫ HomologicalComplex.homologyMap (c'.inj j) n := fun j => by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, hφ]
  refine ⟨ψ, ?_, ?_⟩
  · refine Cofan.IsColimit.hom_ext h1 _ _ fun j => ?_
    change HomologicalComplex.homologyMap (c.inj j) n ≫ HomologicalComplex.homologyMap φ n ≫ ψ = _
    rw [← Category.assoc, hh, Category.assoc]
    have := Cofan.IsColimit.fac h2 (fun j => inv (HomologicalComplex.homologyMap (g j) n) ≫
      HomologicalComplex.homologyMap (c.inj j) n) j
    simp only [cofan_mk_inj] at this
    rw [this, IsIso.hom_inv_id_assoc]
    exact (Category.comp_id _).symm
  · refine Cofan.IsColimit.hom_ext h2 _ _ fun j => ?_
    change HomologicalComplex.homologyMap (c'.inj j) n ≫ ψ ≫ HomologicalComplex.homologyMap φ n = _
    have := Cofan.IsColimit.fac h2 (fun j => inv (HomologicalComplex.homologyMap (g j) n) ≫
      HomologicalComplex.homologyMap (c.inj j) n) j
    simp only [cofan_mk_inj] at this
    rw [← Category.assoc, this, Category.assoc, hh, IsIso.inv_hom_id_assoc]
    exact (Category.comp_id _).symm

/-- **A disjoint union of integral quasi-isomorphisms is one.** -/
theorem quasiIso_sigMap {X Y : J → SSet.{1}} (f : ∀ j, X j ⟶ Y j)
    (hf : ∀ j, QuasiIso (SSet.chainComplexMap (f j) liftedIntegerCoefficient)) :
    QuasiIso (SSet.chainComplexMap (sigMap f) liftedIntegerCoefficient) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine isIso_homologyMap_of_cofans (sigChainIsColimit X) (sigChainIsColimit Y)
    (fun j => SSet.chainComplexMap (f j) liftedIntegerCoefficient) _ (fun j => ?_) n
    (fun j => (quasiIsoAt_iff_isIso_homologyMap _ n).1 ((quasiIso_iff _).1 (hf j) n))
  change SSet.chainComplexMap (sigι X j) liftedIntegerCoefficient ≫ SSet.chainComplexMap (sigMap f) liftedIntegerCoefficient =
    SSet.chainComplexMap (f j) liftedIntegerCoefficient ≫ SSet.chainComplexMap (sigι Y j) liftedIntegerCoefficient
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

end Sig

variable (L K : SSet.{1})

def cstTensorIso (S : Type 1) : cst S ⊗ K ≅ sig (fun _ : S => K) where
  hom := { app _ := TypeCat.ofHom fun p => ⟨p.1, p.2⟩, naturality _ _ _ := rfl }
  inv := { app _ := TypeCat.ofHom fun x => (x.1, x.2), naturality _ _ _ := rfl }

def prodBis : StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.BisSet.{1} where
  obj i := cst (L.obj i) ⊗ K
  map θ := (Functor.const SimplexCategoryᵒᵖ).map (L.map θ) ▷ K
  map_id i := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, MonoidalCategory.id_whiskerRight]
  map_comp θ θ' := by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, MonoidalCategory.comp_whiskerRight]

def diagProdBisIso : StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (prodBis L K) ≅ L ⊗ K :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl


section Prod

variable (L : SSet.{1}) {K K' : SSet.{1}} (g : K ⟶ K')

/-- The map `(i, j) ↦ L_i × g_j` of product bisimplicial sets. -/
def prodBisMap : prodBis L K ⟶ prodBis L K' where
  app i := cst (L.obj i) ◁ g
  naturality _ _ _ := (whisker_exchange _ _).symm

theorem quasiIso_cst_whiskerLeft (S : Type 1) (hg : QuasiIso (SSet.chainComplexMap g liftedIntegerCoefficient)) :
    QuasiIso (SSet.chainComplexMap (cst S ◁ g) liftedIntegerCoefficient) := by
  have e : cst S ◁ g = (cstTensorIso K S).hom ≫ sigMap (fun _ : S => g) ≫ (cstTensorIso K' S).inv := rfl
  rw [e, cmap_comp, cmap_comp]
  have : QuasiIso (SSet.chainComplexMap (sigMap (fun _ : S => g)) liftedIntegerCoefficient) := quasiIso_sigMap _ fun _ => hg
  have : QuasiIso (SSet.chainComplexMap (cstTensorIso K S).hom liftedIntegerCoefficient) := inferInstance
  have : QuasiIso (SSet.chainComplexMap (cstTensorIso K' S).inv liftedIntegerCoefficient) := inferInstance
  infer_instance

/-- **`L × g` is an integral quasi-isomorphism when `g` is.** -/
theorem quasiIso_whiskerLeft (hg : QuasiIso (SSet.chainComplexMap g liftedIntegerCoefficient)) :
    QuasiIso (SSet.chainComplexMap (L ◁ g) liftedIntegerCoefficient) := by
  have hd : QuasiIso (SSet.chainComplexMap (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (prodBisMap L g)) liftedIntegerCoefficient) :=
    quasiIso_diagMap_cols _ fun p => quasiIso_cst_whiskerLeft g (L.obj (op ⦋p⦌)) hg
  have e : L ◁ g = (diagProdBisIso L K).inv ≫ StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (prodBisMap L g) ≫ (diagProdBisIso L K').hom := rfl
  rw [e, cmap_comp, cmap_comp]
  infer_instance

end Prod

end StableAdams.McDuffSegalGroupCompletion.IntegralBar
