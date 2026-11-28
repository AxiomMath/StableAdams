module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.SkeletalFiltration.Basic
public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.RationalHomology
import StableAdams.AlgebraicTopology.EilenbergMacLane.GroupCompletion.PositiveConeNerve
import TauCeti.Algebra.Category.ModuleCat.AB
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Integral acyclicity, disjoint unions and products

Integral simplicial chains `C(X) = X.chainComplex ℤ`.

* **`Acyclic K`**: `C(K) → C(Δ⁰)` is a quasi-isomorphism;
* **`quasiIso_sigMap`**: a disjoint union of integral quasi-isomorphisms is one (chains of a disjoint union are the
  coproduct of the chains, and homology commutes with coproducts of modules);
* **`quasiIso_fst_of_acyclic`**: if `K` is acyclic, the projection `L × K → L` is an integral quasi-isomorphism, for
  every simplicial set `L` (columns of the bisimplicial set `(i, j) ↦ L_i × K_j` are disjoint unions of copies of
  `K → Δ⁰`, then the column theorem for diagonals).
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

namespace StableAdams.ConnectiveComplexKTheory.HomologicalFibre

abbrev Zc : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- **Integral acyclicity.** -/
def Acyclic (K : SSet.{0}) : Prop := QuasiIso (SSet.chainComplexMap (toPt K) Zc)

theorem cmap_comp {X Y Z : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    SSet.chainComplexMap (f ≫ g) Zc = SSet.chainComplexMap f Zc ≫ SSet.chainComplexMap g Zc :=
  Functor.map_comp _ _ _

instance {X Y : SSet.{0}} (f : X ⟶ Y) [IsIso f] : QuasiIso (SSet.chainComplexMap f Zc) := by
  have : IsIso (SSet.chainComplexMap f Zc) := Functor.map_isIso _ f
  infer_instance

/-! ### Chains of a disjoint union -/

section Sig

variable {J : Type}

/-- The summand inclusions of chains. -/
def sigChainCofan (X : J → SSet.{0}) : Cofan fun j => (X j).chainComplex Zc :=
  Cofan.mk ((sig X).chainComplex Zc) fun j => SSet.chainComplexMap (sigι X j) Zc

/-- **Chains of a disjoint union are the coproduct of the chains.** -/
def sigChainIsColimit (X : J → SSet.{0}) : IsColimit (sigChainCofan X) := by
  refine HomologicalComplex.isColimitOfEval _ _ (fun m => ?_)
  refine (isColimitMapCoconeCofanMkEquiv (HomologicalComplex.eval _ (ComplexShape.down ℕ) m)
    (fun j => (X j).chainComplex Zc) (fun j => SSet.chainComplexMap (sigι X j) Zc)).symm ?_
  exact SimplicialSerreSpectralSequence.Serre.isColimitCofanOfSigma
    (Cofan.mk (((sig X).chainComplex Zc).X m) (fun j => (SSet.chainComplexMap (sigι X j) Zc).f m))
    (fun j x => SSet.ιChainComplex (X := X j) (n := m) x)
    (fun j => coproductIsCoproduct (fun _ : (X j) _⦋m⦌ => Zc))
    (Equiv.refl _) (fun x => SSet.ιChainComplex (X := sig X) (n := m) x)
    (coproductIsCoproduct (fun _ : (sig X) _⦋m⦌ => Zc))
    (fun j x => SSet.ι_chainComplexMap_f (X := X j) (Y := sig X) (f := sigι X j) (R := Zc) x)

/-- A map of coproduct cofans which is componentwise a homology isomorphism is a homology isomorphism. -/
theorem isIso_homologyMap_of_cofans {K K' : J → ChainComplex (ModuleCat.{0} ℤ) ℕ} {c : Cofan K} {c' : Cofan K'}
    (hc : IsColimit c) (hc' : IsColimit c') (g : ∀ j, K j ⟶ K' j) (φ : c.pt ⟶ c'.pt)
    (hφ : ∀ j, c.inj j ≫ φ = g j ≫ c'.inj j) (n : ℕ)
    (hg : ∀ j, IsIso (HomologicalComplex.homologyMap (g j) n)) :
    IsIso (HomologicalComplex.homologyMap φ n) := by
  have h1 := SimplicialSerreSpectralSequence.Serre.isColimitCofanHomology c hc n
  have h2 := SimplicialSerreSpectralSequence.Serre.isColimitCofanHomology c' hc' n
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
theorem quasiIso_sigMap {X Y : J → SSet.{0}} (f : ∀ j, X j ⟶ Y j)
    (hf : ∀ j, QuasiIso (SSet.chainComplexMap (f j) Zc)) :
    QuasiIso (SSet.chainComplexMap (sigMap f) Zc) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine isIso_homologyMap_of_cofans (sigChainIsColimit X) (sigChainIsColimit Y)
    (fun j => SSet.chainComplexMap (f j) Zc) _ (fun j => ?_) n
    (fun j => (quasiIsoAt_iff_isIso_homologyMap _ n).1 ((quasiIso_iff _).1 (hf j) n))
  change SSet.chainComplexMap (sigι X j) Zc ≫ SSet.chainComplexMap (sigMap f) Zc =
    SSet.chainComplexMap (f j) Zc ≫ SSet.chainComplexMap (sigι Y j) Zc
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

end Sig

/-! ### Products with an acyclic factor -/

section Prod

variable (L K : SSet.{0})

/-- `cst S ⊗ K ≅ ∐_{s ∈ S} K`. -/
def cstTensorIso (S : Type) : cst S ⊗ K ≅ sig (fun _ : S => K) where
  hom := { app _ := TypeCat.ofHom fun p => ⟨p.1, p.2⟩, naturality _ _ _ := rfl }
  inv := { app _ := TypeCat.ofHom fun x => (x.1, x.2), naturality _ _ _ := rfl }

/-- **For acyclic `K`, the projection `cst S ⊗ K → cst S` is a quasi-isomorphism.** -/
theorem quasiIso_fst_cst (S : Type) (hK : Acyclic K) :
    QuasiIso (SSet.chainComplexMap (fst (cst S) K) Zc) := by
  have e : fst (cst S) K = (cstTensorIso K S).hom ≫ (sigMap (fun _ : S => toPt K) ≫ sigPt S) := rfl
  rw [e, cmap_comp, cmap_comp]
  have : QuasiIso (SSet.chainComplexMap (sigMap (fun _ : S => toPt K)) Zc) := quasiIso_sigMap _ fun _ => hK
  infer_instance

/-- The bisimplicial set `(i, j) ↦ L_i × K_j` (outer index `i`). -/
def prodBis : BisimpSet where
  obj i := cst (L.obj i) ⊗ K
  map θ := (Functor.const SimplexCategoryᵒᵖ).map (L.map θ) ▷ K
  map_id i := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, MonoidalCategory.id_whiskerRight]
  map_comp θ θ' := by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, MonoidalCategory.comp_whiskerRight]

/-- The bisimplicial set `(i, j) ↦ L_i`, constant in the inner direction. -/
def cOutBis : BisimpSet := L ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The projection. -/
def prodBisFst : prodBis L K ⟶ cOutBis L where
  app i := fst _ _
  naturality _ _ _ := rfl

/-- `diag (prodBis L K) ≅ L ⊗ K`. -/
def diagProdBisIso : diagSSet (prodBis L K) ≅ L ⊗ K :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

/-- `diag (cOutBis L) ≅ L`. -/
def diagCOutBisIso : diagSSet (cOutBis L) ≅ L :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

/-- **For acyclic `K`, the projection `L × K → L` is an integral quasi-isomorphism.** -/
theorem quasiIso_fst_of_acyclic (hK : Acyclic K) : QuasiIso (SSet.chainComplexMap (fst L K) Zc) := by
  have hd : QuasiIso (SSet.chainComplexMap (diagSSetMap (prodBisFst L K)) Zc) :=
    HZ.ConeBar.quasiIso_diagSSetMap_cols _ fun p => quasiIso_fst_cst K (L.obj (op ⦋p⦌)) hK
  have e : fst L K = (diagProdBisIso L K).inv ≫ diagSSetMap (prodBisFst L K) ≫ (diagCOutBisIso L).hom := rfl
  rw [e, cmap_comp, cmap_comp]
  infer_instance

end Prod

end StableAdams.ConnectiveComplexKTheory.HomologicalFibre
