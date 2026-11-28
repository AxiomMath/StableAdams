module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.SpectrumHomotopyExtension
import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.RealizationNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realization of the full Γ interval tensor

The ordinary product interval evaluates through the literal pointed smash tensor.
Both endpoint inclusions and source naturality retain the full realized map.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.SectionedFibrationClassification.BFGamma StableAdams.SequentialMappingCone.SequentialCone
open scoped unitInterval Topology.Homotopy
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open ClosedMappingTorus

/-- The source-first product maps into the actual pointed Γ tensor in degree zero. -/
def gammaIntervalSimplex (B : GammaSpace.{u}) :
    toSSet.obj (B.nabla.E 0) ⊗ interval ⟶ toSSet.obj ((tensObj B interval).nabla.E 0) where
  app _ := TypeCat.ofHom fun z => PointedSmash.mk z.1 (some z.2)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Jointly continuous insertion into the realized full Γ interval tensor. -/
def gammaIntervalReal (B : GammaSpace.{u}) :
    C(unitInterval × |toSSet.obj (B.nabla.E 0)|,
      |toSSet.obj ((tensObj B interval).nabla.E 0)|) :=
  ⟨fun z => SSet.toTop.map (gammaIntervalSimplex B)
      ((productHomeoOfCompact _ interval).symm (z.2, intervalHomeo z.1)),
    (SSet.toTop.map (gammaIntervalSimplex B)).hom.continuous.comp
      ((productHomeoOfCompact _ interval).symm.continuous.comp
        (continuous_snd.prodMk (intervalHomeo.continuous.comp continuous_fst)))⟩

private def intervalEnd (K : SSet.{u}) (i : Fin 2) : K ⟶ K ⊗ interval where
  app k := TypeCat.ofHom fun x => (x, endpoint i k)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

private theorem productInterval_end (K : SSet.{u}) (i : Fin 2) (x : |K|) :
    (productHomeoOfCompact K interval).symm
      (x, intervalHomeo (if i = 0 then 0 else 1)) = SSet.toTop.map (intervalEnd K i) x := by
  obtain ⟨n, a, w, rfl⟩ := exists_simplex x
  rw [simplex_naturality, productHomeoOfCompact_symm_apply, Equiv.symm_apply_eq,
    coordEquiv_apply, coord_simplex, StableAdams.TwoEdgeCircle.interval_endpoint]
  refine Prod.ext rfl ?_
  change simplex (endpoint i (op ⦋0⦌)) default = simplex (endpoint i (op ⦋n⦌)) w
  exact ((simplex_map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) (endpoint i (op ⦋0⦌)) w).trans
    (congrArg (fun v => simplex (endpoint i (op ⦋0⦌)) v) (Subsingleton.elim _ _))).symm

/-- The continuous insertion has the prescribed actual Γ endpoint at every source point. -/
theorem gammaIntervalReal_endpoint (B : GammaSpace.{u}) (i : Fin 2)
    (x : |toSSet.obj (B.nabla.E 0)|) :
    gammaIntervalReal B ((if i = 0 then 0 else 1), x) =
      realizedSpectrumMap (GammaSpace.nablaMap (gammaEndpoint B i)) x := by
  change SSet.toTop.map (gammaIntervalSimplex B)
    ((productHomeoOfCompact _ interval).symm _) = _
  rw [productInterval_end, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem productInterval_natural {K L : SSet.{u}} (f : K ⟶ L)
    (x : |K|) (t : unitInterval) :
    SSet.toTop.map (f ⊗ₘ 𝟙 interval)
      ((productHomeoOfCompact K interval).symm (x, intervalHomeo t)) =
        (productHomeoOfCompact L interval).symm (SSet.toTop.map f x, intervalHomeo t) := by
  apply (coordEquiv L interval).injective
  rw [coordEquiv_apply, coord_naturality, ← coordEquiv_apply]
  change Prod.map (SSet.toTop.map f) (SSet.toTop.map (𝟙 interval))
    ((coordEquiv K interval) ((coordEquiv K interval).symm (x, intervalHomeo t))) =
      (coordEquiv L interval) ((coordEquiv L interval).symm
        (SSet.toTop.map f x, intervalHomeo t))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, CategoryTheory.Functor.map_id]
  rfl

/-- Source maps act on every point of the realized tensor, not only its endpoints. -/
theorem gammaIntervalReal_natural {B D : GammaSpace.{u}} (f : B ⟶ D)
    (t : unitInterval) (x : |toSSet.obj (B.nabla.E 0)|) :
    realizedSpectrumMap (GammaSpace.nablaMap (tensMapL f interval)) (gammaIntervalReal B (t, x)) =
      gammaIntervalReal D (t, realizedSpectrumMap (GammaSpace.nablaMap f) x) := by
  have h : gammaIntervalSimplex B ≫
      toSSet.map ((GammaSpace.nablaMap (tensMapL f interval)).f 0) =
    (toSSet.map ((GammaSpace.nablaMap f).f 0) ⊗ₘ 𝟙 interval) ≫ gammaIntervalSimplex D := by
    apply NatTrans.ext
    funext k
    exact ConcreteCategory.hom_ext _ _ fun _ => rfl
  change SSet.toTop.map (toSSet.map ((GammaSpace.nablaMap (tensMapL f interval)).f 0))
    (SSet.toTop.map (gammaIntervalSimplex B) _) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, h, Functor.map_comp,
    ConcreteCategory.comp_apply, productInterval_natural]
  rfl

/-- Realization of a supplied full Γ interval map. -/
def gammaIntervalEval {B C : GammaSpace.{u}} (H : tensObj B interval ⟶ C) :
    C(unitInterval × |toSSet.obj (B.nabla.E 0)|, |toSSet.obj (C.nabla.E 0)|) :=
  (realizedSpectrumMap (GammaSpace.nablaMap H)).comp (gammaIntervalReal B)

/-- Endpoint evaluation realizes the literal Γ endpoint composite. -/
theorem gammaIntervalEval_endpoint {B C : GammaSpace.{u}} (H : tensObj B interval ⟶ C)
    (i : Fin 2) (x : |toSSet.obj (B.nabla.E 0)|) :
    gammaIntervalEval H ((if i = 0 then 0 else 1), x) =
      realizedSpectrumMap (GammaSpace.nablaMap (gammaEndpoint B i ≫ H)) x := by
  change realizedSpectrumMap (GammaSpace.nablaMap H) (gammaIntervalReal B _) = _
  rw [gammaIntervalReal_endpoint, ← ContinuousMap.comp_apply, ← realizedSpectrumMap_comp]
  change realizedSpectrumMap (nablaFunctor.map (gammaEndpoint B i) ≫ nablaFunctor.map H) x = _
  rw [← Functor.map_comp]
  rfl

/-- Evaluation respects full source precomposition of Γ tensor maps. -/
theorem gammaIntervalEval_precomp {B D C : GammaSpace.{u}} (f : B ⟶ D)
    (H : tensObj D interval ⟶ C) (t : unitInterval) (x : |toSSet.obj (B.nabla.E 0)|) :
    gammaIntervalEval (tensMapL f interval ≫ H) (t, x) =
      gammaIntervalEval H (t, realizedSpectrumMap (GammaSpace.nablaMap f) x) := by
  change realizedSpectrumMap (nablaFunctor.map (tensMapL f interval ≫ H)) _ = _
  rw [Functor.map_comp, realizedSpectrumMap_comp]
  change realizedSpectrumMap (GammaSpace.nablaMap H)
    (realizedSpectrumMap (GammaSpace.nablaMap (tensMapL f interval)) _) = _
  rw [gammaIntervalReal_natural]
  rfl

/-- The literal tensor evaluation is the homotopy through the retained spectral cylinder. -/
theorem gammaIntervalEval_segal {B C : GammaSpace.{u}} (f : B ⟶ B) (j : B ⟶ C)
    (H : tensObj B interval ⟶ C)
    (h₀ : gammaEndpoint B 0 ≫ H = j) (h₁ : gammaEndpoint B 1 ≫ H = f ≫ j) :
    gammaIntervalEval H = (segalRealizedHomotopy f j H h₀ h₁).toContinuousMap := by
  apply ContinuousMap.ext
  rintro ⟨t, x⟩
  have h := segalHomotopyExtension_interval f j H h₀ h₁
  have hs := congrArg (fun m => toSSet.map (m.f 0)) h
  change toSSet.map ((StableAdams.FreeSequentialSpectra.homotopy (𝟙 B.nabla)
    (GammaSpace.nablaMap f)).f 0 ≫ (segalHomotopyExtension f j H h₀ h₁).f 0) =
      toSSet.map ((nablaTensInv B interval).f 0 ≫ (GammaSpace.nablaMap H).f 0) at hs
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hs
  let s : toSSet.obj (B.nabla.E 0) ⊗ interval ⟶
      toSSet.obj ((Spectrum.tensor B.nabla interval).E 0) := {
    app _ := TypeCat.ofHom fun z => PointedSmash.mk z.1 (some z.2)
    naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl }
  have hsmash : s ≫ toSSet.map ((nablaTensInv B interval).f 0) =
      gammaIntervalSimplex B := by
    apply NatTrans.ext
    funext k
    exact ConcreteCategory.hom_ext _ _ fun _ => rfl
  have hleg := congrArg (s ≫ ·) hs
  rw [← Category.assoc, ← Category.assoc, hsmash] at hleg
  change _ = SSet.toTop.map (toSSet.map ((segalHomotopyExtension f j H h₀ h₁).f 0))
    (SSet.toTop.map _ _)
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
  change gammaIntervalEval H (t, x) = SSet.toTop.map
    ((s ≫ toSSet.map ((StableAdams.FreeSequentialSpectra.homotopy
      (𝟙 B.nabla) (GammaSpace.nablaMap f)).f 0)) ≫
        toSSet.map ((segalHomotopyExtension f j H h₀ h₁).f 0)) _
  rw [hleg, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
  rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
