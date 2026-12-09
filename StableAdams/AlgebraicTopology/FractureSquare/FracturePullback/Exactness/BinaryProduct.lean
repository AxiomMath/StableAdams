module

public import StableAdams.Topology.Homotopy.HomotopyPullback.CospanDiagram
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.SimplexProduct
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Completion.Product.Finite
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.NonemptyVertex
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag
import StableAdams.Topology.Homotopy.HomotopyPullback.HomotopyInvariance
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.GammaSpace.Special.Realization
import StableAdams.Tactic.Extensions

@[expose] public section


/-!
# Componentwise `𝒫_p` preserves binary products

* `hoPbProdHomeo`: the mapping-path homotopy pullback of a product cospan is homeomorphic to the product of the
  homotopy pullbacks;
* `weq_realPair`: the realized coordinate pair `|F(X × Y)| → |F X| × |F Y|` is a weak equivalence whenever `F`
  preserves binary products up to weak equivalence. This holds for `ℚ_∞` (`weq_lift_rat`), for `C_p`
  (`weq_lift_cp`, both from `affine-completion-finite-product-projections`) and for `ℚ_∞ C_p` (`weq_lift_ratCp`, via
  `weq_ratCompletion`);
* **`weq_pbPair`**, **`weq_pUPair`**: the actual `𝒫_p = Sing(|ℚ_∞ K| ×^h_{|ℚ_∞ C_p K|} |C_p K|)` sends
  `X × Y` to `𝒫_p X × 𝒫_p Y` up to weak equivalence (the pair of `𝒫_p`-projections), for all simplicial sets, with no
  connectivity or base point.
-/

open CategoryTheory StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.ArithmeticFracture
open scoped unitInterval
open MonoidalCategory CartesianMonoidalCategory StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.Totalization

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc

section ProdHoPb

variable {Y₁ B₁ C₁ Y₂ B₂ C₂ : Type*} [TopologicalSpace Y₁] [TopologicalSpace B₁] [TopologicalSpace C₁]
  [TopologicalSpace Y₂] [TopologicalSpace B₂] [TopologicalSpace C₂]
  (r₁ : C(Y₁, B₁)) (l₁ : C(C₁, B₁)) (r₂ : C(Y₂, B₂)) (l₂ : C(C₂, B₂))

/-- Pairing of paths, continuously. -/
def pathPair : C(C(I, B₁) × C(I, B₂), C(I, B₁ × B₂)) :=
  (⟨fun x : (C(I, B₁) × C(I, B₂)) × I => (x.1.1 x.2, x.1.2 x.2), by fun_prop⟩ :
    C((C(I, B₁) × C(I, B₂)) × I, B₁ × B₂)).curry

/-- **The homotopy pullback of a product cospan is the product of the homotopy pullbacks.** -/
def hoPbProdHomeo :
    hoPullback (r₁.prodMap r₂) (l₁.prodMap l₂) ≃ₜ hoPullback r₁ l₁ × hoPullback r₂ l₂ where
  toFun z := (⟨(z.1.1.1, ⟨(z.1.2.1.1.1, ContinuousMap.fst.comp z.1.2.1.2),
      congrArg Prod.fst z.1.2.2⟩), congrArg Prod.fst z.2⟩,
    ⟨(z.1.1.2, ⟨(z.1.2.1.1.2, ContinuousMap.snd.comp z.1.2.1.2),
      congrArg Prod.snd z.1.2.2⟩), congrArg Prod.snd z.2⟩)
  invFun w := ⟨((w.1.1.1, w.2.1.1), ⟨((w.1.1.2.1.1, w.2.1.2.1.1), pathPair (w.1.1.2.1.2, w.2.1.2.1.2)),
      Prod.ext w.1.1.2.2 w.2.1.2.2⟩), Prod.ext w.1.2 w.2.2⟩
  left_inv z := rfl
  right_inv w := rfl
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_ <;> refine Continuous.subtype_mk ?_ _ <;>
      refine Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _) <;>
      refine Continuous.prodMk (by fun_prop) ?_
    · exact (ContinuousMap.continuous_postcomp _).comp (by fun_prop)
    · exact (ContinuousMap.continuous_postcomp _).comp (by fun_prop)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk
      (Continuous.prodMk (by fun_prop) (pathPair.continuous.comp (by fun_prop))) _)) _

end ProdHoPb

section PProd

universe u

variable (p : ℕ) [Fact p.Prime]

/-- `|F(X ⊗ Y)| → |F X| × |F Y|` for a functor `F` on simplicial sets, coordinatewise. -/
def realPair (F : SSet.{u} ⥤ SSet.{u}) (X Y : SSet.{u}) :
    C(SSet.toTop.obj (F.obj (X ⊗ Y)), SSet.toTop.obj (F.obj X) × SSet.toTop.obj (F.obj Y)) :=
  ContinuousMap.prodMk (SSet.toTop.map (F.map (fst X Y))).hom (SSet.toTop.map (F.map (snd X Y))).hom

theorem realPair_eq (F : SSet.{u} ⥤ SSet.{u}) (X Y : SSet.{u}) :
    realPair F X Y = (⟨StableAdams.GammaSpaceHomotopyTheory.ProdSimplex.coord (F.obj X) (F.obj Y),
      StableAdams.GammaSpaceHomotopyTheory.ProdSimplex.continuous_coord _ _⟩ : C(_, _)).comp
      (SSet.toTop.map (lift (F.map (fst X Y)) (F.map (snd X Y)))).hom := by
  ext z
  · have h := congrArg (fun φ => (SSet.toTop.map φ).hom z) (lift_fst (F.map (fst X Y)) (F.map (snd X Y)))
    simp only [Functor.map_comp, TopCat.hom_comp, ContinuousMap.comp_apply] at h
    exact h.symm
  · have h := congrArg (fun φ => (SSet.toTop.map φ).hom z) (lift_snd (F.map (fst X Y)) (F.map (snd X Y)))
    simp only [Functor.map_comp, TopCat.hom_comp, ContinuousMap.comp_apply] at h
    exact h.symm

/-- If `F` preserves binary products up to weak equivalence, the realized coordinate pair is a weak equivalence. -/
theorem weq_realPair (F : SSet.{u} ⥤ SSet.{u}) (X Y : SSet.{u})
    (hF : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (lift (F.map (fst X Y)) (F.map (snd X Y)))) :
    IsCubicalWeakEquivalence (realPair F X Y) := by
  rw [realPair_eq]
  exact StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence
    ((StableAdams.GammaSpaceHomotopyTheory.ProdSimplex.isCTHomeo_coord _ _).isWeakHomotopyEquivalence.comp hF)

theorem weq_lift_rat (X Y : SSet.{u}) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
    (lift (ratCompletionFunctor.map (fst X Y)) (ratCompletionFunctor.map (snd X Y))) :=
  StableAdams.ArithmeticFractureSquare.AffineProducts.isWeakEquivalence_projComparison _ X Y

theorem weq_lift_cp (X Y : SSet.{u}) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
    (lift ((completionFunctor p).map (fst X Y)) ((completionFunctor p).map (snd X Y))) :=
  StableAdams.ArithmeticFractureSquare.AffineProducts.isWeakEquivalence_projComparison _ X Y

theorem weq_lift_ratCp (X Y : SSet.{u}) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
    (lift ((completionFunctor p ⋙ ratCompletionFunctor).map (fst X Y))
      ((completionFunctor p ⋙ ratCompletionFunctor).map (snd X Y))) := by
  have e : lift ((completionFunctor p ⋙ ratCompletionFunctor).map (fst X Y))
      ((completionFunctor p ⋙ ratCompletionFunctor).map (snd X Y)) =
      ratCompletionFunctor.map (lift ((completionFunctor p).map (fst X Y)) ((completionFunctor p).map (snd X Y))) ≫
        lift (ratCompletionFunctor.map (fst _ _)) (ratCompletionFunctor.map (snd _ _)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc]; erw [lift_fst]; rw [← Functor.map_comp, lift_fst]; rfl
    · rw [lift_snd, Category.assoc]; erw [lift_snd]; rw [← Functor.map_comp, lift_snd]; rfl
  rw [e]
  exact (weq_ratCompletion _ (weq_lift_cp p X Y)).comp (weq_lift_rat _ _)

/-- The pair of `𝒫_p`-projections `𝒫_p(X ⊗ Y) → 𝒫_p X × 𝒫_p Y`, on the homotopy pullbacks. -/
def pbPair (X Y : SSet.{u}) :
    C((pbUFunctor p).obj (X ⊗ Y), (pbUFunctor p).obj X × (pbUFunctor p).obj Y) :=
  ContinuousMap.prodMk ((pbUFunctor p).map (fst X Y)).hom ((pbUFunctor p).map (snd X Y)).hom

theorem pbPair_r (X Y : SSet.{u}) :
    ((((canonCospan p).r.app X).hom).prodMap (((canonCospan p).r.app Y).hom)).comp
        (realPair ratCompletionFunctor X Y) =
      (realPair (completionFunctor p ⋙ ratCompletionFunctor) X Y).comp ((canonCospan p).r.app (X ⊗ Y)).hom := by
  ext z
  · exact DFunLike.congr_fun ((canonCospan p).r_square (fst X Y)) z
  · exact DFunLike.congr_fun ((canonCospan p).r_square (snd X Y)) z

theorem pbPair_l (X Y : SSet.{u}) :
    ((((canonCospan p).l.app X).hom).prodMap (((canonCospan p).l.app Y).hom)).comp
        (realPair (completionFunctor p) X Y) =
      (realPair (completionFunctor p ⋙ ratCompletionFunctor) X Y).comp ((canonCospan p).l.app (X ⊗ Y)).hom := by
  ext z
  · exact DFunLike.congr_fun ((canonCospan p).l_square (fst X Y)) z
  · exact DFunLike.congr_fun ((canonCospan p).l_square (snd X Y)) z

/-- The product homeomorphism for the canonical cospans of `X` and `Y`. -/
abbrev pbProdHomeo (X Y : SSet.{u}) := hoPbProdHomeo ((canonCospan p).r.app X).hom ((canonCospan p).l.app X).hom
  ((canonCospan p).r.app Y).hom ((canonCospan p).l.app Y).hom

theorem pbPair_eq (X Y : SSet.{u}) :
    pbPair p X Y = (⟨pbProdHomeo p X Y, (pbProdHomeo p X Y).continuous⟩ : C(_, _)).comp
      (hoPbMap (realPair ratCompletionFunctor X Y) (realPair (completionFunctor p ⋙ ratCompletionFunctor) X Y)
        (realPair (completionFunctor p) X Y) (pbPair_r p X Y) (pbPair_l p X Y)) := rfl

/-- **`𝒫_p` preserves binary products up to weak equivalence**: `(𝒫_p pr_X, 𝒫_p pr_Y) : 𝒫_p(X × Y) → 𝒫_p X × 𝒫_p Y`
is a weak equivalence, for all simplicial sets `X`, `Y` (no connectivity or base point). -/
theorem weq_pbPair (X Y : SSet.{u}) : IsCubicalWeakEquivalence (pbPair p X Y) := by
  rw [pbPair_eq]
  exact (isCubicalWeakEquivalence_homeomorph (pbProdHomeo p X Y)).comp
    (isCubicalWeakEquivalence_hoPbMap _ _ _ _ _ (weq_realPair _ X Y (weq_lift_rat X Y))
      (weq_realPair _ X Y (weq_lift_ratCp p X Y)) (weq_realPair _ X Y (weq_lift_cp p X Y)))

/-- The pair of `𝒫_p`-projections as a morphism into the cartesian product of `TopCat`. -/
abbrev pbPairHom (X Y : SSet.{u}) : (pbUFunctor p).obj (X ⊗ Y) ⟶ (pbUFunctor p).obj X ⊗ (pbUFunctor p).obj Y :=
  lift ((pbUFunctor p).map (fst X Y)) ((pbUFunctor p).map (snd X Y))

theorem pbPairHom_hom (X Y : SSet.{u}) : (pbPairHom p X Y).hom = pbPair p X Y := rfl

/-- **`𝒫_p` preserves binary products up to weak equivalence, as simplicial sets**:
`(𝒫_p pr_X, 𝒫_p pr_Y) : 𝒫_p(X × Y) ⟶ 𝒫_p X × 𝒫_p Y` is a weak equivalence. -/
theorem weq_pUPair (X Y : SSet.{u}) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
    (lift ((pUFunctor p).map (fst X Y)) ((pUFunctor p).map (snd X Y))) := by
  show StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (lift (TopCat.toSSet.map ((pbUFunctor p).map (fst X Y)))
    (TopCat.toSSet.map ((pbUFunctor p).map (snd X Y))))
  have e : lift (TopCat.toSSet.map ((pbUFunctor p).map (fst X Y)))
      (TopCat.toSSet.map ((pbUFunctor p).map (snd X Y))) =
      TopCat.toSSet.map (pbPairHom p X Y) ≫
        prodComparison TopCat.toSSet ((pbUFunctor p).obj X) ((pbUFunctor p).obj Y) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, prodComparison_fst, ← Functor.map_comp, lift_fst]
    · rw [lift_snd, Category.assoc, prodComparison_snd, ← Functor.map_comp, lift_snd]
  rw [e]
  refine (StableAdams.ArithmeticFractureSquare.BKCompleteness.isWeakEquivalence_toSSet_map _ ?_).comp
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _)
  rw [pbPairHom_hom]
  exact StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence (weq_pbPair p X Y)

end PProd

end StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
