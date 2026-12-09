module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.FiniteProducts
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.MayMapActionNerve
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realization of the fixed-index coordinate schemes `O_I`

For a block-presented `P` and a grading `I = (i₁, …, iₙ)`, the actual simplicial scheme
`O_I = (∏ₜ X^{i_t}) × H_I` (`OIsimp`, operators on the singleton factors, identity on `H_I`) has
degreewise analytic points `H_I(ℂ) × ∏ₜ P(X^{i_t}_s)` (`oiPtHomeo`, given by the actual coordinate
projections `cc`, `xc`), naturally in the simplex (`oiPtHomeo_natural`); hence its realization is
`|O_I| ≃ₜ H_I(ℂ) ×ₖ ∏ₜ |X^{i_t}|` (`oIReal`), by the canonical projection homeomorphism of the block
product, with the generator formula `oIReal_mk`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.SectionedFibrationClassification

namespace StableAdams.AlgebraicPermutativeCategories

noncomputable section

namespace BlockPres

open GradedPermCat

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P) {n : ℕ} (I : Fin n → ℕ)

/-- The ranks of the singleton blocks of `O_I`, in increasing order. -/
abbrev rI : Fin (Finset.univ : Finset (Fin n)).card → ℕ := fun k => I (sEnum Finset.univ k)

/-- The analytic comparison group `H_I(ℂ) = ∏_T G_{μ_I(T)}(ℂ)`. -/
abbrev KH : Type := ∀ k : Fin (Fintype.card (CompSub n)), P.GP (muI I (compEnum n k).1)

/-- Degreewise analytic points of `O_I`: comparison coordinates and singleton coordinates. -/
def oiPtHomeo (s : SimplexCategoryᵒᵖ) :
    Pt (P.OIS I s Finset.univ).hom ≃ₜ KH (P := P) I × ∀ k, P.XP (rI I k) s :=
  (prodPtHomeomorph _ _).trans ((Homeomorph.prodComm _ _).trans
    (Homeomorph.prodCongr (finProdPtHomeo _) (finProdPtHomeo _)))

variable {I}

theorem oiPtHomeo_fst (s : SimplexCategoryᵒᵖ) (x : Pt (P.OIS I s Finset.univ).hom) (k) :
    (oiPtHomeo I s x).1 k = (ptE _).symm (ptE _ x ≫ P.cc I s Finset.univ ≫ finπ _ k) :=
  (finProdPtHomeo_apply _ _ k).trans
    (congrArg (ptE _).symm (Category.assoc (ptE _ x) (P.cc I s Finset.univ) (finπ _ k)))

theorem oiPtHomeo_snd (s : SimplexCategoryᵒᵖ) (x : Pt (P.OIS I s Finset.univ).hom) (k) :
    (oiPtHomeo I s x).2 k = (ptE _).symm (ptE _ x ≫ P.xc I s Finset.univ k) :=
  finProdPtHomeo_apply _ _ k

/-- Naturality: the operators act on the singleton coordinates and fix the comparison coordinates. -/
theorem oiPtHomeo_natural {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (x : Pt (P.OIS I s Finset.univ).hom) :
    oiPtHomeo I s' ((anSO (OIsimp P I Finset.univ)).map α x) =
      ((oiPtHomeo I s x).1, fun k => opAn α ((oiPtHomeo I s x).2 k)) := by
  have hmap : ptE _ ((anSO (OIsimp P I Finset.univ)).map α x : Pt (P.OIS I s' Finset.univ).hom) =
      ptE _ x ≫ P.OISmap I Finset.univ α := rfl
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · refine (oiPtHomeo_fst s' _ k).trans ((congrArg (ptE _).symm ?_).trans (oiPtHomeo_fst s x k).symm)
    refine (congrArg (fun f => f ≫ P.cc I s' Finset.univ ≫ finπ _ k) hmap).trans ?_
    simp only [Category.assoc, OISmap_cc_assoc]
  · refine (oiPtHomeo_snd s' _ k).trans ?_
    show _ = opAn α ((oiPtHomeo I s x).2 k)
    rw [oiPtHomeo_snd, opAn, ptE_symm_apply]
    congr 1
    refine (congrArg (fun f => f ≫ P.xc I s' Finset.univ k) hmap).trans ?_
    simp only [Category.assoc, OISmap_xc]

/-! ### The block presentation of `O_I` -/

variable [hL : ∀ i s, LocallyCompactSpace (P.XP i s)] [hT : ∀ i s, T2Space (P.XP i s)]
  [hGL : ∀ i, LocallyCompactSpace (P.GP i)] [hGT : ∀ i, T2Space (P.GP i)]

instance lc_DPt (m : ℕ) (s : SimplexCategory) :
    LocallyCompactSpace (StableAdams.SimplicialSpaceRealization.DPt (U := B.U m) (A := B.A m) s) :=
  haveI : LocallyCompactSpace ((anSO (P.X m)).obj (op s)) := hL m (op s)
  (TopCat.homeoOfIso ((B.e m).app (op s))).symm.isOpenEmbedding.locallyCompactSpace

instance t2_DPt (m : ℕ) (s : SimplexCategory) :
    T2Space (StableAdams.SimplicialSpaceRealization.DPt (U := B.U m) (A := B.A m) s) :=
  haveI : T2Space ((anSO (P.X m)).obj (op s)) := hT m (op s)
  (TopCat.homeoOfIso ((B.e m).app (op s))).symm.isEmbedding.t2Space

variable (I)

/-- Degreewise: analytic points of `O_I` as the block-product degree `H_I(ℂ) ×ₖ ∏ ⋀ C(f^{i_t})`. -/
def oiBlockHomeo (s : SimplexCategoryᵒᵖ) :
    (anSO (OIsimp P I Finset.univ)).obj s ≃ₜ (B.BP (rI I) (KH (P := P) I)).obj s :=
  haveI : IsGeneratedBy tests.{0} (KH (P := P) I × ∀ k, StableAdams.SimplicialSpaceRealization.DPt (U := B.U (rI I k))
      (A := B.A (rI I k)) s.unop) := isGeneratedBy_of_locallyCompact _
  (oiPtHomeo I s).trans ((Homeomorph.prodCongr (Homeomorph.refl _)
    (Homeomorph.piCongrRight fun k => TopCat.homeoOfIso ((B.e (rI I k)).app s))).trans
    (IsGeneratedBy.homeomorph (X := tests.{0}) (Y := KH (P := P) I × ∀ k, StableAdams.SimplicialSpaceRealization.DPt
      (U := B.U (rI I k)) (A := B.A (rI I k)) s.unop)).symm)

lemma bq_oiBlockHomeo (s : SimplexCategoryᵒᵖ) (x : (anSO (OIsimp P I Finset.univ)).obj s) :
    B.bq (B.oiBlockHomeo I s x) = ((oiPtHomeo I s x).1, fun k => (B.e (rI I k)).hom.app s ((oiPtHomeo I s x).2 k)) :=
  rfl

/-- The analytic points of `O_I` are the block product `H_I(ℂ) ×ₖ ∏ₜ Z^{i_t}`, naturally. -/
def oiBlockIso : anSO (OIsimp P I Finset.univ) ≅ B.BP (rI I) (KH (P := P) I) :=
  NatIso.ofComponents (fun s => TopCat.isoOfHomeo (B.oiBlockHomeo I s)) fun {s s'} α => by
    ext x
    change B.bq (B.oiBlockHomeo I s' ((anSO (OIsimp P I Finset.univ)).map α x)) =
      B.bq ((B.BP (rI I) (KH (P := P) I)).map α (B.oiBlockHomeo I s x))
    rw [bq_oiBlockHomeo, bq_map, bq_oiBlockHomeo]
    refine Prod.ext_iff.2 ⟨?_, funext fun k => ?_⟩
    · have h := congrArg (fun p : KH (P := P) I × ∀ k, P.XP (rI I k) s' => p.1) (oiPtHomeo_natural α x)
      exact h
    exact (congrArg (fun z => (B.e (rI I k)).hom.app s' (z.2 k)) (oiPtHomeo_natural α x)).trans
      (ConcreteCategory.congr_hom ((B.e (rI I k)).hom.naturality α) _)

/-- **The realization of `O_I`**: `|O_I(ℂ)^{an}| ≃ₜ H_I(ℂ) ×ₖ ∏ₜ |X^{i_t}|`. -/
def oIReal : StableAdams.SimplicialSpaceRealization.Qk (anSO (OIsimp P I Finset.univ)) ≃ₜ
    kify.{0} (KH (P := P) I × ∀ k, B.Xr (rI I k)) :=
  (kifyHomeomorph (StableAdams.SimplicialSpaceRealization.qIso (B.oiBlockIso I))).trans (B.realProd (rI I) (KH (P := P) I))

variable {I}

/-- On a generator, `oIReal` reads off the actual comparison coordinates and the classes of the actual
singleton coordinates. -/
theorem oIReal_mk (s : SimplexCategory) (x : Pt (P.OIS I (op s) Finset.univ).hom) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    B.oIReal I (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s x t)) =
      WithGeneratedByTopology.equiv.symm ((oiPtHomeo I (op s) x).1,
        fun k => B.mkR s ((oiPtHomeo I (op s) x).2 k) t) := by
  have h0 : kifyHomeomorph (StableAdams.SimplicialSpaceRealization.qIso (B.oiBlockIso I))
      (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s x t)) =
      WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := B.BP (rI I) (KH (P := P) I)) s
        (B.oiBlockHomeo I (op s) x) t) := rfl
  rw [oIReal, Homeomorph.trans_apply, h0]
  erw [realProd_mk]
  congr 2
  funext k
  exact congrArg (fun z => B.mkR s z t) (B.e_inv_hom _ _ _)

end BlockPres

end

end StableAdams.AlgebraicPermutativeCategories
