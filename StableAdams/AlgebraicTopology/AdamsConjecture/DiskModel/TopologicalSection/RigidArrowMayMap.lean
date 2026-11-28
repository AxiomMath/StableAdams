module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.RealizedMayModel
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.RaisingLoweringMap
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.RigidRetractionMayMap
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.RaisingLoweringSquare
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.EtaleHomotopyType AnalyticMiddle StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
  StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset

/-!
# The realized May comparison is natural for every rigid arrow

* `glRaise`, `glLower`: the realized rigid inclusion and lowering functors on the rigid May action of `(𝒟, GL)`;
* `topGLMayIso_inv_raise`, **`glMayToTop_raise`**, **`glMayToGU_raise`**: the inclusion analogues of the lowering
  squares (from `topGLMayIso_raise_sq`);
* `rigid_factor`: every rigid arrow is `retr` onto its support followed by `incl`;
* `mayMapU`, **`glMayToGU_map`**: at a positive grade, `glMayToGU` intertwines the actual map
  `GU(WtopGL).map f` with the realized `lower ≫ raise`, for every rigid arrow `f`.
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

variable {n : ℕ} (I : Vec n)

/-- The realized rigid inclusion functor on the rigid May action of `(𝒟, GL)`. -/
abbrev glRaise {S T : RS n} (h : S.carrier ⊆ T.carrier) :=
  realRaise dglBlock dglGroupConds (vecI I) (fun _ _ => realizedDGL_vui _) realizedDGL_pointedLabels
    (whY_realizedDGL n _) (whM_realizedDGL n _) (nz_mono h)

/-- The realized lowering functor `S → T`. -/
abbrev glLower {S T : RS n} (_h : T.carrier ⊆ S.carrier) :=
  realLower dglBlock dglGroupConds (vecI I) (fun _ _ => realizedDGL_vui _) realizedDGL_pointedLabels
    (whY_realizedDGL n _) (whM_realizedDGL n _) (nz T.carrier) (nz S.carrier)

theorem topGLMayIso_inv_raise {S T : RS n} (h : S.carrier ⊆ T.carrier) :
    (topGLMayIso n I S).inv ≫ (WtopGL n I).map (incl h) =
      TopCat.toSSet.map (TopCat.ofHom (raiseΦ I h)) ≫ (topGLMayIso n I T).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact topGLMayIso_raise_sq I h

/-- **The realized May map into the topological `GL(𝒟)` section is natural for rigid inclusions.** -/
theorem glMayToTop_raise {S T : RS n} (h : S.carrier ⊆ T.carrier) :
    glMayToTop n I S ≫ (WtopGL n I).map (incl h) =
      diag.map (StableAdams.SimplicialSpaceRealization.singMap (glRaise I h).nerveMap) ≫ glMayToTop n I T := by
  unfold glMayToTop
  rw [Category.assoc, topGLMayIso_inv_raise, ← Category.assoc, ← Category.assoc, mayLeg_natural]
  rfl

/-- **`glMayToGU` is natural for rigid inclusions**, at a positive grade. -/
theorem glMayToGU_raise (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) {S T : RS n} (h : S.carrier ⊆ T.carrier) :
    glMayToGU S hc ≫ (GU (WtopGL n I) (I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))).map (incl h) =
      SSet.uliftFunctor.{1, 0}.map (diag.map (StableAdams.SimplicialSpaceRealization.singMap (glRaise I h).nerveMap)) ≫
        glMayToGU T hc := by
  have hn := (collapseNatIso hc).inv.naturality (SSet.uliftFunctor.{1, 0}.map ((WtopGL n I).map (incl h)))
  unfold glMayToGU
  change (_ ≫ (collapseNatIso hc).inv.app _) ≫ (collapseF _).map (SSet.uliftFunctor.{1, 0}.map
    ((WtopGL n I).map (incl h))) = _ ≫ _ ≫ (collapseNatIso hc).inv.app _
  rw [Category.assoc, ← hn, Functor.id_map, ← Category.assoc, ← Functor.map_comp, glMayToTop_raise,
    Functor.map_comp, Category.assoc]

/-- **Every rigid arrow factors** as the retraction onto its support followed by the inclusion of the support. -/
theorem rigid_factor {S T : RS n} (f : S ⟶ T) :
    f = (retr f.le_src : S ⟶ ⟨f.supp, f.base_mem⟩) ≫ (incl f.le_tgt : (⟨f.supp, f.base_mem⟩ : RS n) ⟶ T) := by
  apply Hom.ext
  change f.supp = f.supp ∩ f.supp
  exact (Finset.inter_self _).symm

/-- The realized May map of a rigid arrow (lower to the support, then raise). -/
abbrev mayMapU {S T : RS n} (f : S ⟶ T) : glMayU (I := I) S ⟶ glMayU (I := I) T :=
  SSet.uliftFunctor.{1, 0}.map (diag.map (StableAdams.SimplicialSpaceRealization.singMap
    (glLower I (S := S) (T := ⟨f.supp, f.base_mem⟩) f.le_src).nerveMap)) ≫
  SSet.uliftFunctor.{1, 0}.map (diag.map (StableAdams.SimplicialSpaceRealization.singMap
    (glRaise I (S := ⟨f.supp, f.base_mem⟩) (T := T) f.le_tgt).nerveMap))

/-- **`glMayToGU` is natural for every rigid arrow** at a positive grade. -/
theorem glMayToGU_map (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) {S T : RS n} (f : S ⟶ T) :
    glMayToGU S hc ≫ (GU (WtopGL n I) (I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))).map f =
      mayMapU I f ≫ glMayToGU T hc := by
  conv_lhs => rw [rigid_factor f, Functor.map_comp, ← Category.assoc, glMayToGU_lower I hc f.le_src,
    Category.assoc, glMayToGU_raise I hc f.le_tgt, ← Category.assoc]

end StableAdams.ArithmeticFractureSquare.ModP.Et
