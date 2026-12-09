module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Components
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.SingularNerveProductEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The line acts invertibly on `B_sing S⁻¹𝒰` up to homotopy

In localization the objects of `S` act invertibly. Concretely:

* **`trF o`**: translation `(−) ⊗ o` by an object `o` as a continuous internal functor of `S⁻¹𝒰` (it is not
  strict monoidal, so it is not a permutative functor), `a ↦ a ⊗ o`, `f ↦ f ⊗ 1_o`;
* **`trF_comp`**: `trF (1,0) ⋙ trF (0,1) = trF (1,1) = trF (0,1) ⋙ trF (1,0)`;
* **`stabNat : id ⇒ trF (1,1)`**, the continuous natural transformation with components the stabilization arrows
  `a → a ⊗ (1,1)` adding one complementary line (`u1`); naturality is the interchange law `f ⊗ u1`;
* hence (`ContNatTrans.singHomotopy`) **`stabHomotopy`**: a simplicial homotopy
  `B_sing(id) ≃ B_sing(trF (1,1))`. With **`lineHomotopy_left`** and **`lineHomotopy_right`**, translation by the
  line `(1, 0)` is a homotopy equivalence of `B_sing S⁻¹𝒰`, with homotopy inverse translation by `(0, 1)`.
-/

noncomputable section

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

/-- The composite with equal factors (proof irrelevance for the compatibility). -/
theorem sComp_congr' {f f' g g' : SMor} (hf : f = f') (hg : g = g') (h : (f.M, f.N) = (g.m, g.n))
    (h' : (f'.M, f'.N) = (g'.m, g'.n)) : sComp f g h = sComp f' g' h' := by
  subst hf hg; rfl

theorem sId_sComp_sId (o : ℕ × ℕ) : sComp (sId o) (sId o) rfl = sId o := sId_sComp (sId o)

/-- **Translation by an object** as a continuous internal functor. -/
def trF (o : ℕ × ℕ) : ContArrowFunctor sContPermCat.toContArrowCat sContPermCat.toContArrowCat where
  obMap a := ((a : ℕ × ℕ).1 + o.1, (a : ℕ × ℕ).2 + o.2)
  morMap f := sTen f (sId o)
  continuous_obMap := (continuous_of_discreteTopology : Continuous fun a : ℕ × ℕ => (a.1 + o.1, a.2 + o.2))
  continuous_morMap := continuous_sTen.comp (continuous_id.prodMk continuous_const)
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident a := sTen_sId a o
  morMap_comp f g h := by
    have e := sTen_sComp (f : SMor) (g : SMor) (sId o) (sId o) h rfl
    rw [sId_sComp_sId o] at e
    exact e

theorem trF_obMap (o a : ℕ × ℕ) : (trF o).obMap a = (a.1 + o.1, a.2 + o.2) := rfl

theorem trF_comp_10_01 : (trF (1, 0)).comp (trF (0, 1)) = trF (1, 1) := by
  refine ContArrowFunctor.ext' (funext fun a => rfl) (funext fun f => ?_)
  change sTen (sTen (f : SMor) (sId (1, 0))) (sId (0, 1)) = sTen (f : SMor) (sId (1, 1))
  exact (sTen_assoc _ _ _).trans (congrArg (sTen _) (sTen_sId _ _))

theorem trF_comp_01_10 : (trF (0, 1)).comp (trF (1, 0)) = trF (1, 1) := by
  refine ContArrowFunctor.ext' (funext fun a => rfl) (funext fun f => ?_)
  change sTen (sTen (f : SMor) (sId (0, 1))) (sId (1, 0)) = sTen (f : SMor) (sId (1, 1))
  exact (sTen_assoc _ _ _).trans (congrArg (sTen _) (sTen_sId _ _))

/-- The stabilization arrow `a → a ⊗ (1,1)`. -/
def stabOne (a : ℕ × ℕ) : SMor := sTen (sId a) u1

theorem stabOne_natural (f : SMor) :
    sComp f (stabOne (f.M, f.N)) rfl = sComp (stabOne (f.m, f.n)) (sTen f (sId (1, 1))) rfl := by
  have e1 : sComp f (stabOne (f.M, f.N)) rfl = sTen f u1 := by
    calc sComp f (stabOne (f.M, f.N)) rfl
        = sComp (sTen f (sId (0, 0))) (sTen (sId (f.M, f.N)) u1) rfl :=
          sComp_congr' (sTen_sId_zero f).symm rfl _ _
      _ = sTen (sComp f (sId (f.M, f.N)) rfl) (sComp (sId (0, 0)) u1 rfl) :=
          (sTen_sComp f (sId (f.M, f.N)) (sId (0, 0)) u1 rfl rfl).symm
      _ = sTen f u1 := congrArg₂ sTen (sComp_sId f) (sId_sComp u1)
  have e2 : sComp (stabOne (f.m, f.n)) (sTen f (sId (1, 1))) rfl = sTen f u1 := by
    calc sComp (stabOne (f.m, f.n)) (sTen f (sId (1, 1))) rfl
        = sTen (sComp (sId (f.m, f.n)) f rfl) (sComp u1 (sId (1, 1)) rfl) :=
          (sTen_sComp (sId (f.m, f.n)) f u1 (sId (1, 1)) rfl rfl).symm
      _ = sTen f u1 := congrArg₂ sTen (sId_sComp f) (sComp_sId u1)
  rw [e1, e2]

/-- **The stabilization transformation** `id ⇒ (−) ⊗ (1,1)`. -/
def stabNat : ContArrowFunctor.ContNatTrans (ContArrowFunctor.id sContPermCat.toContArrowCat) (trF (1, 1)) where
  app a := stabOne a
  continuous_app := (continuous_of_discreteTopology : Continuous (stabOne : ℕ × ℕ → SMor))
  src_app _ := rfl
  tgt_app _ := rfl
  naturality f := stabOne_natural f

/-- **Stabilization by a complementary line is homotopic to the identity** on `B_sing S⁻¹𝒰`. -/
noncomputable def stabHomotopy :
    SSet.Homotopy (ContArrowFunctor.id sContPermCat.toContArrowCat).singNerveMap (trF (1, 1)).singNerveMap :=
  stabNat.singHomotopy

/-- **`(0,1)` is a left homotopy inverse of the line**:
`B_sing(⊗(1,0)) ≫ B_sing(⊗(0,1)) ≃ 𝟙`. -/
noncomputable def lineHomotopy_left :
    SSet.Homotopy (𝟙 sContPermCat.toContArrowCat.singNerve)
      ((trF (1, 0)).singNerveMap ≫ (trF (0, 1)).singNerveMap) := by
  rw [← ContArrowFunctor.singNerveMap_comp, trF_comp_10_01, ← ContArrowFunctor.singNerveMap_id]
  exact stabHomotopy

/-- **`(0,1)` is a right homotopy inverse of the line**:
`B_sing(⊗(0,1)) ≫ B_sing(⊗(1,0)) ≃ 𝟙`. -/
noncomputable def lineHomotopy_right :
    SSet.Homotopy (𝟙 sContPermCat.toContArrowCat.singNerve)
      ((trF (0, 1)).singNerveMap ≫ (trF (1, 0)).singNerveMap) := by
  rw [← ContArrowFunctor.singNerveMap_comp, trF_comp_01_10, ← ContArrowFunctor.singNerveMap_id]
  exact stabHomotopy

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
