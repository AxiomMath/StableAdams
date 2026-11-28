module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.ChartedTuple
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.FunctorialityCriterion
import Mathlib.Tactic.TypeStar
import StableAdams.CategoryTheory.Grothendieck.FiberInclusionSquare
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

def nativeMayChartedObjAt {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌) : labelledSpectrumTotal :=
  ⟨mayOperatorBarFirstTag X s, nativeMayChartedTuple X s⟩

def nativeMayChartedArrowAt {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌) :
    nativeMayChartedObjAt X s ⟶ nativeMayChartedObjAt X ((mayOperatorBar X).map θ.op s) :=
  ⟨mayOperatorBarSkip X s (θ.toOrderHom 0), nativeMayChartedRetag X θ s⟩

def nativeMayGrothChart {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌) :
    mayOperatorBarGrothObjAt X s ≅ nativeMayChartedObjAt X s :=
  (Grothendieck.ι (pushCat.{0, 1} CofSp) (mayOperatorBarFirstTag X s)).mapIso (nativeMayTupleChartIso X s)

set_option maxHeartbeats 550000 in
theorem nativeMayGrothChart_square {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌) :
    mayOperatorBarGrothArrowAt X θ s ≫ (nativeMayGrothChart X ((mayOperatorBar X).map θ.op s)).hom =
      (nativeMayGrothChart X s).hom ≫ nativeMayChartedArrowAt X θ s := by
  exact groth_chart_square (pushCat.{0, 1} CofSp) (mayOperatorBarSkip X s (θ.toOrderHom 0))
    (nativeMayTupleChart X s) (nativeMayTupleChart X ((mayOperatorBar X).map θ.op s))
    (mayOperatorBarRetaggedArrow X θ s) (nativeMayChartedRetag X θ s)
    (nativeMayChartedRetag_square X θ s)

private theorem comp_from_iso_square {C : Type*} [Category C]
    {A B D A' B' D' : C} (iA : A ≅ A') (iB : B ≅ B') (iD : D ≅ D')
    (f : A ⟶ B) (g : B ⟶ D) (h : A ⟶ D)
    (f' : A' ⟶ B') (g' : B' ⟶ D') (h' : A' ⟶ D')
    (hf : f ≫ iB.hom = iA.hom ≫ f') (hg : g ≫ iD.hom = iB.hom ≫ g')
    (hh : h ≫ iD.hom = iA.hom ≫ h') (hc : h' = f' ≫ g') : h = f ≫ g := by
  apply (cancel_mono iD.hom).mp
  rw [hh, hc, ← Category.assoc iA.hom, ← hf, Category.assoc, ← hg, Category.assoc]

set_option maxHeartbeats 550000 in
theorem nativeMayOperatorComp_of_charted
    (h : ∀ {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (α : ⦋t⦌ ⟶ ⦋r⦌) (s : (mayOperatorBar X) _⦋q⦌),
      ∃ e, nativeMayChartedArrowAt X (α ≫ θ) s =
        nativeMayChartedArrowAt X θ s ≫ nativeMayChartedArrowAt X α ((mayOperatorBar X).map θ.op s) ≫ eqToHom e) :
    NativeMayOperatorComp X := by
  intro q r t θ α s
  let s₁ := (mayOperatorBar X).map θ.op s
  let s₂ := (mayOperatorBar X).map α.op s₁
  let s₃ := (mayOperatorBar X).map (α ≫ θ).op s
  have hs : s₂ = s₃ := by
    dsimp only [s₂, s₃, s₁]
    rw [op_comp, Functor.map_comp]
    rfl
  let e := congrArg (mayOperatorBarGrothObjAt X (q := t)) hs
  let e' := congrArg (nativeMayChartedObjAt X (q := t)) hs
  obtain ⟨_, hc⟩ := h θ α s
  have hr (x y : (mayOperatorBar X) _⦋t⦌) (p : x = y) :
      eqToHom (congrArg (mayOperatorBarGrothObjAt X (q := t)) p) ≫ (nativeMayGrothChart X y).hom =
        (nativeMayGrothChart X x).hom ≫ eqToHom (congrArg (nativeMayChartedObjAt X (q := t)) p) := by
    subst y
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hb : (mayOperatorBarGrothArrowAt X α s₁ ≫ eqToHom e) ≫ (nativeMayGrothChart X s₃).hom =
      (nativeMayGrothChart X s₁).hom ≫ (nativeMayChartedArrowAt X α s₁ ≫ eqToHom e') := by
    rw [Category.assoc, hr s₂ s₃ hs, ← Category.assoc (mayOperatorBarGrothArrowAt X α s₁),
      nativeMayGrothChart_square, Category.assoc]
  refine ⟨e, comp_from_iso_square (nativeMayGrothChart X s) (nativeMayGrothChart X s₁)
    (nativeMayGrothChart X s₃) _ _ _ _ _ _ (nativeMayGrothChart_square X θ s) hb
    (nativeMayGrothChart_square X (α ≫ θ) s) hc⟩

end StableAdams.EvenPicardSpectrum.MayRectification
