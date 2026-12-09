module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.RigidSectionSplitting
public import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.RegularAction
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.ExtraDegeneracy
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic `E H` is weakly contractible

For a topological group `Hc`, the nerve space of the regular action `topDiag (topRegAct Hc)` is the topological
coskeletal `E Hc` (`regToEHTopIso`), which has an extra degeneracy (`EHTopExtra`). By the diagonal
extra-degeneracy theorem `weak_diag_of_extraDegeneracy`, its diagonal singular set is weakly contractible
(`wContr_diagSing_reg`), as is the discrete regular-action nerve (`wContr_ptDiag_reg`). Hence every map between
them is a weak equivalence and a chain quasi-isomorphism over every ring (`chainQI_reg_to_diagSing`).
-/

open CategoryTheory CategoryTheory.Limits Opposite Simplicial StableAdams.AlgebraicPermutativeCategories

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

/-! ### Weak contractibility -/

/-- A simplicial set is weakly contractible if its map to the terminal simplicial set is a weak equivalence. -/
def WContr (K : SSet.{0}) : Prop := StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (terminal.from K)

/-- A simplicial set with exactly one simplex in each degree is terminal. -/
def isTerminalOfSubsingleton (Z : SSet.{0}) (hs : ∀ n, Subsingleton (Z.obj n)) (z : ∀ n, Z.obj n) :
    IsTerminal Z :=
  IsTerminal.ofUniqueHom
    (fun _ => { app := fun n => TypeCat.ofHom fun _ => z n
                naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => (hs _).elim _ _ })
    (fun _ _ => NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun _ => (hs n).elim _ _))

lemma wContr_of_weak_to_terminal {K Z : SSet.{0}} (hZ : IsTerminal Z) (e : K ⟶ Z)
    (he : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence e) : WContr K := by
  have h : terminal.from K = e ≫ (hZ.conePointUniqueUpToIso terminalIsTerminal).hom := terminal.hom_ext _ _
  unfold WContr
  rw [h]
  exact he.comp (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _)

lemma wContr_of_iso {K L : SSet.{0}} (e : K ≅ L) (hL : WContr L) : WContr K := by
  have h : terminal.from K = e.hom ≫ terminal.from L := terminal.hom_ext _ _
  unfold WContr
  rw [h]
  exact (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _).comp hL

/-- **Every map between weakly contractible simplicial sets is a weak equivalence.** -/
theorem weak_of_wContr {K L : SSet.{0}} (f : K ⟶ L) (hK : WContr K) (hL : WContr L) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f := by
  refine StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left hL ?_
  have h : f ≫ terminal.from L = terminal.from K := terminal.hom_ext _ _
  rw [h]
  exact hK

/-- **Every map between weakly contractible simplicial sets is a chain quasi-isomorphism.** -/
theorem chainQI_of_wContr (R : Type) [CommRing R] {K L : SSet.{0}} (f : K ⟶ L) (hK : WContr K) (hL : WContr L) :
    StableAdams.ArithmeticFractureSquare.Bar.ChainQI R f :=
  StableAdams.ArithmeticFractureSquare.SimplicialModel.quasiIso_chainComplexMap_of_weakEquivalence f (weak_of_wContr f hK hL) R

/-! ### The topological `E H` -/

section EHTop

variable (Hc : Type) [TopologicalSpace Hc]

/-- **The topological coskeletal `E Hc`**: `s`-simplices `Hc^{s+1}`, operators by precomposition. -/
def EHTop : SimplexCategoryᵒᵖ ⥤ TopCat.{0} where
  obj s := TopCat.of (Fin (s.unop.len + 1) → Hc)
  map α := TopCat.ofHom ⟨fun v => v ∘ α.unop.toOrderHom, by fun_prop⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `E Hc`, augmented to the point. -/
def EHTopAug : SimplicialObject.Augmented TopCat.{0} where
  left := EHTop Hc
  right := TopCat.of PUnit
  hom := { app := fun _ => TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩ }

variable [One Hc]

/-- The extra degeneracy of the topological `E Hc`: prepend the unit. -/
def EHTopExtra : SimplicialObject.Augmented.ExtraDegeneracy (EHTopAug Hc) where
  s' := TopCat.ofHom ⟨fun _ _ => 1, continuous_const⟩
  s n := TopCat.ofHom ⟨fun v => (Matrix.vecCons 1 v : Fin (n + 2) → Hc), continuous_const.finCons continuous_id⟩
  s'_comp_ε := rfl
  s₀_comp_δ₁ := ConcreteCategory.hom_ext _ _ fun v => funext fun j => by
    fin_cases j
    rfl
  s_comp_δ₀ n := ConcreteCategory.hom_ext _ _ fun v => funext fun j => rfl
  s_comp_δ n i := ConcreteCategory.hom_ext _ _ fun v => funext fun j => by
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      change Matrix.vecCons 1 v ((SimplexCategory.δ i.succ).toOrderHom j.succ) =
        Matrix.vecCons 1 (v ∘ (SimplexCategory.δ i).toOrderHom) j.succ
      rw [show (SimplexCategory.δ i.succ).toOrderHom j.succ = ((SimplexCategory.δ i).toOrderHom j).succ from
        Fin.succ_succAbove_succ i j]
      exact Matrix.cons_val_succ _ _ _
  s_comp_σ n i := ConcreteCategory.hom_ext _ _ fun v => funext fun j => by
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      change Matrix.vecCons 1 v ((SimplexCategory.σ i.succ).toOrderHom j.succ) =
        Matrix.vecCons 1 (v ∘ (SimplexCategory.σ i).toOrderHom) j.succ
      rw [show (SimplexCategory.σ i.succ).toOrderHom j.succ = ((SimplexCategory.σ i).toOrderHom j).succ from
        Fin.succ_predAbove_succ i j]
      exact Matrix.cons_val_succ _ _ _

/-- The singular simplicial sets of the augmented topological `E Hc`. -/
abbrev EHSingAug : SimplicialObject.Augmented SSet.{0} :=
  ((SimplicialObject.Augmented.whiskering TopCat.{0} SSet.{0}).obj TopCat.toSSet).obj (EHTopAug Hc)

/-- The singular complex of the point is terminal. -/
def isTerminalSingPt : IsTerminal (TopCat.toSSet.obj (TopCat.of PUnit)) :=
  isTerminalOfSubsingleton _
    (fun _ => ⟨fun _ _ => ULift.ext (ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _)⟩)
    (fun n => constSimplex n PUnit.unit)

/-- **The diagonal singular set of the topological `E Hc` is weakly contractible.** -/
theorem wContr_diagSing_EHTop : WContr (diagSing (EHTop Hc)) :=
  wContr_of_weak_to_terminal isTerminalSingPt _
    (StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.Cyl.weak_diag_of_extraDegeneracy (EHSingAug Hc) ((EHTopExtra Hc).map TopCat.toSSet))

end EHTop

/-! ### The analytic regular-action nerve space is `E Hc` -/

section reg

variable (Hc : Type) [TopologicalSpace Hc] [Group Hc] [IsTopologicalGroup Hc]

/-- The comparison `(h, g₁, …, g_s) ↦ (h, h g₁, h g₁ g₂, …)` as a homeomorphism. -/
def regEHHomeo (s : SimplexCategoryᵒᵖ) : (topDiag (topRegAct Hc)).obj s ≃ₜ (EHTop Hc).obj s where
  toFun p := fun m => (p.1 : Hc) * prefixProd p.2 m
  invFun v := (v 0, fun k => (v k.castSucc)⁻¹ * v k.succ)
  left_inv p := by
    obtain ⟨h, g⟩ := p
    refine Prod.ext (by simp) (funext fun k => ?_)
    change ((h : Hc) * prefixProd g k.castSucc)⁻¹ * ((h : Hc) * prefixProd g k.succ) = g k
    rw [prefixProd_succ, mul_inv_rev, ← mul_assoc, mul_assoc _ _ h, inv_mul_cancel, mul_one, ← mul_assoc,
      inv_mul_cancel, one_mul]
  right_inv v := funext fun m => mul_prefixProd_diff Hc v m
  continuous_toFun := continuous_pi fun m => continuous_fst.mul ((continuous_prefixProd m).comp continuous_snd)
  continuous_invFun := (continuous_apply 0).prodMk
    (continuous_pi fun k => ((continuous_apply k.castSucc).inv).mul (continuous_apply k.succ))

/-- **The analytic regular-action nerve space is the topological `E Hc`.** -/
def regToEHTopIso : topDiag (topRegAct Hc) ≅ EHTop Hc :=
  NatIso.ofComponents (fun s => TopCat.isoOfHomeo (regEHHomeo Hc s)) fun {s t} α =>
    ConcreteCategory.hom_ext _ _ fun p => funext fun m => by
      obtain ⟨h, g⟩ := p
      change ((h : Hc) * prefixProd g (α.unop.toOrderHom 0)) *
          prefixProd (nerveOp (regAct Hc) α.unop (h, g)).2 m = (h : Hc) * prefixProd g (α.unop.toOrderHom m)
      rw [prefixProd_nerveOp, mul_assoc, mul_inv_cancel_left]

/-- **The diagonal singular set of the analytic regular-action nerve space is weakly contractible.** -/
theorem wContr_diagSing_reg : WContr (diagSing (topDiag (topRegAct Hc))) :=
  wContr_of_iso (bisimplicialDiag.mapIso (Functor.isoWhiskerRight (regToEHTopIso Hc) TopCat.toSSet))
    (wContr_diagSing_EHTop Hc)

end reg

/-! ### The discrete regular-action nerve -/

/-- `E H` is weakly contractible. -/
theorem wContr_EH (H : Type) [One H] : WContr (EH H) :=
  wContr_of_weak_to_terminal
    (isTerminalOfSubsingleton _ (fun _ => inferInstanceAs (Subsingleton PUnit)) (fun _ => PUnit.unit)) _
    (StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.Cyl.weak_hom_of_extraDegeneracy (EHAug H) (EHExtra H))

/-- **The discrete regular-action nerve is weakly contractible.** -/
theorem wContr_ptDiag_reg (H : Type) [Group H] : WContr (ptDiag (regData H)) :=
  wContr_of_iso (asIso (regToEH H)) (wContr_EH H)

/-- **Every map from a discrete regular-action nerve to the diagonal singular set of an analytic one is a chain
quasi-isomorphism** over every ring. -/
theorem chainQI_reg_to_diagSing (R : Type) [CommRing R] (H : Type) [Group H] (Hc : Type) [TopologicalSpace Hc]
    [Group Hc] [IsTopologicalGroup Hc] (f : ptDiag (regData H) ⟶ diagSing (topDiag (topRegAct Hc))) :
    StableAdams.ArithmeticFractureSquare.Bar.ChainQI R f :=
  chainQI_of_wContr R f (wContr_ptDiag_reg H) (wContr_diagSing_reg Hc)

end StableAdams.ArithmeticFractureSquare.PointNerve
