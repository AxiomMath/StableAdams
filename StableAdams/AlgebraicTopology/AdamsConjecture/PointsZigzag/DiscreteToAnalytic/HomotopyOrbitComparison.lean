module

public import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.TopologicalRegularAction
public import StableAdams.AlgebraicTopology.BarConstruction.SemidirectProduct.TopologicalHomotopyOrbit
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Column comparisons of group actions: transport and the free orbit

For a discrete group `H_d`, a topological group `H`, an `H_d`-set `Y_d`, a continuous `H`-space `Y`
and a coordinate functor `Φ = (f, ψ)`, `colG Φ : (Y_d)_{hH_d} → diag Sing Y_{hH}` is the nerve map
followed by constant singular simplices. It is invariant under equivariant bijections and
equivariant homeomorphisms (`chainQI_colG_transport`); for the free orbit `H ⟲ H`, `x · t = t⁻¹ x`,
both sides are weakly contractible, so it is a chain quasi-isomorphism over every ring
(`chainQI_colG_free`). `trivRA` is the trivial action on the point.
-/

open CategoryTheory Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.Bar

noncomputable section

set_option linter.unusedSectionVars false

set_option maxHeartbeats 4000000

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {Hd H : Type} [Group Hd] [TopologicalSpace H] [Group H] [IsTopologicalGroup H]

/-- **The column comparison of a coordinate functor** `(Y_d)_{hH_d} → diag Sing Y_{hH}`. -/
def colG {Yd Y : Type} [TopologicalSpace Y] (Bd : RightActData Yd Hd) (B : RightActData Y H)
    (hB : Continuous fun p : Y × H => B.act p.1 p.2) (Φ : CoordFunctor Bd B) :
    ptNerve Bd ⟶ diagSing (topDiag (orbAct B hB)) :=
  ptNerveHom Φ ≫ csA (orbAct B hB)

/-! ### Transport along equivariant isomorphisms -/

section transport

variable {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] {B : RightActData Y H} {B' : RightActData Y' H}
  (hB : Continuous fun p : Y × H => B.act p.1 p.2) (hB' : Continuous fun p : Y' × H => B'.act p.1 p.2)
  (e : Y ≃ₜ Y') (he : ∀ y g, e (B.act y g) = B'.act (e y) g)

include he in
lemma he_symm (y : Y') (g : H) : e.symm (B'.act y g) = B.act (e.symm y) g := by
  apply e.injective
  rw [Homeomorph.apply_symm_apply, he, Homeomorph.apply_symm_apply]

/-- The continuous coordinate functor of an equivariant homeomorphism. -/
def homeoCoord : TopSimpCoord (orbAct B hB) (orbAct B' hB') where
  Ψ :=
    { Φ := fun _ => CoordFunctor.ofEquivariant e (MonoidHom.id H) he
      F_natural := fun _ _ => rfl
      L_natural := fun _ _ _ => rfl }
  contF _ := e.continuous
  contL _ := continuous_snd

/-- **An equivariant homeomorphism induces an isomorphism of action nerve spaces.** -/
def topIsoOf : topDiag (orbAct B hB) ≅ topDiag (orbAct B' hB') where
  hom := (homeoCoord hB hB' e he).topDiagHom
  inv := (homeoCoord hB' hB e.symm (he_symm e he)).topDiagHom
  hom_inv_id := by
    refine NatTrans.ext (funext fun s => ConcreteCategory.hom_ext _ _ fun p => ?_)
    exact Prod.ext (e.symm_apply_apply p.1) rfl
  inv_hom_id := by
    refine NatTrans.ext (funext fun s => ConcreteCategory.hom_ext _ _ fun p => ?_)
    exact Prod.ext (e.apply_symm_apply p.1) rfl

variable {Yd Yd' : Type} {Bd : RightActData Yd Hd} {Bd' : RightActData Yd' Hd}
  (ed : Yd ≃ Yd') (hed : ∀ y g, ed (Bd.act y g) = Bd'.act (ed y) g)

/-- The coordinate functor of an equivariant bijection. -/
def equivCoord : CoordFunctor Bd Bd' := CoordFunctor.ofEquivariant ed (MonoidHom.id Hd) hed

instance isIso_equivCoord : IsIso (ptNerveHom (equivCoord ed hed)) := by
  have : ∀ s, IsIso ((ptNerveHom (equivCoord ed hed)).app s) := fun s => by
    rw [isIso_iff_bijective]
    refine ⟨fun p p' h => ?_, fun q => ⟨(ed.symm q.1, q.2), ?_⟩⟩
    · have h2 := congrArg Prod.snd h
      exact Prod.ext (ed.injective (congrArg Prod.fst h)) h2
    · exact Prod.ext (ed.apply_symm_apply q.1) rfl
  exact NatIso.isIso_of_isIso_app _

variable (R : Type) [CommRing R]

include he hed in
/-- **Transport of column comparisons along equivariant isomorphisms.** -/
theorem chainQI_colG_transport (Φ : CoordFunctor Bd B) (Φ' : CoordFunctor Bd' B')
    (hF : ∀ y, e (Φ.F y) = Φ'.F (ed y)) (hL : ∀ y g, Φ.L y g = Φ'.L (ed y) g)
    (h : ChainQI R (colG Bd' B' hB' Φ')) : ChainQI R (colG Bd B hB Φ) := by
  have sq : colG Bd B hB Φ ≫ diagSingMap (topIsoOf hB hB' e he).hom =
      ptNerveHom (equivCoord ed hed) ≫ colG Bd' B' hB' Φ' :=
    NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun p => by
      apply (TopCat.toSSetObjEquiv _ n).injective
      ext t : 1
      refine Prod.ext (hF p.1) (funext fun k => ?_)
      change Φ.L (Bd.act p.1 (prefixProd p.2 k.castSucc)) (p.2 k) =
        Φ'.L (Bd'.act (ed p.1) (prefixProd p.2 k.castSucc)) (p.2 k)
      rw [hL, hed])
  have e2 : colG Bd B hB Φ =
      (ptNerveHom (equivCoord ed hed) ≫ colG Bd' B' hB' Φ') ≫ diagSingMap (topIsoOf hB hB' e he).inv := by
    rw [← sq, Category.assoc, ← Functor.map_comp, ← Functor.whiskerRight_comp, Iso.hom_inv_id,
      Functor.whiskerRight_id', bisimplicialDiag.map_id, Category.comp_id]
  rw [e2]
  exact chainQI_comp R (chainQI_comp R (chainQI_of_isIso R _) h) (chainQI_of_isIso R _)

end transport

/-! ### The point -/

/-- The trivial action on the point. -/
def trivRA (G : Type) [Group G] : RightActData PUnit G where
  act x _ := x
  act_one _ := rfl
  act_mul _ _ _ := rfl

/-! ### The free orbit -/

/-- The free action `x · t = t⁻¹ x` of a group on itself. -/
def freeRA (G : Type) [Group G] : RightActData G G where
  act x t := t⁻¹ * x
  act_one x := by rw [inv_one, one_mul]
  act_mul x s t := by rw [mul_inv_rev, mul_assoc]

lemma continuous_freeRA : Continuous fun p : H × H => (freeRA H).act p.1 p.2 :=
  continuous_snd.inv.mul continuous_fst

/-- The inversion, from the free action to the regular action. -/
def invCoord (G : Type) [Group G] : CoordFunctor (freeRA G) (regAct G) :=
  CoordFunctor.ofEquivariant (fun x => x⁻¹) (MonoidHom.id G) fun x t => by
    change (t⁻¹ * x)⁻¹ = x⁻¹ * t
    rw [mul_inv_rev, inv_inv]

theorem wContr_ptNerve_free (G : Type) [Group G] : WContr (ptNerve (freeRA G)) := by
  have : IsIso (ptNerveHom (invCoord G)) := by
    have : ∀ s, IsIso ((ptNerveHom (invCoord G)).app s) := fun s => by
      rw [isIso_iff_bijective]
      refine ⟨fun p p' h => ?_, fun q => ⟨(q.1⁻¹, q.2), ?_⟩⟩
      · have h2 := congrArg Prod.snd h
        exact Prod.ext (inv_injective (congrArg Prod.fst h)) h2
      · exact Prod.ext (inv_inv q.1) rfl
    exact NatIso.isIso_of_isIso_app _
  exact wContr_of_iso (asIso (ptNerveHom (invCoord G))) (wContr_ptDiag_reg G)

theorem wContr_diagSing_free : WContr (diagSing (topDiag (orbAct (freeRA H) continuous_freeRA))) := by
  have he : ∀ (y g : H), (Homeomorph.inv H) ((freeRA H).act y g) = (regAct H).act ((Homeomorph.inv H) y) g :=
    fun y g => by
      change (g⁻¹ * y)⁻¹ = y⁻¹ * g
      rw [mul_inv_rev, inv_inv]
  exact wContr_of_iso (bisimplicialDiag.mapIso (Functor.isoWhiskerRight
    (topIsoOf continuous_freeRA (continuous_fst.mul continuous_snd) (Homeomorph.inv H) he) TopCat.toSSet))
    (wContr_diagSing_reg H)

/-- **The free orbit**: every column comparison of free orbits is a chain quasi-isomorphism. -/
theorem chainQI_colG_free (R : Type) [CommRing R] (Φ : CoordFunctor (freeRA Hd) (freeRA H)) :
    ChainQI R (colG (freeRA Hd) (freeRA H) continuous_freeRA Φ) :=
  chainQI_of_wContr R _ (wContr_ptNerve_free Hd) wContr_diagSing_free

end StableAdams.ArithmeticFractureSquare.PointNerve
