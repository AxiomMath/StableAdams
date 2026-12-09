module

public import StableAdams.AlgebraicTopology.BarConstruction.SemidirectProduct.TopologicalHomotopyOrbit
public import StableAdams.AlgebraicTopology.BarConstruction.SemidirectProduct.BarComparison
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.NerveColumns
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The semidirect homotopy-orbit comparison

For a discrete group `T_d`, a topological group `T`, a discrete group `K` acting on both, an equivariant
homomorphism `ψ : T_d → T`, a `T_d ⋊ K`-set `Y_d`, a continuous `T ⋊ K`-space `Y` and an equivariant map
`f : Y_d → Y` (for `ψ ⋊ id`), the comparison `colX : (Y_d)_{h(T_d ⋊ K)} → diag Sing Y_{h(T ⋊ K)}` (the nerve map of
`(f, ψ ⋊ id)` followed by constant singular simplices) is an `R`-chain quasi-isomorphism as soon as the
`T`-level comparison `colT : (Y_d)_{hT_d} → diag Sing Y_{hT}` is (`chainQI_colX`): both sides are `K`-homotopy
orbits (`semiFwdX`, `semiSingFwdX`) and the middle map is the homotopy-orbit map of the `K`-equivariant `colT`
(`chainQI_ptDiagHom_of_objects`).
-/

open CategoryTheory Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.Bar

noncomputable section

set_option linter.unusedSectionVars false

set_option maxHeartbeats 4000000

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {Td T K : Type} [TopologicalSpace Td] [DiscreteTopology Td] [Group Td] [TopologicalSpace T] [Group T]
  [IsTopologicalGroup T] [Group K] [TopologicalSpace K] [DiscreteTopology K]
  {φd : K →* MulAut Td} {φ : K →* MulAut T} [Fact (∀ k, Continuous (φ k))]
  (ψ : Td →* T) (hψ : ∀ k t, ψ (φd k t) = φ k (ψ t))
  {Yd : Type} (Bd : RightActData Yd (Td ⋊[φd] K))
  {Y : Type} [TopologicalSpace Y] (B : RightActData Y (TSemi φ)) (hB : Continuous fun p : Y × TSemi φ => B.act p.1 p.2)
  (f : Yd → Y) (hf : ∀ y n, f (Bd.act y n) = B.act (f y) (semiMapHom ψ hψ n))

include hf

lemma hf_inl (y : Yd) (t : Td) : f ((resT φd Bd).act y t) = (resT φ B).act (f y) (ψ t) := by
  change f (Bd.act y _) = B.act (f y) _
  rw [hf]
  congr 1

lemma hf_inr (y : Yd) (σ : K) :
    f (Bd.act y (SemidirectProduct.inr σ)) = B.act (f y) (SemidirectProduct.inr σ) := by
  rw [hf]
  congr 1
  exact SemidirectProduct.ext (map_one ψ) rfl

/-- The `T`-level coordinate functor `(f, ψ)`. -/
def coordT : CoordFunctor (resT φd Bd) (resT φ B) :=
  CoordFunctor.ofEquivariant f ψ (fun y t => hf_inl ψ hψ Bd B f hf y t)

/-- The full coordinate functor `(f, ψ ⋊ id)`. -/
def coordN : CoordFunctor Bd B :=
  CoordFunctor.ofEquivariant f (semiMapHom ψ hψ) hf

omit hf in
include hB in
/-- **The `T`-level column comparison** `(Y_d)_{hT_d} → diag Sing Y_{hT}`. -/
def colT (Φ : CoordFunctor (resT φd Bd) (resT φ B)) : ptNerve (resT φd Bd) ⟶ diagSing (topDiag (actT φ B hB)) :=
  ptNerveHom Φ ≫ csA (actT φ B hB)

include hB

/-- **The column comparison** `(Y_d)_{h(T_d ⋊ K)} → diag Sing Y_{h(T ⋊ K)}`. -/
def colX : ptNerve Bd ⟶ diagSing (topDiag (orbAct B hB)) :=
  ptNerveHom (coordN ψ hψ Bd B f hf) ≫ csA (orbAct B hB)

/-- The homotopy-orbit coordinate functor of `colT`. -/
def semiMidX : SimpCoord (semiActX φd Bd) (semiSingActX φ B hB) where
  Φ n :=
    { F := fun x => (colT Bd B hB (coordT ψ hψ Bd B f hf)).app n x
      L := fun _ σ => σ
      tgt := fun x σ => by
        apply (TopCat.toSSetObjEquiv _ n).injective
        ext t : 1
        refine Prod.ext ?_ (funext fun k => ?_)
        · exact hf_inr ψ hψ Bd B f hf x.1 σ
        · change ψ (φd σ⁻¹ (x.2 k)) = φ σ⁻¹ (ψ (x.2 k))
          exact hψ _ _
      one := fun _ => rfl
      mul := fun _ _ _ => rfl }
  F_natural α x := (ConcreteCategory.congr_hom ((colT Bd B hB (coordT ψ hψ Bd B f hf)).naturality α) x).symm
  L_natural _ _ _ := rfl

/-- **The semidirect homotopy-orbit comparison square.** -/
theorem semiX_square :
    semiFwdX φd Bd ≫ (semiMidX ψ hψ Bd B hB f hf).ptDiagHom = colX ψ hψ Bd B hB f hf ≫ semiSingFwdX φ B hB :=
  NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun p => by
    refine Prod.ext ?_ rfl
    apply (TopCat.toSSetObjEquiv _ n).injective
    ext t : 1
    refine Prod.ext rfl (funext fun k => ?_)
    exact hψ (prefixProd (rts p.2) k.castSucc) (p.2 k).left)

variable (R : Type) [CommRing R]

/-- **The semidirect column comparison**: if the `T`-level comparison is an `R`-chain quasi-isomorphism, so is
the comparison of `T ⋊ K`-homotopy orbits. -/
theorem chainQI_colX (h : ChainQI R (colT Bd B hB (coordT ψ hψ Bd B f hf))) :
    ChainQI R (colX ψ hψ Bd B hB f hf) := by
  have hm : ChainQI R (semiMidX ψ hψ Bd B hB f hf).ptDiagHom :=
    chainQI_ptDiagHom_of_objects R (semiMidX ψ hψ Bd B hB f hf) (MonoidHom.id K) Function.bijective_id
      (fun _ _ _ => rfl) h
  have e : colX ψ hψ Bd B hB f hf =
      (semiFwdX φd Bd ≫ (semiMidX ψ hψ Bd B hB f hf).ptDiagHom) ≫ inv (semiSingFwdX φ B hB) :=
    (IsIso.eq_comp_inv (semiSingFwdX φ B hB)).2 (semiX_square ψ hψ Bd B hB f hf).symm
  rw [e]
  exact chainQI_comp R (chainQI_comp R (chainQI_of_isIso R (semiFwdX φd Bd)) hm) (chainQI_of_isIso R _)

end StableAdams.ArithmeticFractureSquare.PointNerve
