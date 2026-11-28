module

public import StableAdams.AlgebraicTopology.BarConstruction.SemidirectProduct.SingularBar
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.TorusBarProduct
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.NerveColumns
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The semidirect bar comparison

For a discrete group `T_d`, a topological group `T`, a discrete group `K` acting on both (`φd`, `φ`, continuous
automorphisms) and an equivariant continuous homomorphism `ψ : T_d → T`, the bar comparison of
`ψ ⋊ id : T_d ⋊ K → T ⋊ K` is an `R`-chain quasi-isomorphism as soon as that of `ψ` is (`chainQI_barCmp_semi`):
`B(T_d ⋊ K) ≅ B(K ⟲ B T_d)` (`semiFwd`), `diag Sing B(T ⋊ K) ≅ B(K ⟲ diag Sing B T)` (`semiSingFwd`), and the
middle map is the homotopy-orbit map of the `K`-equivariant `barCmp ψ` (`chainQI_ptDiagHom_of_objects`).
-/

open CategoryTheory Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.Bar

noncomputable section

set_option linter.unusedSectionVars false

set_option maxHeartbeats 4000000

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {Td T K : Type} [TopologicalSpace Td] [DiscreteTopology Td] [Group Td] [TopologicalSpace T] [Group T]
  [IsTopologicalGroup T] [Group K] [TopologicalSpace K] [DiscreteTopology K]
  (φd : K →* MulAut Td) (φ : K →* MulAut T) [Fact (∀ k, Continuous (φ k))]

instance factDiscrete : Fact (∀ k, Continuous (φd k)) := ⟨fun _ => continuous_of_discreteTopology⟩

instance : DiscreteTopology (TSemi φd) :=
  Topology.IsEmbedding.discreteTopology (f := tsCoord φd)
    ⟨⟨rfl⟩, fun _ _ h => SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h)⟩

variable {φd φ} (ψ : Td →* T) (hψc : Continuous ψ) (hψ : ∀ k t, ψ (φd k t) = φ k (ψ t))

/-- `ψ ⋊ id`. -/
def semiMapHom : TSemi φd →* TSemi φ :=
  SemidirectProduct.map ψ (MonoidHom.id K) fun k => MonoidHom.ext fun t => hψ k t

/-- `barCmp ψ` with the domain `B T_d = ptDiag (trivData T_d)`. -/
def barCmpD : ptDiag (trivData Td) ⟶ diagSing (topDiag (trivTopAct T)) where
  app n := TypeCat.ofHom fun x =>
    (TopCat.toSSetObjEquiv _ n).symm (ContinuousMap.const _ (PUnit.unit, fun k => ψ (x.2 k)))
  naturality {s s'} α := by
    ext x : 3
    apply (TopCat.toSSetObjEquiv _ s').injective
    ext t : 1
    refine Prod.ext rfl (funext fun k => ?_)
    change ψ ((prefixProd x.2 (α.unop.toOrderHom k.castSucc))⁻¹ * prefixProd x.2 (α.unop.toOrderHom k.succ)) =
      (prefixProd (fun j => ψ (x.2 j)) (α.unop.toOrderHom k.castSucc))⁻¹ *
        prefixProd (fun j => ψ (x.2 j)) (α.unop.toOrderHom k.succ)
    rw [map_mul, map_inv, prefixProd_map, prefixProd_map]

lemma barCmpD_eq : barCmpD ψ = barCmp ψ hψc := rfl

lemma barCmpD_natural_apply {s t : SimplexCategoryᵒᵖ} (α : s ⟶ t) (x : (ptDiag (trivData Td)).obj s) :
    (diagSing (topDiag (trivTopAct T))).map α ((barCmpD ψ).app s x) = (barCmpD ψ).app t ((ptDiag (trivData Td)).map α x) := by
  apply (TopCat.toSSetObjEquiv _ t).injective
  ext τ : 1
  refine Prod.ext rfl (funext fun k => ?_)
  change (prefixProd (fun j => ψ (x.2 j)) (α.unop.toOrderHom k.castSucc))⁻¹ *
      prefixProd (fun j => ψ (x.2 j)) (α.unop.toOrderHom k.succ) =
    ψ ((prefixProd x.2 (α.unop.toOrderHom k.castSucc))⁻¹ * prefixProd x.2 (α.unop.toOrderHom k.succ))
  rw [map_mul, map_inv, prefixProd_map, prefixProd_map]

/-- The homotopy-orbit coordinate functor of `barCmp ψ`. -/
def semiMid : SimpCoord (semiAct φd) (semiSingAct φ) where
  Φ n :=
    { F := fun x => (barCmpD ψ).app n x
      L := fun _ σ => σ
      tgt := fun x σ => by
        apply (TopCat.toSSetObjEquiv _ n).injective
        ext t : 1
        refine Prod.ext rfl (funext fun k => ?_)
        change ψ (φd σ⁻¹ (x.2 k)) = φ σ⁻¹ (ψ (x.2 k))
        exact hψ _ _
      one := fun _ => rfl
      mul := fun _ _ _ => rfl }
  F_natural α x := barCmpD_natural_apply ψ α x
  L_natural _ _ _ := rfl

/-- **The semidirect comparison square.** -/
theorem semi_square :
    semiFwd φd ≫ (semiMid ψ hψ).ptDiagHom =
      barCmp (semiMapHom ψ hψ) continuous_of_discreteTopology ≫ semiSingFwd φ :=
  NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun p => by
    refine Prod.ext ?_ rfl
    apply (TopCat.toSSetObjEquiv _ n).injective
    ext t : 1
    refine Prod.ext rfl (funext fun k => ?_)
    exact hψ (prefixProd (rts p.2) k.castSucc) (p.2 k).left)

variable (R : Type) [CommRing R]

/-- **The semidirect bar comparison**: if `barCmp ψ` is an `R`-chain quasi-isomorphism, so is
`barCmp (ψ ⋊ id)`. -/
theorem chainQI_barCmp_semi (h : ChainQI R (barCmp ψ hψc)) :
    ChainQI R (barCmp (semiMapHom ψ hψ) continuous_of_discreteTopology) := by
  have hm : ChainQI R (semiMid ψ hψ).ptDiagHom :=
    chainQI_ptDiagHom_of_objects R (semiMid ψ hψ) (MonoidHom.id K) Function.bijective_id
      (fun _ _ _ => rfl) (by rw [show SimpCoord.objMap (semiMid ψ hψ) = barCmpD ψ from rfl, barCmpD_eq]; exact h)
  have e : barCmp (semiMapHom ψ hψ) continuous_of_discreteTopology =
      (semiFwd φd ≫ (semiMid ψ hψ).ptDiagHom) ≫ inv (semiSingFwd φ) :=
    (IsIso.eq_comp_inv (semiSingFwd φ)).2 (semi_square ψ hψ).symm
  rw [e]
  have : IsIso (semiFwd φd) := isIso_semiFwd φd
  exact chainQI_comp R (chainQI_comp R (chainQI_of_isIso R (semiFwd φd)) hm) (chainQI_of_isIso R _)

end StableAdams.ArithmeticFractureSquare.PointNerve
