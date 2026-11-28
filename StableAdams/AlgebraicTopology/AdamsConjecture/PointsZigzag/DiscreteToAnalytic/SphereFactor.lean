module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.HomotopyOrbitBinarySum
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.SphereModel
public import StableAdams.AlgebraicTopology.BarConstruction.SemidirectProduct.HomotopyOrbitComparison
public import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.SpaceColumns
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.HomotopyOrbitSigmaPi
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.TorusBar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The model sphere factor is a mod-`p` chain quasi-isomorphism

For `p ≠ q`, the model-level sphere factor map `sphModelMap m E` (Teichmüller map of the
`N_{m+1}(F̄_q)`-sphere model into the analytic `N_{m+1}(ℂ)`-sphere model, then constant singular simplices) is a
mod-`p` chain quasi-isomorphism (`chainQI_sphModelMap`), hence so is the rank-`(m+1)` sphere factor
`sphFactorMap E (m+1)` (`chainQI_sphFactorMap_succ'`).

Proof: columnwise in the space direction (`chainQI_of_spaceColumns`). At space degree `x`, the
column is the homotopy-orbit comparison of `N_{m+1} = T ⋊ Σ_{m+1}` acting on the model points; by
`chainQI_colX` it suffices to treat the torus `T = G^{m+1}`. On
`Pow G (m+1) x = pt ⊔ ∏_k (pt ⊔ TeichFrob.Mixed x × G)` the torus acts trivially on the basepoint
summand and coordinatewise on the product, by translation of the label on `TeichFrob.Mixed x × G`
(`nPow_inl_inv`, `powRA`). The basepoint summand is the torus bar comparison
(`chainQI_teichBar_pow`), each coordinate is a sum of a rank-one bar comparison (`chainQI_teichBar`)
and discretely many free orbits (`chainQI_colG_free`).
-/

open CategoryTheory Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.Bar StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section

set_option linter.unusedSectionVars false

set_option maxHeartbeats 4000000

namespace StableAdams.ArithmeticFractureSquare.PointNerve

/-! ### The torus action on the sphere model points -/

section model

variable (x : SimplexCategory)

/-- The torus action on one coordinate `pt ⊔ TeichFrob.Mixed x × F`: label translation by `t⁻¹`. -/
abbrev compRA (F : Type) [Group F] : RightActData (Comp F x) F :=
  sumRA (trivRA F) (discProdRA (TeichFrob.Mixed x) (freeRA F))

/-- **The torus action on the sphere model points** `pt ⊔ ∏_k (pt ⊔ TeichFrob.Mixed x × F)`. -/
abbrev powRA (F : Type) [Group F] (n : ℕ) : RightActData (Pow F n x) (Fin n → F) :=
  sumRA (trivRA (Fin n → F)) (piAct fun _ : Fin n => compRA x F)

/-- **The restricted model action is the coordinatewise torus action.** -/
theorem nPow_inl_inv (F : Type) [CommGroup F] (n : ℕ) (v : Pow F n x) (t : Fin n → F) :
    AdamsNormSch.nPow (SemidirectProduct.inl t : Normalizer n F)⁻¹ v = (powRA x F n).act v t := by
  rcases v with p | f
  · rfl
  · rw [AdamsNormSch.nPow_inr, ← map_inv]
    change Sum.inr _ = Sum.inr _
    congr 1

end model

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q) (m : ℕ)

local instance instTopFqbarUnits : TopologicalSpace (Fqbar q)ˣ := ⊥
local instance instDiscFqbarUnits : DiscreteTopology (Fqbar q)ˣ := ⟨rfl⟩

/-- The Teichmüller map on tori. -/
abbrev ψT : (Fin (m + 1) → (Fqbar q)ˣ) →* (Fin (m + 1) → ℂˣ) := MonoidHom.compLeft E.teich (Fin (m + 1))

lemma hψT (k : Equiv.Perm (Fin (m + 1))) (t : Fin (m + 1) → (Fqbar q)ˣ) :
    ψT E m (permAction (m + 1) (Fqbar q)ˣ k t) = permAction (m + 1) ℂˣ k (ψT E m t) := rfl

lemma semiMapHom_eq : (semiMapHom (φd := permAction (m + 1) (Fqbar q)ˣ) (φ := permAction (m + 1) ℂˣ) (ψT E m)
    (hψT E m) : Normalizer (m + 1) (Fqbar q)ˣ →* NC m) = normalizerMap E.teich :=
  MonoidHom.ext fun _ => SemidirectProduct.ext rfl rfl

/-- **The model sphere coordinate functor** `(mIota, normalizerMap E.teich)` into the topological model. -/
def sphModelCoord : SimpCoord (sphData (Fqbar q) (m + 1)) (sphTopAct m).D where
  Φ s := CoordFunctor.ofEquivariant (mIota E (m + 1) s) (normalizerMap E.teich) (mIota_mAct E (m + 1) s)
  F_natural α v := (sphDataTeich E (m + 1)).F_natural α v
  L_natural _ _ _ := rfl

lemma sphModelMap_eq : sphModelMap m E = (sphModelCoord E m).ptDiagHom ≫ csA (sphTopAct m) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

lemma hfree (w g : (Fqbar q)ˣ) : E.teich ((freeRA (Fqbar q)ˣ).act w g) = (freeRA ℂˣ).act (E.teich w) (E.teich g) := by
  change E.teich (g⁻¹ * w) = (E.teich g)⁻¹ * E.teich w
  rw [map_mul, map_inv]

variable (s : SimplexCategoryᵒᵖ)

lemma hdisc (y : TeichFrob.Mixed s.unop × (Fqbar q)ˣ) (g : (Fqbar q)ˣ) :
    Prod.map id E.teich ((discProdRA (TeichFrob.Mixed s.unop) (freeRA (Fqbar q)ˣ)).act y g) =
      (discProdRA (TeichFrob.Mixed s.unop) (freeRA ℂˣ)).act (Prod.map id E.teich y) (E.teich g) :=
  Prod.ext rfl (hfree E y.2 g)

lemma hf_sph (y : MX (Fqbar q) (m + 1) s) (n : Normalizer (m + 1) (Fqbar q)ˣ) :
    mIota E (m + 1) s ((mActData (Fqbar q) (m + 1) s).act y n) =
      ((sphTopAct m).D.act s).act (mIota E (m + 1) s y) (semiMapHom (ψT E m) (hψT E m) n) := by
  rw [semiMapHom_eq]
  exact mIota_mAct E (m + 1) s y n

/-- The continuity of the analytic torus action on the sphere model points. -/
lemma continuous_powRA : Continuous fun p : Pow ℂˣ (m + 1) s.unop × (Fin (m + 1) → ℂˣ) =>
    (powRA s.unop ℂˣ (m + 1)).act p.1 p.2 :=
  continuous_sumRA _ _ continuous_fst (continuous_piAct _ fun _ =>
    continuous_sumRA _ _ continuous_fst (continuous_discProdRA _ _ continuous_freeRA))

variable (p : ℕ) [Fact p.Prime] (hpq : p ≠ q)

include hpq

/-- The rank-one point summand. -/
lemma chainQI_comp_pt : ChainQI (ZMod p) (colG (trivRA (Fqbar q)ˣ) (trivRA ℂˣ) continuous_fst
    (CoordFunctor.ofEquivariant id E.teich fun _ _ => rfl)) :=
  chainQI_teichBar E p hpq

/-- The rank-one coordinate. -/
lemma chainQI_comp_coord : ChainQI (ZMod p) (colG (compRA s.unop (Fqbar q)ˣ) (compRA s.unop ℂˣ)
    (continuous_sumRA _ _ continuous_fst (continuous_discProdRA _ _ continuous_freeRA))
    (sumCoord (trivRA ℂˣ) (discProdRA (TeichFrob.Mixed s.unop) (freeRA ℂˣ)) (trivRA (Fqbar q)ˣ)
      (discProdRA (TeichFrob.Mixed s.unop) (freeRA (Fqbar q)ˣ)) E.teich id (Prod.map id E.teich) (fun _ _ => rfl)
      (hdisc E s))) :=
  chainQI_colG_sum _ _ _ _ _ _ _ _ _ _ _ (ZMod p) (chainQI_comp_pt E p hpq)
    (chainQI_colG_discProd (TeichFrob.Mixed s.unop) (freeRA ℂˣ) continuous_freeRA (freeRA (Fqbar q)ˣ) E.teich E.teich
      (hfree E) (ZMod p) (chainQI_colG_free (ZMod p) _))

/-- The torus point summand. -/
lemma chainQI_pow_pt : ChainQI (ZMod p) (colG (trivRA (Fin (m + 1) → (Fqbar q)ˣ)) (trivRA (Fin (m + 1) → ℂˣ))
    continuous_fst (CoordFunctor.ofEquivariant id (ψT E m) fun _ _ => rfl)) :=
  chainQI_teichBar_pow E p hpq (m + 1)

/-- **The torus column comparison on the structured model.** -/
lemma chainQI_pow : ChainQI (ZMod p) (colG (powRA s.unop (Fqbar q)ˣ (m + 1)) (powRA s.unop ℂˣ (m + 1))
    (continuous_powRA m s)
    (sumCoord (trivRA (Fin (m + 1) → ℂˣ)) (piAct fun _ : Fin (m + 1) => compRA s.unop ℂˣ)
      (trivRA (Fin (m + 1) → (Fqbar q)ˣ)) (piAct fun _ : Fin (m + 1) => compRA s.unop (Fqbar q)ˣ) (ψT E m) id
      (fun y i => compLab E.teich (y i)) (fun _ _ => rfl)
      (fun y g => funext fun i => (CoordFunctor.ofEquivariant (sumCoord (trivRA ℂˣ)
        (discProdRA (TeichFrob.Mixed s.unop) (freeRA ℂˣ)) (trivRA (Fqbar q)ˣ) (discProdRA (TeichFrob.Mixed s.unop) (freeRA (Fqbar q)ˣ))
        E.teich id (Prod.map id E.teich) (fun _ _ => rfl) (hdisc E s)).F E.teich
          (sumCoord _ _ _ _ E.teich id (Prod.map id E.teich) (fun _ _ => rfl) (hdisc E s)).tgt).tgt (y i) (g i)))) :=
  chainQI_colG_sum _ _ _ _ _ _ _ _ _ _ _ (ZMod p) (chainQI_pow_pt E m p hpq)
    (chainQI_colG_pi (fun _ : Fin (m + 1) => compRA s.unop ℂˣ) _ (fun _ => compRA s.unop (Fqbar q)ˣ)
      (fun _ => E.teich) _ _ (ZMod p) fun _ => chainQI_comp_coord E s p hpq)

/-- The analytic model action on the analytic model points. -/
abbrev mAnRA : RightActData (MXan m s) (NC m) := (sphTopAct m).D.act s

omit hpq in
/-- The torus-level column comparison of the actual model, transported. -/
lemma chainQI_colT_sph (h : ChainQI (ZMod p) (colG (powRA s.unop (Fqbar q)ˣ (m + 1)) (powRA s.unop ℂˣ (m + 1))
    (continuous_powRA m s)
    (sumCoord (trivRA (Fin (m + 1) → ℂˣ)) (piAct fun _ : Fin (m + 1) => compRA s.unop ℂˣ)
      (trivRA (Fin (m + 1) → (Fqbar q)ˣ)) (piAct fun _ : Fin (m + 1) => compRA s.unop (Fqbar q)ˣ) (ψT E m) id
      (fun y i => compLab E.teich (y i)) (fun _ _ => rfl)
      (fun y g => funext fun i => (CoordFunctor.ofEquivariant (sumCoord (trivRA ℂˣ)
        (discProdRA (TeichFrob.Mixed s.unop) (freeRA ℂˣ)) (trivRA (Fqbar q)ˣ)
        (discProdRA (TeichFrob.Mixed s.unop) (freeRA (Fqbar q)ˣ))
        E.teich id (Prod.map id E.teich) (fun _ _ => rfl) (hdisc E s)).F E.teich
          (sumCoord _ _ _ _ E.teich id (Prod.map id E.teich) (fun _ _ => rfl) (hdisc E s)).tgt).tgt (y i) (g i))))) :
    ChainQI (ZMod p) (colT (mActData (Fqbar q) (m + 1) s) (mAnRA m s) (continuous_mActAn m s)
      (coordT (ψT E m) (hψT E m) (mActData (Fqbar q) (m + 1) s) (mAnRA m s) (mIota E (m + 1) s)
        (hf_sph E m s))) :=
  chainQI_colG_transport (B := resT (permAction (m + 1) ℂˣ) (mAnRA m s)) (B' := powRA s.unop ℂˣ (m + 1))
    (Bd := resT (permAction (m + 1) (Fqbar q)ˣ) (mActData (Fqbar q) (m + 1) s))
    (Bd' := powRA s.unop (Fqbar q)ˣ (m + 1))
    (continuous_resT (permAction (m + 1) ℂˣ) (mAnRA m s) (continuous_mActAn m s))
    (continuous_powRA m s) (mxanHomeo m s)
    (fun y g => by
      rw [mxanHomeo_apply, mxanHomeo_apply]
      exact nPow_inl_inv s.unop ℂˣ (m + 1) y g)
    (Equiv.refl (Pow (Fqbar q)ˣ (m + 1) s.unop))
    (fun y g => nPow_inl_inv s.unop (Fqbar q)ˣ (m + 1) y g) (ZMod p) _ _
    (fun y => by rw [mxanHomeo_apply]; rfl) (fun _ _ => rfl) h

/-- **The space-degree column of the model sphere factor** is a mod-`p` chain quasi-isomorphism. -/
theorem chainQI_sphCol : ChainQI (ZMod p) ((spaceCol (sphTopAct m) (sphModelCoord E m)).app s) :=
  chainQI_colX (ψT E m) (hψT E m) (mActData (Fqbar q) (m + 1) s) (mAnRA m s)
    (continuous_mActAn m s) (mIota E (m + 1) s) (hf_sph E m s) (ZMod p)
    (chainQI_colT_sph E m s p (chainQI_pow E m s p hpq))

/-- **The model sphere factor map is a mod-`p` chain quasi-isomorphism.** -/
theorem chainQI_sphModelMap : ChainQI (ZMod p) (sphModelMap m E) := by
  rw [sphModelMap_eq]
  exact chainQI_of_spaceColumns (sphTopAct m) (sphModelCoord E m) (ZMod p) fun a => chainQI_sphCol E m _ p hpq

/-- **The rank-`(m+1)` sphere factor of `ι^{top}` is a mod-`p` chain quasi-isomorphism.** -/
theorem chainQI_sphFactorMap_succ' : ChainQI (ZMod p) (sphFactorMap E (m + 1)) :=
  chainQI_sphFactorMap_succ m E (ZMod p) (chainQI_sphModelMap E m p hpq)

end StableAdams.ArithmeticFractureSquare.PointNerve
