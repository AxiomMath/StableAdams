module

public import StableAdams.AlgebraicTopology.BarConstruction.SemidirectProduct.TopologicalGroup
public import StableAdams.AlgebraicTopology.BarConstruction.SemidirectProduct.Nerve
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The singular bar of a semidirect product with a discrete factor

`semiSingFwd : diag Sing B(T ⋊ K) → B(K ⟲ diag Sing B T)` (labels of a singular simplex are constant, the torus
part is twisted pointwise as in `semiFwd`) is an isomorphism (`isIso_semiSingFwd`).
-/

open CategoryTheory Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.Bar

noncomputable section

set_option linter.unusedSectionVars false

set_option maxHeartbeats 4000000

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {T K : Type} [TopologicalSpace T] [Group T] [IsTopologicalGroup T] [Group K] [TopologicalSpace K]
  [DiscreteTopology K] (φ : K →* MulAut T) [hc : Fact (∀ k, Continuous (φ k))]

/-- The simplicial operator on topological simplices. -/
def tmap {s s' : SimplexCategoryᵒᵖ} (θ : s ⟶ s') (t : stdSimplex ℝ (Fin (s'.unop.len + 1))) :
    stdSimplex ℝ (Fin (s.unop.len + 1)) :=
  SimplexCategory.toTopSet s.unop
    (SimplexCategory.toTop.{0}.map θ.unop ((SimplexCategory.toTopSet s'.unop).symm t))

lemma simpl_map {s s' : SimplexCategoryᵒᵖ} (θ : s ⟶ s') (x : (diagSing (topDiag (trivTopAct (TSemi φ)))).obj s)
    (t : stdSimplex ℝ (Fin (s'.unop.len + 1))) :
    simpl s' ((diagSing (topDiag (trivTopAct (TSemi φ)))).map θ x) t =
      (ptDiag (trivData (T ⋊[φ] K))).map θ (simpl s x (tmap θ t)) :=
  congrArg (fun y => (ptDiag (trivData (T ⋊[φ] K))).map θ (ConcreteCategory.hom (ULift.down x) y))
    (Homeomorph.symm_apply_apply (SimplexCategory.toTopSet.{0} s.unop)
      (SimplexCategory.toTop.{0}.map θ.unop ((SimplexCategory.toTopSet s'.unop).symm t))).symm

lemma twS_eq (n : SimplexCategoryᵒᵖ) (x : (diagSing (topDiag (trivTopAct (TSemi φ)))).obj n)
    (t : stdSimplex ℝ (Fin (n.unop.len + 1))) :
    twS φ n x t = (PUnit.unit, tws (simpl n x t).2) := by
  refine Prod.ext rfl (funext fun k => ?_)
  change φ (prefixProd (rtsS φ n x) k.castSucc) _ = φ (prefixProd (rts (simpl n x t).2) k.castSucc) _
  rw [show rts (simpl n x t).2 = rtsS φ n x from funext (rts_const φ n x t)]

lemma rtsS_map {s s' : SimplexCategoryᵒᵖ} (θ : s ⟶ s') (x : (diagSing (topDiag (trivTopAct (TSemi φ)))).obj s)
    (k : Fin s'.unop.len) :
    rtsS φ s' ((diagSing (topDiag (trivTopAct (TSemi φ)))).map θ x) k =
      (prefixProd (rtsS φ s x) (θ.unop.toOrderHom k.castSucc))⁻¹ * prefixProd (rtsS φ s x) (θ.unop.toOrderHom k.succ) := by
  have hr : rts (simpl s x (tmap θ (stdSimplex.vertex 0))).2 = rtsS φ s x := funext (rts_const φ s x _)
  change ((simpl s' ((diagSing (topDiag (trivTopAct (TSemi φ)))).map θ x) (stdSimplex.vertex 0)).2 k :
    T ⋊[φ] K).right = _
  rw [simpl_map]
  change (((prefixProd (simpl s x (tmap θ (stdSimplex.vertex 0))).2 (θ.unop.toOrderHom k.castSucc))⁻¹ *
      prefixProd (simpl s x (tmap θ (stdSimplex.vertex 0))).2 (θ.unop.toOrderHom k.succ)) : T ⋊[φ] K).right = _
  rw [SemidirectProduct.mul_right, SemidirectProduct.inv_right, prefixProd_right, prefixProd_right, hr]

/-- **The twisted comparison** `diag Sing B(T ⋊ K) → B(K ⟲ diag Sing B T)`. -/
def semiSingFwd : diagSing (topDiag (trivTopAct (TSemi φ))) ⟶ ptDiag (semiSingAct φ) where
  app n := TypeCat.ofHom fun x => ((TopCat.toSSetObjEquivSet _ n).symm (twS φ n x), rtsS φ n x)
  naturality {s s'} θ := by
    ext x : 3
    refine Prod.ext ?_ (funext fun k => rtsS_map φ θ x k)
    apply (TopCat.toSSetObjEquivSet _ s').injective
    ext t : 1
    let p := simpl s x (tmap θ t)
    have hr : rts p.2 = rtsS φ s x := funext (rts_const φ s x _)
    have hp := ConcreteCategory.congr_hom ((semiFwd φ).naturality θ) p
    have h1 : twS φ s' ((diagSing (topDiag (trivTopAct (TSemi φ)))).map θ x) t =
        ((semiFwd φ).app s' ((ptDiag (trivData (T ⋊[φ] K))).map θ p)).1 := by
      rw [twS_eq, simpl_map]; rfl
    refine h1.trans ((congrArg Prod.fst hp).trans ?_)
    change ((semiAct φ).act s').act ((ptDiag (trivData T)).map θ (p.1, tws p.2))
        (prefixProd (rts p.2) (θ.unop.toOrderHom 0)) = _
    rw [hr]
    change _ = (autBar φ (prefixProd (rtsS φ s x) (θ.unop.toOrderHom 0))).app s'
      ((topDiag (trivTopAct T)).map θ (twS φ s x (tmap θ t)))
    rw [twS_eq]
    rfl

/-- The untwisting of a torus simplex with constant labels. -/
def untwS (n : SimplexCategoryᵒᵖ) (y : (diagSing (topDiag (trivTopAct T))).obj n) (σ : Fin n.unop.len → K) :
    C(stdSimplex ℝ (Fin (n.unop.len + 1)), PUnit.{1} × (Fin n.unop.len → TSemi φ)) :=
  ⟨fun t => (PUnit.unit, untw φ (simpl n y t).2 σ), by
    refine continuous_const.prodMk (continuous_pi fun k => (continuous_ts_iff φ _).2 ⟨?_, continuous_const⟩)
    change Continuous fun t => (φ (prefixProd σ k.castSucc))⁻¹ ((simpl n y t).2 k)
    have e : (φ (prefixProd σ k.castSucc))⁻¹ = φ (prefixProd σ k.castSucc)⁻¹ := (map_inv φ _).symm
    rw [e]
    exact (hc.out _).comp ((continuous_apply k).comp (continuous_snd.comp (simpl n y).continuous))⟩

instance isIso_semiSingFwd : IsIso (semiSingFwd φ) := by
  have : ∀ n, IsIso ((semiSingFwd φ).app n) := fun n => by
    rw [isIso_iff_bijective]
    refine ⟨fun x x' h => ?_, fun q => ⟨(TopCat.toSSetObjEquivSet _ n).symm (untwS φ n q.1 q.2), ?_⟩⟩
    · have h1 : twS φ n x = twS φ n x' :=
        (TopCat.toSSetObjEquivSet _ n).symm.injective (congrArg Prod.fst h)
      have h2 : rtsS φ n x = rtsS φ n x' := congrArg Prod.snd h
      apply (TopCat.toSSetObjEquivSet _ n).injective
      ext t : 1
      have e : ∀ z : (diagSing (topDiag (trivTopAct (TSemi φ)))).obj n,
          simpl n z t = (PUnit.unit, untw φ (twS φ n z t).2 (rtsS φ n z)) := fun z => by
        refine Prod.ext (Subsingleton.elim _ _) ?_
        rw [twS_eq, ← show rts (simpl n z t).2 = rtsS φ n z from funext (rts_const φ n z t)]
        exact (untw_tws φ _).symm
      change simpl n x t = simpl n x' t
      rw [e x, e x', h1, h2]
    · obtain ⟨y, σ⟩ := q
      have hr : rtsS φ n ((TopCat.toSSetObjEquivSet _ n).symm (untwS φ n y σ)) = σ := rfl
      refine Prod.ext ?_ hr
      apply (TopCat.toSSetObjEquivSet _ n).injective
      ext t : 1
      change twS φ n _ t = simpl n y t
      exact (twS_eq φ n _ t).trans (Prod.ext (Subsingleton.elim _ _) (tws_untw φ _ _))
  exact NatIso.isIso_of_isIso_app _

end StableAdams.ArithmeticFractureSquare.PointNerve
