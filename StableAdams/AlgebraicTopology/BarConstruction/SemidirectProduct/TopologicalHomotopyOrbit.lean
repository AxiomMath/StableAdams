module

public import StableAdams.AlgebraicTopology.BarConstruction.SemidirectProduct.HomotopyOrbit
public import StableAdams.AlgebraicTopology.BarConstruction.SemidirectProduct.SingularBar
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Topological homotopy orbits of a semidirect product with a discrete factor

For a topological group `T`, a discrete group `K` acting by continuous automorphisms and a continuous right action
`B` of `T ⋊ K` on a space `Y`, the diagonal singular set of the action nerve space of `B` is the diagonal action
nerve of `K` acting on the diagonal singular set of the action nerve space of the restricted `T`-action
(`semiSingActX`, through the continuous maps `autX`): `semiSingFwdX` is an isomorphism (`isIso_semiSingFwdX`).
For `Y` a point this is `semiSingFwd`.
-/

open CategoryTheory Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.Bar

noncomputable section

set_option linter.unusedSectionVars false

set_option maxHeartbeats 4000000

namespace StableAdams.ArithmeticFractureSquare.PointNerve

/-- A continuous action of a topological group on a space, as a constant continuous simplicial action. -/
def orbAct {Y : Type} [TopologicalSpace Y] {H : Type} [TopologicalSpace H] [Group H] [IsTopologicalGroup H]
    (B : RightActData Y H) (hB : Continuous fun p : Y × H => B.act p.1 p.2) : TopSimpAct (constTop Y) H where
  D :=
    { act := fun _ => B
      equivariant := fun _ _ _ => rfl }
  cont _ := hB

variable {T K : Type} [TopologicalSpace T] [Group T] [IsTopologicalGroup T] [Group K] [TopologicalSpace K]
  [DiscreteTopology K] (φ : K →* MulAut T) [hc : Fact (∀ k, Continuous (φ k))]

lemma continuous_inlTS : Continuous fun t : T => (SemidirectProduct.inl t : TSemi φ) :=
  (continuous_ts_iff φ _).2 ⟨continuous_id.congr fun t => (SemidirectProduct.left_inl t).symm,
    continuous_const.congr fun t => (SemidirectProduct.right_inl t).symm⟩

variable {Y : Type} [TopologicalSpace Y] (B : RightActData Y (TSemi φ)) (hB : Continuous fun p : Y × TSemi φ => B.act p.1 p.2)

include hB

lemma continuous_resT : Continuous fun p : Y × T => (resT φ B).act p.1 p.2 :=
  hB.comp (continuous_fst.prodMk ((continuous_inlTS φ).comp continuous_snd))

/-- The restricted continuous action of `T`. -/
abbrev actT : TopSimpAct (constTop Y) T := orbAct (resT φ B) (continuous_resT φ B hB)

/-- The continuous coordinate functor `(y, t) ↦ (y · σ, φ σ⁻¹ ∘ t)`. -/
def autCoord (σ : K) : TopSimpCoord (actT φ B hB) (actT φ B hB) where
  Ψ :=
    { Φ := fun _ =>
        { F := fun y => B.act y (SemidirectProduct.inr σ)
          L := fun _ t => φ σ⁻¹ t
          tgt := fun y t => by
            change B.act (B.act y (SemidirectProduct.inl t)) (SemidirectProduct.inr σ) =
              B.act (B.act y (SemidirectProduct.inr σ)) (SemidirectProduct.inl (φ σ⁻¹ t))
            rw [B.act_mul, B.act_mul, inr_mul_inl]
          one := fun _ => map_one _
          mul := fun _ _ _ => map_mul _ _ _ }
      F_natural := fun _ _ => rfl
      L_natural := fun _ _ _ => rfl }
  contF _ := hB.comp (continuous_id.prodMk continuous_const)
  contL _ := (hc.out σ⁻¹).comp continuous_snd

/-- The automorphism of the `T`-action nerve space induced by `σ ∈ K`. -/
def autX (σ : K) : topDiag (actT φ B hB) ⟶ topDiag (actT φ B hB) := (autCoord φ B hB σ).topDiagHom

lemma autX_one : autX φ B hB 1 = 𝟙 _ :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun p => by
    refine Prod.ext ?_ (funext fun k => ?_)
    · change B.act p.1 (SemidirectProduct.inr 1) = p.1
      rw [map_one, B.act_one]
    · change φ 1⁻¹ (p.2 k) = p.2 k
      simp)

lemma autX_mul (σ τ : K) : autX φ B hB (σ * τ) = autX φ B hB σ ≫ autX φ B hB τ :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun p => by
    refine Prod.ext ?_ (funext fun k => ?_)
    · change B.act p.1 (SemidirectProduct.inr (σ * τ)) =
        B.act (B.act p.1 (SemidirectProduct.inr σ)) (SemidirectProduct.inr τ)
      rw [B.act_mul, map_mul]
    · change φ (σ * τ)⁻¹ (p.2 k) = φ τ⁻¹ (φ σ⁻¹ (p.2 k))
      simp [mul_inv_rev, MulAut.mul_apply])

/-- **`K` acting on the singular `T`-homotopy orbits.** -/
def semiSingActX : SimpActData (diagSing (topDiag (actT φ B hB))) K where
  act n :=
    { act := fun x σ => (diagSingMap (autX φ B hB σ)).app n x
      act_one := fun x => by rw [autX_one]; rfl
      act_mul := fun x σ τ => by rw [autX_mul]; rfl }
  equivariant α x σ := diagSingMap_natural_apply (autX φ B hB σ) α x

/-! ### The twisted identification on singular simplices -/

/-- Singular simplices of the action nerve space as continuous maps. -/
abbrev simplX (n : SimplexCategoryᵒᵖ) (x : (diagSing (topDiag (orbAct B hB))).obj n) :
    C(stdSimplex ℝ (Fin (n.unop.len + 1)), Y × (Fin n.unop.len → TSemi φ)) :=
  TopCat.toSSetObjEquivSet _ n x

/-- The `K`-labels of a singular simplex (constant on the simplex). -/
def rtsSX (n : SimplexCategoryᵒᵖ) (x : (diagSing (topDiag (orbAct B hB))).obj n) : Fin n.unop.len → K :=
  fun k => ((simplX φ B hB n x (stdSimplex.vertex 0)).2 k : T ⋊[φ] K).right

lemma rts_constX (n : SimplexCategoryᵒᵖ) (x : (diagSing (topDiag (orbAct B hB))).obj n)
    (t : stdSimplex ℝ (Fin (n.unop.len + 1))) (k : Fin n.unop.len) :
    ((simplX φ B hB n x t).2 k : T ⋊[φ] K).right = rtsSX φ B hB n x k := by
  have := isPreconnected_stdSimplex n.unop.len
  have hc' : Continuous fun t : stdSimplex ℝ (Fin (n.unop.len + 1)) =>
      ((simplX φ B hB n x t).2 k : T ⋊[φ] K).right :=
    (continuous_ts_right φ).comp ((continuous_apply k).comp (continuous_snd.comp (simplX φ B hB n x).continuous))
  exact PreconnectedSpace.constant inferInstance hc'

/-- The twisted `T`-part of a singular simplex. -/
def twSX (n : SimplexCategoryᵒᵖ) (x : (diagSing (topDiag (orbAct B hB))).obj n) :
    C(stdSimplex ℝ (Fin (n.unop.len + 1)), Y × (Fin n.unop.len → T)) :=
  ⟨fun t => ((simplX φ B hB n x t).1,
      fun k => φ (prefixProd (rtsSX φ B hB n x) k.castSucc) ((simplX φ B hB n x t).2 k : T ⋊[φ] K).left),
    (continuous_fst.comp (simplX φ B hB n x).continuous).prodMk (continuous_pi fun k => (hc.out _).comp
      ((continuous_ts_left φ).comp ((continuous_apply k).comp (continuous_snd.comp (simplX φ B hB n x).continuous))))⟩

lemma simplX_map {s s' : SimplexCategoryᵒᵖ} (θ : s ⟶ s') (x : (diagSing (topDiag (orbAct B hB))).obj s)
    (t : stdSimplex ℝ (Fin (s'.unop.len + 1))) :
    simplX φ B hB s' ((diagSing (topDiag (orbAct B hB))).map θ x) t =
      (ptNerve B).map θ (simplX φ B hB s x (tmap θ t)) :=
  congrArg (fun y => (ptNerve B).map θ (ConcreteCategory.hom (ULift.down x) y))
    (Homeomorph.symm_apply_apply (SimplexCategory.toTopSet.{0} s.unop)
      (SimplexCategory.toTop.{0}.map θ.unop ((SimplexCategory.toTopSet s'.unop).symm t))).symm

lemma twSX_eq (n : SimplexCategoryᵒᵖ) (x : (diagSing (topDiag (orbAct B hB))).obj n)
    (t : stdSimplex ℝ (Fin (n.unop.len + 1))) :
    twSX φ B hB n x t = ((simplX φ B hB n x t).1, tws (simplX φ B hB n x t).2) := by
  refine Prod.ext rfl (funext fun k => ?_)
  change φ (prefixProd (rtsSX φ B hB n x) k.castSucc) _ = φ (prefixProd (rts (simplX φ B hB n x t).2) k.castSucc) _
  rw [show rts (simplX φ B hB n x t).2 = rtsSX φ B hB n x from funext (rts_constX φ B hB n x t)]

lemma rtsSX_map {s s' : SimplexCategoryᵒᵖ} (θ : s ⟶ s') (x : (diagSing (topDiag (orbAct B hB))).obj s)
    (k : Fin s'.unop.len) :
    rtsSX φ B hB s' ((diagSing (topDiag (orbAct B hB))).map θ x) k =
      (prefixProd (rtsSX φ B hB s x) (θ.unop.toOrderHom k.castSucc))⁻¹ *
        prefixProd (rtsSX φ B hB s x) (θ.unop.toOrderHom k.succ) := by
  have hr : rts (simplX φ B hB s x (tmap θ (stdSimplex.vertex 0))).2 = rtsSX φ B hB s x :=
    funext (rts_constX φ B hB s x _)
  change ((simplX φ B hB s' ((diagSing (topDiag (orbAct B hB))).map θ x) (stdSimplex.vertex 0)).2 k :
    T ⋊[φ] K).right = _
  rw [simplX_map]
  change (((prefixProd (simplX φ B hB s x (tmap θ (stdSimplex.vertex 0))).2 (θ.unop.toOrderHom k.castSucc))⁻¹ *
      prefixProd (simplX φ B hB s x (tmap θ (stdSimplex.vertex 0))).2 (θ.unop.toOrderHom k.succ)) :
        T ⋊[φ] K).right = _
  rw [SemidirectProduct.mul_right, SemidirectProduct.inv_right, prefixProd_right, prefixProd_right, hr]

/-- **The twisted comparison** `diag Sing (Y_{h(T ⋊ K)}) → (diag Sing Y_{hT})_{hK}`. -/
def semiSingFwdX : diagSing (topDiag (orbAct B hB)) ⟶ ptDiag (semiSingActX φ B hB) where
  app n := TypeCat.ofHom fun x => ((TopCat.toSSetObjEquivSet _ n).symm (twSX φ B hB n x), rtsSX φ B hB n x)
  naturality {s s'} θ := by
    ext x : 3
    refine Prod.ext ?_ (funext fun k => rtsSX_map φ B hB θ x k)
    apply (TopCat.toSSetObjEquivSet _ s').injective
    ext t : 1
    let p := simplX φ B hB s x (tmap θ t)
    have hr : rts p.2 = rtsSX φ B hB s x := funext (rts_constX φ B hB s x _)
    have hp := ConcreteCategory.congr_hom ((semiFwdX φ B).naturality θ) p
    have h1 : twSX φ B hB s' ((diagSing (topDiag (orbAct B hB))).map θ x) t =
        ((semiFwdX φ B).app s' ((ptNerve B).map θ p)).1 := by
      rw [twSX_eq, simplX_map]; rfl
    refine h1.trans ((congrArg Prod.fst hp).trans ?_)
    change ((semiActX φ B).act s').act ((ptNerve (resT φ B)).map θ (p.1, tws p.2))
        (prefixProd (rts p.2) (θ.unop.toOrderHom 0)) = _
    rw [hr]
    change _ = (autX φ B hB (prefixProd (rtsSX φ B hB s x) (θ.unop.toOrderHom 0))).app s'
      ((topDiag (actT φ B hB)).map θ (twSX φ B hB s x (tmap θ t)))
    rw [twSX_eq]
    rfl

/-- The untwisting of a `T`-simplex with constant labels. -/
def untwSX (n : SimplexCategoryᵒᵖ) (y : (diagSing (topDiag (actT φ B hB))).obj n) (σ : Fin n.unop.len → K) :
    C(stdSimplex ℝ (Fin (n.unop.len + 1)), Y × (Fin n.unop.len → TSemi φ)) :=
  ⟨fun t => ((TopCat.toSSetObjEquivSet _ n y t).1, untw φ (TopCat.toSSetObjEquivSet _ n y t).2 σ), by
    refine (continuous_fst.comp (TopCat.toSSetObjEquivSet _ n y).continuous).prodMk
      (continuous_pi fun k => (continuous_ts_iff φ _).2 ⟨?_, continuous_const⟩)
    change Continuous fun t => (φ (prefixProd σ k.castSucc))⁻¹ ((TopCat.toSSetObjEquivSet _ n y t).2 k)
    have e : (φ (prefixProd σ k.castSucc))⁻¹ = φ (prefixProd σ k.castSucc)⁻¹ := (map_inv φ _).symm
    rw [e]
    exact (hc.out _).comp ((continuous_apply k).comp (continuous_snd.comp (TopCat.toSSetObjEquivSet _ n y).continuous))⟩

instance isIso_semiSingFwdX : IsIso (semiSingFwdX φ B hB) := by
  have : ∀ n, IsIso ((semiSingFwdX φ B hB).app n) := fun n => by
    rw [isIso_iff_bijective]
    refine ⟨fun x x' h => ?_, fun q => ⟨(TopCat.toSSetObjEquivSet _ n).symm (untwSX φ B hB n q.1 q.2), ?_⟩⟩
    · have h1 : twSX φ B hB n x = twSX φ B hB n x' :=
        (TopCat.toSSetObjEquivSet _ n).symm.injective (congrArg Prod.fst h)
      have h2 : rtsSX φ B hB n x = rtsSX φ B hB n x' := congrArg Prod.snd h
      apply (TopCat.toSSetObjEquivSet _ n).injective
      ext t : 1
      have e : ∀ z : (diagSing (topDiag (orbAct B hB))).obj n,
          simplX φ B hB n z t = ((twSX φ B hB n z t).1, untw φ (twSX φ B hB n z t).2 (rtsSX φ B hB n z)) :=
        fun z => by
          refine Prod.ext rfl ?_
          rw [twSX_eq, ← show rts (simplX φ B hB n z t).2 = rtsSX φ B hB n z from funext (rts_constX φ B hB n z t)]
          exact (untw_tws φ _).symm
      change simplX φ B hB n x t = simplX φ B hB n x' t
      rw [e x, e x', h1, h2]
    · obtain ⟨y, σ⟩ := q
      have hr : rtsSX φ B hB n ((TopCat.toSSetObjEquivSet _ n).symm (untwSX φ B hB n y σ)) = σ := rfl
      refine Prod.ext ?_ hr
      apply (TopCat.toSSetObjEquivSet _ n).injective
      ext t : 1
      change twSX φ B hB n _ t = TopCat.toSSetObjEquivSet _ n y t
      exact (twSX_eq φ B hB n _ t).trans (Prod.ext rfl (tws_untw φ _ _))
  exact NatIso.isIso_of_isIso_app _

end StableAdams.ArithmeticFractureSquare.PointNerve
