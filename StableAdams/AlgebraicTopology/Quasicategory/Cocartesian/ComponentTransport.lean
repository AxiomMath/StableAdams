module

public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PiZero
public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.PreservesMono
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet

namespace StableAdams.PicardGammaSpace.ComponentTransport

noncomputable section
universe u
variable {B : Type u} [SmallCategory B] {E : SSet.{u}}
variable (p : E ⟶ nerve B) (hp : leftFibrations p)

def fibreEquiv (b : B) :
    (CommaRect.Eb p b : SSet.{u}).π₀ ≃ (CommaRect.LB p b).π₀ :=
  Equiv.ofBijective (mapπ₀ (CommaRect.incl p b))
    (CommaRect.incl_weak p b hp).bijective_mapπ₀

def map {b c : B} (f : b ⟶ c) :
    (CommaRect.Eb p b : SSet.{u}).π₀ → (CommaRect.Eb p c : SSet.{u}).π₀ :=
  (fibreEquiv p hp c).symm ∘ mapπ₀ (CommaRect.LBmap p f) ∘ fibreEquiv p hp b

theorem map_id (b : B) (x : (CommaRect.Eb p b : SSet.{u}).π₀) :
    map p hp (𝟙 b) x = x := by
  change (fibreEquiv p hp b).symm (mapπ₀ (CommaRect.LBmap p (𝟙 b))
    (fibreEquiv p hp b x)) = x
  rw [show CommaRect.LBmap p (𝟙 b) = 𝟙 _ from (CommaRect.LBFunctor p).map_id b]
  rw [mapπ₀_id_apply]
  exact (fibreEquiv p hp b).symm_apply_apply x

theorem map_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
    (x : (CommaRect.Eb p a : SSet.{u}).π₀) :
    map p hp (f ≫ g) x = map p hp g (map p hp f x) := by
  change (fibreEquiv p hp c).symm
    (mapπ₀ ((CommaRect.LBFunctor p).map (f ≫ g)) (fibreEquiv p hp a x)) = _
  change (fibreEquiv p hp c).symm
    (mapπ₀ (CommaRect.LBmap p (f ≫ g)) (fibreEquiv p hp a x)) = _
  rw [show CommaRect.LBmap p (f ≫ g) = CommaRect.LBmap p f ≫ CommaRect.LBmap p g from
    (CommaRect.LBFunctor p).map_comp f g, mapπ₀_comp_apply]
  simp only [map, Function.comp_apply, Equiv.apply_symm_apply]

def functor : B ⥤ Type u where
  obj b := (CommaRect.Eb p b : SSet.{u}).π₀
  map f := ↾(map p hp f)
  map_id b := by ext x; exact map_id p hp b x
  map_comp f g := by ext x; exact map_comp p hp f g x

def commaArrow {b c : B} (f : b ⟶ c) : Over.mk f ⟶ Over.mk (𝟙 c) :=
  Over.homMk f (by simp)

def commaEdge {b c : B} (f : b ⟶ c) (e : Δ[1] ⟶ E)
    (he : e ≫ p = SSet.yonedaEquiv.symm (show (nerve B) _⦋1⦌ from ComposableArrows.mk₁ f)) :
    Δ[1] ⟶ CommaRect.LB p c :=
  pullback.lift e (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (commaArrow f))) (by
    rw [he]
    apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp]
    erw [SSet.yonedaEquiv.apply_symm_apply, SSet.yonedaEquiv.apply_symm_apply]
    change ComposableArrows.mk₁ f = (nerveMap (Over.forget c)).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (commaArrow f))
    rw [nerveMap_app_mk₁]
    rfl)

theorem commaEdge_src {b c : B} (f : b ⟶ c) (e : Δ[1] ⟶ E)
    (he : e ≫ p = SSet.yonedaEquiv.symm (show (nerve B) _⦋1⦌ from ComposableArrows.mk₁ f))
    (x : (CommaRect.Eb p b : SSet.{u}) _⦋0⦌)
    (hx : stdSimplex.δ 1 ≫ e = SSet.yonedaEquiv.symm x ≫ (CommaRect.Eb p b).ι) :
    stdSimplex.δ 1 ≫ commaEdge p f e he =
      SSet.yonedaEquiv.symm x ≫ CommaRect.incl p b ≫ CommaRect.LBmap p f := by
  apply pullback.hom_ext
  · simp only [Category.assoc, commaEdge, pullback.lift_fst,
      CommaRect.LBmap_fst, CommaRect.incl_fst, hx]
  · simp only [Category.assoc, commaEdge, pullback.lift_snd,
      CommaRect.LBmap_snd]
    rw [reassoc_of% CommaRect.incl_snd]
    apply SSet.yonedaEquiv.injective
    erw [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv.apply_symm_apply]
    erw [← Category.assoc, SSet.comp_const, SSet.const_comp, SSet.yonedaEquiv_const]
    apply ComposableArrows.ext₀
    change Over.mk f = Over.mk ((𝟙 b) ≫ f)
    rw [Category.id_comp]

theorem commaEdge_tgt {b c : B} (f : b ⟶ c) (e : Δ[1] ⟶ E)
    (he : e ≫ p = SSet.yonedaEquiv.symm (show (nerve B) _⦋1⦌ from ComposableArrows.mk₁ f))
    (y : (CommaRect.Eb p c : SSet.{u}) _⦋0⦌)
    (hy : stdSimplex.δ 0 ≫ e = SSet.yonedaEquiv.symm y ≫ (CommaRect.Eb p c).ι) :
    stdSimplex.δ 0 ≫ commaEdge p f e he =
      SSet.yonedaEquiv.symm y ≫ CommaRect.incl p c := by
  apply pullback.hom_ext
  · simp only [Category.assoc, commaEdge, pullback.lift_fst, CommaRect.incl_fst, hy]
  · simp only [Category.assoc, commaEdge, pullback.lift_snd, CommaRect.incl_snd]
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₀
    rfl

theorem map_mk_of_edge {b c : B} (f : b ⟶ c) (e : Δ[1] ⟶ E)
    (he : e ≫ p = SSet.yonedaEquiv.symm (show (nerve B) _⦋1⦌ from ComposableArrows.mk₁ f))
    (x : (CommaRect.Eb p b : SSet.{u}) _⦋0⦌)
    (y : (CommaRect.Eb p c : SSet.{u}) _⦋0⦌)
    (hx : stdSimplex.δ 1 ≫ e = SSet.yonedaEquiv.symm x ≫ (CommaRect.Eb p b).ι)
    (hy : stdSimplex.δ 0 ≫ e = SSet.yonedaEquiv.symm y ≫ (CommaRect.Eb p c).ι) :
    map p hp f (π₀.mk x) = π₀.mk y := by
  apply (fibreEquiv p hp c).injective
  change mapπ₀ (CommaRect.incl p c)
    ((fibreEquiv p hp c).symm _) = mapπ₀ (CommaRect.incl p c) (π₀.mk y)
  rw [show mapπ₀ (CommaRect.incl p c) = fibreEquiv p hp c from rfl,
    Equiv.apply_symm_apply]
  change π₀.mk ((CommaRect.LBmap p f).app _ ((CommaRect.incl p b).app _ x)) =
    π₀.mk ((CommaRect.incl p c).app _ y)
  have hh : π₀.mk (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ commaEdge p f e he)) =
      π₀.mk (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ commaEdge p f e he)) := by
    simpa only [stdSimplex.yonedaEquiv_δ_comp] using
      π₀.sound (Edge.mk' (SSet.yonedaEquiv (commaEdge p f e he)))
  rw [commaEdge_src p f e he x hx, commaEdge_tgt p f e he y hy] at hh
  simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, NatTrans.comp_app,
    ConcreteCategory.comp_apply] using hh

theorem map_mapπ₀_of_cylinder {b c : B} (f : b ⟶ c) {K : SSet.{u}}
    (s : K ⟶ (CommaRect.Eb p b : SSet.{u}))
    (t : K ⟶ (CommaRect.Eb p c : SSet.{u}))
    (H : K ⊗ Δ[1] ⟶ E)
    (h0 : CoCart.vI K 0 ≫ H = s ≫ (CommaRect.Eb p b).ι)
    (h1 : CoCart.vI K 1 ≫ H = t ≫ (CommaRect.Eb p c).ι)
    (hB : H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm (show (nerve B) _⦋1⦌ from ComposableArrows.mk₁ f))
    (a : K.π₀) : map p hp f (mapπ₀ s a) = mapπ₀ t a := by
  induction a with | mk x => ?_
  let e : Δ[1] ⟶ E := lift (SSet.const x) (𝟙 _) ≫ H
  have ep (i : Fin 2) :
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) ≫
        lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) =
      SSet.yonedaEquiv.symm x ≫ CoCart.vI K i := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, CoCart.vI, Category.comp_id,
        SSet.comp_const, SSet.yonedaEquiv_symm_zero]
    · simp only [Category.assoc, lift_snd, CoCart.vI, Category.comp_id, SSet.comp_const]
      rw [← SSet.yonedaEquiv_symm_zero]
      exact (SSet.yonedaEquiv.symm_apply_apply _).symm
  refine map_mk_of_edge p hp f e ?_ (s.app _ x) (t.app _ x) ?_ ?_
  · change (lift (SSet.const x) (𝟙 _) ≫ H) ≫ p = _
    exact (Category.assoc _ H p).trans ((congrArg (lift (SSet.const x) (𝟙 _) ≫ ·) hB).trans
      (by rw [← Category.assoc, lift_snd, Category.id_comp]))
  · change stdSimplex.δ 1 ≫ (lift (SSet.const x) (𝟙 _) ≫ H) = _
    rw [← Category.assoc]
    have ep0 := ep 0
    rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 by
      ext j; fin_cases j; rfl] at ep0
    change stdSimplex.δ 1 ≫ lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) =
      SSet.yonedaEquiv.symm x ≫ CoCart.vI K 0 at ep0
    rw [ep0, Category.assoc, h0, ← Category.assoc, SSet.yonedaEquiv_symm_comp]
  · change stdSimplex.δ 0 ≫ (lift (SSet.const x) (𝟙 _) ≫ H) = _
    rw [← Category.assoc]
    have ep1 := ep 1
    rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 by
      ext j; fin_cases j; rfl] at ep1
    change stdSimplex.δ 0 ≫ lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) =
      SSet.yonedaEquiv.symm x ≫ CoCart.vI K 1 at ep1
    rw [ep1, Category.assoc, h1, ← Category.assoc, SSet.yonedaEquiv_symm_comp]

end
end StableAdams.PicardGammaSpace.ComponentTransport
