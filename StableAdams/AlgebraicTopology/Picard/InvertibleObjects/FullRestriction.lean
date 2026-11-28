module

public import StableAdams.AlgebraicTopology.Picard.InvertibleObjects.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.FullSubcategory.SymmetricMonoidal
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet

namespace StableAdams.PicardGammaSpace.InvertibleRestriction

noncomputable section
universe u
variable {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u})

theorem vertex_base {n : ℕ} (x : InvertibleComponents.vertex p n) :
    p.app _ x.val = CommaRect.bv (CoCart.pt n) := by
  calc
    p.app _ x.val = SSet.yonedaEquiv
        (SSet.yonedaEquiv.symm x ≫ (CommaRect.Eb p (CoCart.pt n)).ι ≫ p) := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    _ = _ := by
      rw [ContrFiber.fib_ι_q, SSet.comp_const, SSet.yonedaEquiv_const]

theorem vertex_arity_eq {m n : ℕ}
    (x : InvertibleComponents.vertex p m) (y : InvertibleComponents.vertex p n)
    (h : x.val = y.val) : m = n := by
  have hb : CommaRect.bv (CoCart.pt m) = CommaRect.bv (CoCart.pt n) :=
    (vertex_base p x).symm.trans ((congrArg (p.app _) h).trans (vertex_base p y))
  have hh := congrArg (fun b : CoCart.NFin.{u} _⦋0⦌ => (ULift.down ((nerveEquiv : CoCart.NFin.{u} _⦋0⦌ ≃ CoCart.FinS.{u}) b)).n) hb
  exact hh

theorem edge_lifted {m : ℕ} (x : InvertibleComponents.vertex p m)
    (e : Δ[1] ⟶ E)
    (hx : stdSimplex.δ 1 ≫ e = SSet.yonedaEquiv.symm x ≫ (CommaRect.Eb p (CoCart.pt m)).ι)
    (heC : PrefixSlice.IsCoCartesian p e) :
    ∃ (n : ℕ) (y : InvertibleComponents.vertex p n)
      (f : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n),
      InvertibleComponents.Lifted p f x y ∧ y.val = E.δ 0 (SSet.yonedaEquiv e) := by
  let a : ComposableArrows CoCart.FinS.{u} 1 := SSet.yonedaEquiv (e ≫ p)
  obtain ⟨b, c, g, ha⟩ := ComposableArrows.mk₁_surjective a
  have hsrc : stdSimplex.δ 1 ≫ (e ≫ p) = SSet.const (CommaRect.bv (CoCart.pt m)) := by
    rw [← Category.assoc, hx, Category.assoc, ContrFiber.fib_ι_q, SSet.comp_const]
  have hb : CommaRect.bv b = CommaRect.bv (CoCart.pt m) := by
    calc
      CommaRect.bv b = CoCart.NFin.δ 1 a := by rw [ha]; exact (LeftFibTot.n1_δ1 g).symm
      _ = SSet.yonedaEquiv (stdSimplex.δ 1 ≫ (e ≫ p)) :=
        (stdSimplex.yonedaEquiv_δ_comp _ _).symm
      _ = _ := by rw [hsrc, SSet.yonedaEquiv_const]
  have hbb : b = CoCart.pt m := congrArg nerveEquiv hb
  subst b
  rcases c with ⟨⟨n⟩⟩
  let f : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n :=
    StableAdams.SectionedFibrationClassification.finPtToGamma.map (AsSmall.down.map g)
  have hf : InvertibleComponents.baseMap f = g := rfl
  have heB : e ≫ p = SSet.yonedaEquiv.symm
      (show CoCart.NFin.{u} _⦋1⦌ from ComposableArrows.mk₁ (InvertibleComponents.baseMap f)) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, hf]
    exact ha
  have hyB : (stdSimplex.δ 0 ≫ e) ≫ p = SSet.const (CommaRect.bv (CoCart.pt n)) := by
    rw [Category.assoc, heB]
    apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_const]
    exact LeftFibTot.n1_δ0 (InvertibleComponents.baseMap f)
  let ym := ContrFiber.fibLift p (CommaRect.bv (CoCart.pt n)) (stdSimplex.δ 0 ≫ e) hyB
  let y := SSet.yonedaEquiv ym
  have hy : stdSimplex.δ 0 ≫ e = SSet.yonedaEquiv.symm y ≫ (CommaRect.Eb p (CoCart.pt n)).ι := by
    rw [show SSet.yonedaEquiv.symm y = ym from SSet.yonedaEquiv.symm_apply_apply ym]
    exact (ContrFiber.fibLift_ι _ _ _ _).symm
  refine ⟨n, y, f, ⟨e, heB, hx, hy, heC⟩, ?_⟩
  have h := congrArg SSet.yonedaEquiv hy
  rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
  exact h.symm

variable (hp : leftFibrations p) (hm : CoCart.IsSymMonPresentation p)

def fibrePredicate (n : ℕ) (x : InvertibleComponents.vertex p n) : Prop :=
  letI := InvertibleComponents.componentMonoid p hp hm
  ∀ i : Fin n, IsUnit (InvertibleComponents.act p hp (StableAdams.GammaSpaceHomotopyTheory.FinPt.proj n i) (π₀.mk x))

def predicate (x : E _⦋0⦌) : Prop :=
  ∃ n : ℕ, ∃ z : InvertibleComponents.vertex p n,
    z.val = x ∧ fibrePredicate p hp hm n z

theorem predicate_fibre_iff {n : ℕ} (x : InvertibleComponents.vertex p n) :
    predicate p hp hm x.val ↔ fibrePredicate p hp hm n x := by
  constructor
  · rintro ⟨m, y, hy, hP⟩
    have hmn := vertex_arity_eq p y x hy
    subst m
    have hyx : y = x := Subtype.ext hy
    exact hyx ▸ hP
  · intro h
    exact ⟨n, x, rfl, h⟩

theorem predicate_transport (e : Δ[1] ⟶ E) (he : PrefixSlice.IsCoCartesian p e)
    (hP : predicate p hp hm (E.δ 1 (SSet.yonedaEquiv e))) :
    predicate p hp hm (E.δ 0 (SSet.yonedaEquiv e)) := by
  obtain ⟨m, x, hx, hU⟩ := hP
  have hx' : stdSimplex.δ 1 ≫ e =
      SSet.yonedaEquiv.symm x ≫ (CommaRect.Eb p (CoCart.pt m)).ι := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hx.symm
  obtain ⟨n, y, f, hxy, hy⟩ := edge_lifted p x e hx' he
  exact ⟨n, y, hy, InvertibleComponents.finite_transport p hp hm f x y hxy hU⟩

theorem predicate_coCartFibre_iff {n : ℕ} (x : (CoCart.fib p (CoCart.vtx n) : SSet.{u}) _⦋0⦌) :
    predicate p hp hm x.val ↔
      fibrePredicate p hp hm n ((ComponentSegal.fibreIso p n).hom.app _ x) :=
  predicate_fibre_iff p hp hm ((ComponentSegal.fibreIso p n).hom.app _ x)

theorem proj_one (i : Fin 1) : StableAdams.GammaSpaceHomotopyTheory.FinPt.proj 1 i = 𝟙 (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1) := by
  apply StableAdams.GammaSpaceHomotopyTheory.FinPt.hom_ext
  intro j
  fin_cases i
  fin_cases j <;> simp [StableAdams.GammaSpaceHomotopyTheory.FinPt.proj]

theorem fibrePredicate_one (x : InvertibleComponents.vertex p 1) :
    fibrePredicate p hp hm 1 x ↔ InvertibleComponents.IsInvertible p hp hm x := by
  let := InvertibleComponents.componentMonoid p hp hm
  have h (i : Fin 1) :
      InvertibleComponents.act p hp (StableAdams.GammaSpaceHomotopyTheory.FinPt.proj 1 i) (π₀.mk x) = π₀.mk x := by
    rw [proj_one]
    exact SegalTypes.act_id (InvertibleComponents.F p hp) _ _
  constructor
  · intro hx
    change IsUnit (π₀.mk x)
    exact h 0 ▸ hx 0
  · intro hx i
    exact (h i).symm ▸ hx

theorem inert_component {n : ℕ} (T : CoCart.SegalTransport p n)
    (i : Fin n) (x : (CoCart.fib p (CoCart.vtx n) : SSet.{u}) _⦋0⦌) :
    InvertibleComponents.act p hp (StableAdams.GammaSpaceHomotopyTheory.FinPt.proj n i)
      (π₀.mk ((ComponentSegal.fibreIso p n).hom.app _ x)) =
    π₀.mk ((ComponentSegal.fibreIso p 1).hom.app _ ((T.t i).app _ x)) := by
  exact ComponentSegal.inert_transport p hp T i (π₀.mk x)

theorem predicate_inert_iff {n : ℕ} (T : CoCart.SegalTransport p n)
    (x : (CoCart.fib p (CoCart.vtx n) : SSet.{u}) _⦋0⦌) :
    predicate p hp hm x.val ↔
      ∀ i : Fin n, predicate p hp hm ((T.t i).app _ x).val := by
  let := InvertibleComponents.componentMonoid p hp hm
  rw [predicate_coCartFibre_iff]
  constructor
  · intro hx i
    rw [predicate_coCartFibre_iff, fibrePredicate_one]
    change IsUnit (π₀.mk ((ComponentSegal.fibreIso p 1).hom.app _ ((T.t i).app _ x)))
    exact inert_component p hp T i x ▸ hx i
  · intro hx i
    have hi := (fibrePredicate_one p hp hm _).mp
      ((predicate_coCartFibre_iff p hp hm _).mp (hx i))
    exact (inert_component p hp T i x).symm ▸ hi

theorem invertible_full_restriction :
    CoCart.IsSymMonPresentation (FullMonoidal.projection p (predicate p hp hm)) ∧
      leftFibrations (FullMonoidal.picardProjection p (predicate p hp hm)) ∧
      CoCart.IsSymMonPresentation (FullMonoidal.picardProjection p (predicate p hp hm)) := by
  apply FullMonoidal.generic_picard_restriction p (predicate p hp hm) hm.1
    (predicate_transport p hp hm)
  intro n
  obtain ⟨T, hT⟩ := hm.2 n
  exact ⟨T, hT, predicate_inert_iff p hp hm T⟩


end
end StableAdams.PicardGammaSpace.InvertibleRestriction
