module

public import StableAdams.AlgebraicTopology.Picard.GammaSpace.Special
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.AlgebraicTopology.GammaSpace.Special.PiZeroMonoid
public import StableAdams.AlgebraicTopology.Picard.InvertibleObjects.Presentation
import StableAdams.AlgebraicTopology.Picard.InvertibleObjects.Grouplike
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet

namespace StableAdams.PicardGammaSpace.PicardGammaComponents

noncomputable section
universe u
variable {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u}) (hp : leftFibrations p)
  (hm : CoCart.IsSymMonPresentation p)

def components (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) :
    (ComponentSegal.functor p hp).obj n ≃
      (PtSSet.toSSet.obj ((PicardGamma.gamma p).obj.obj n)).π₀ :=
  (ComponentTransport.fibreEquiv p hp (CoCart.pt n.n)).trans
    (Equiv.ofBijective
      (mapπ₀ ((GammaNormalize.quotientMap (PicardGamma.diagram p)).app n))
      (PicardGamma.quotient_weak p hp hm n).bijective_mapπ₀)

theorem components_natural {m n : StableAdams.GammaSpaceHomotopyTheory.FinPt} (f : m ⟶ n)
    (a : (ComponentSegal.functor p hp).obj m) :
    components p hp hm n ((ComponentSegal.functor p hp).map f a) =
      mapπ₀ (PtSSet.toSSet.map ((PicardGamma.gamma p).obj.map f)) (components p hp hm m a) := by
  change (CommaRect.Eb p (CoCart.pt m.n) : SSet.{u}).π₀ at a
  change mapπ₀ _ ((ComponentTransport.fibreEquiv p hp (CoCart.pt n.n))
    ((ComponentTransport.fibreEquiv p hp (CoCart.pt n.n)).symm
      (mapπ₀ ((PicardGamma.diagram p).map f)
        (ComponentTransport.fibreEquiv p hp (CoCart.pt m.n) a)))) = _
  rw [Equiv.apply_symm_apply]
  change mapπ₀ ((GammaNormalize.quotientMap (PicardGamma.diagram p)).app n)
    (mapπ₀ ((PicardGamma.diagram p).map f)
      (ComponentTransport.fibreEquiv p hp (CoCart.pt m.n) a)) =
    mapπ₀ (PtSSet.toSSet.map ((PicardGamma.gamma p).obj.map f))
      (mapπ₀ ((GammaNormalize.quotientMap (PicardGamma.diagram p)).app m)
        (ComponentTransport.fibreEquiv p hp (CoCart.pt m.n) a))
  exact (mapπ₀_comp_apply ((PicardGamma.diagram p).map f)
    ((GammaNormalize.quotientMap (PicardGamma.diagram p)).app n)
    (ComponentTransport.fibreEquiv p hp (CoCart.pt m.n) a)).symm.trans
      ((congrArg (fun g => mapπ₀ g (ComponentTransport.fibreEquiv p hp (CoCart.pt m.n) a))
        ((GammaNormalize.quotientMap (PicardGamma.diagram p)).naturality f)).trans
          (mapπ₀_comp_apply ((GammaNormalize.quotientMap (PicardGamma.diagram p)).app m)
            (PtSSet.toSSet.map ((PicardGamma.gamma p).obj.map f))
            (ComponentTransport.fibreEquiv p hp (CoCart.pt m.n) a)))

theorem components_mul (a b : (CommaRect.Eb p (CoCart.pt 1) : SSet.{u}).π₀) :
    letI := InvertibleComponents.componentMonoid p hp hm
    letI := GammaSpace.piZeroCommMonoid (PicardGamma.gamma p) (PicardSpecial.gamma_special p hp hm)
    components p hp hm (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1) (a * b) =
      components p hp hm (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1) a *
        components p hp hm (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1) b := by
  let F := ComponentSegal.functor p hp
  let hF := ComponentSegal.segal_bijective p hp hm
  obtain ⟨c, ha, hb⟩ := SegalTypes.exists_two F hF a b
  change components p hp hm (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1) (SegalTypes.mul F hF a b) =
    GammaSpace.piZeroMul (PicardSpecial.gamma_special p hp hm) _ _
  rw [SegalTypes.mul_eq F hF c ha hb, components_natural]
  have h0 := components_natural p hp hm (StableAdams.GammaSpaceHomotopyTheory.FinPt.proj 2 0) c
  have h1 := components_natural p hp hm (StableAdams.GammaSpaceHomotopyTheory.FinPt.proj 2 1) c
  rw [ha] at h0
  rw [hb] at h1
  exact (GammaSpace.piZeroMul_piZeroAct_proj (PicardSpecial.gamma_special p hp hm)
    (components p hp hm (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 2) c)).symm.trans
      (congrArg₂ (GammaSpace.piZeroMul (PicardSpecial.gamma_special p hp hm)) h0.symm h1.symm)

def componentMulEquiv :
    letI := InvertibleComponents.componentMonoid p hp hm
    letI := GammaSpace.piZeroCommMonoid (PicardGamma.gamma p) (PicardSpecial.gamma_special p hp hm)
    (CommaRect.Eb p (CoCart.pt 1) : SSet.{u}).π₀ ≃*
      ((PicardGamma.gamma p).level 1).π₀ := by
  letI := InvertibleComponents.componentMonoid p hp hm
  letI := GammaSpace.piZeroCommMonoid (PicardGamma.gamma p) (PicardSpecial.gamma_special p hp hm)
  exact { components p hp hm (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1) with
    map_mul' := components_mul p hp hm }

theorem all_units
    (hu : letI := InvertibleComponents.componentMonoid p hp hm
      ∀ a : (CommaRect.Eb p (CoCart.pt 1) : SSet.{u}).π₀, IsUnit a) :
    letI := GammaSpace.piZeroCommMonoid (PicardGamma.gamma p) (PicardSpecial.gamma_special p hp hm)
    ∀ a : ((PicardGamma.gamma p).level 1).π₀, IsUnit a := by
  let := InvertibleComponents.componentMonoid p hp hm
  let := GammaSpace.piZeroCommMonoid (PicardGamma.gamma p) (PicardSpecial.gamma_special p hp hm)
  intro a
  obtain ⟨b, rfl⟩ := (componentMulEquiv p hp hm).surjective a
  exact (hu b).map (componentMulEquiv p hp hm).toMonoidHom

theorem actual_picard_grouplike :
    let r := InvertiblePresentation.projection p hm
    let hr := InvertiblePresentation.properties p hm
    letI := GammaSpace.piZeroCommMonoid (PicardGamma.gamma r)
      (PicardSpecial.gamma_special r hr.1 hr.2)
    ∀ a : ((PicardGamma.gamma r).level 1).π₀, IsUnit a :=
  all_units (InvertiblePresentation.projection p hm)
    (InvertiblePresentation.properties p hm).1 (InvertiblePresentation.properties p hm).2
    (InvertibleGroupLike.presentation_picard p hm).2.2

end
end StableAdams.PicardGammaSpace.PicardGammaComponents
