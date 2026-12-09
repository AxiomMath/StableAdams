module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Limits
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.DirectedSystemTransitions
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Limits
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Colimits of Segal spectra

Evaluation on the finite simplicial spheres preserves colimits, and spectrum
levels jointly reflect them. This is the universe-polymorphic version of the
universe-zero colimit argument.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory
noncomputable section
universe u
set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- Evaluation on the degree-`k` finite sphere, followed by simplicial evaluation. -/
abbrev evNK (n : ℕ) (k : SimplexCategoryᵒᵖ) : GammaSpace.{u} ⥤ Pointed.{u} :=
  IsReduced.{u}.ι ⋙ (evaluation FinPt PtSSet.{u}).obj ((sphere n).obj k) ⋙
    (evaluation _ _).obj k

/-- The degreewise Segal evaluation is this composite of evaluations. -/
def nablaLevelEvIso (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    nablaFunctor.{u} ⋙ Spectrum.level.{u} n ⋙ (evaluation _ _).obj k ≅ evNK n k :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

instance evNK_preserves (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    PreservesColimitsOfSize.{u, u} (evNK.{u} n k) := by
  unfold evNK
  infer_instance

instance nablaLevel_preserves (n : ℕ) (J : Type) [SmallCategory J] :
    PreservesColimitsOfShape J (nablaFunctor.{u} ⋙ Spectrum.level.{u} n) := by
  constructor
  intro K
  constructor
  intro c hc
  refine ⟨evaluationJointlyReflectsColimits _ fun k => ?_⟩
  have h := isColimitOfPreserves (evNK n k) hc
  exact IsColimit.mapCoconeEquiv (nablaLevelEvIso n k).symm h

/-- The levelwise colimit construction makes spectrum levels jointly reflective. -/
def isColimitOfLevels {J : Type} [SmallCategory J] {F : J ⥤ Spectrum.{u}}
    (c : Cocone F) (h : ∀ n, IsColimit ((Spectrum.level n).mapCocone c)) :
    IsColimit c := by
  let L := Spectrum.colimitCoconeIsColimit F
  let d := L.desc c
  have hd : ∀ n, IsIso (d.f n) := fun n => by
    have e : (Spectrum.level n).map d =
        ((Spectrum.levelColimitCoconeIsColimit F n).coconePointUniqueUpToIso (h n)).hom :=
      (Spectrum.levelColimitCoconeIsColimit F n).hom_ext fun j => by
        rw [IsColimit.comp_coconePointUniqueUpToIso_hom]
        change (Spectrum.level n).map ((Spectrum.colimitCocone F).ι.app j) ≫
          (Spectrum.level n).map d = (Spectrum.level n).map (c.ι.app j)
        rw [← Functor.map_comp]
        exact congrArg (Spectrum.level n).map (L.fac c j)
    change IsIso ((Spectrum.level n).map d)
    rw [e]
    infer_instance
  have : IsIso d := StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris.isIso_of_level d hd
  exact IsColimit.ofIsoColimit L (Cocone.ext (asIso d) fun j => L.fac c j)

instance nabla_preserves (J : Type) [SmallCategory J] :
    PreservesColimitsOfShape J nablaFunctor.{u} := by
  constructor
  intro K
  constructor
  intro c hc
  exact ⟨isColimitOfLevels _ fun n =>
    isColimitOfPreserves (nablaFunctor.{u} ⋙ Spectrum.level.{u} n) hc⟩

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
