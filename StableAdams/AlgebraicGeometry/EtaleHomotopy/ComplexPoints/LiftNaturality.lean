module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.LiftNaturalPairing
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.TautologicalMapNaturality
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.DiscreteMap
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the lift `η̃` in the simplicial complex scheme

For a map `φ : Yo ⟶ Xo` of simplicial complex schemes:

* `setMap_comp`: the singular Čech middle object is strictly functorial,
  `setMap ψ ≫ setMap φ = setMap (ψ ≫ φ)`.
* `ptsMap φ : Yo(ℂ) ⟶ Xo(ℂ)` and `discMap φ : discOver Yo(ℂ) ⟶ discOver Xo(ℂ)`, with
  `discMap φ ≫ tautOver Xo = tautOver Yo ≫ φ`.
* **`etaTildeP_naturality`**: `η̃_Yo ≫ Map(ét_C(Spec ℂ), Sét_C(φ)) = C(φ(ℂ)) ≫ η̃_Xo`, for every
  natural pairing.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory
open MonoidalClosed

namespace StableAdams.EtaleHomotopyType

namespace EtaLift

open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover HoLim StableAdams.ComplexPointsEtaleComparison

section functor

variable {Zo Yo Xo : SimplicialObject (Over SpecC)} (C : SSet.{0} ⥤ SSet.{0})
  [∀ n, IsLocallyNoetherian ((Yo ⋙ Over.forget SpecC).obj (op n))]
  [∀ n, IsLocallyNoetherian ((Zo ⋙ Over.forget SpecC).obj (op n))]

/-- Restriction followed by a map of singular Čech types over a fixed map depends only on the index
functor. -/
lemma setRes_congr {G₁ G₂ : PS ℂ (Xo ⋙ Over.forget SpecC) ⥤ PS ℂ (Zo ⋙ Over.forget SpecC)}
    (h : G₁ = G₂) (χ : Zo ⟶ Xo) (γ₁ : G₁ ⋙ singRetS ℂ Zo ⟶ singRetS ℂ Xo)
    (γ₂ : G₂ ⋙ singRetS ℂ Zo ⟶ singRetS ℂ Xo)
    (h₁ : ∀ a, ∃ c, γ₁.app a = singOver χ _ _ c) (h₂ : ∀ a, ∃ c, γ₂.app a = singOver χ _ _ c) :
    holimRestrict G₁ (singRetS ℂ Zo ⋙ C) ≫ (holim _).map (Functor.whiskerRight γ₁ C) =
      holimRestrict G₂ (singRetS ℂ Zo ⋙ C) ≫ (holim _).map (Functor.whiskerRight γ₂ C) := by
  subst h
  have : γ₁ = γ₂ := NatTrans.ext (funext fun a => by
    obtain ⟨c, hc⟩ := h₁ a
    obtain ⟨c', hc'⟩ := h₂ a
    rw [hc, hc', Subsingleton.elim c c'])
  rw [this]

lemma fgt_comp (ψ : Zo ⟶ Yo) (φ : Yo ⟶ Xo) : fgt (ψ ≫ φ) = fgt ψ ≫ fgt φ := by
  ext n : 2
  rfl

/-- **Strict functoriality of the singular Čech middle object.** -/
theorem setMap_comp (ψ : Zo ⟶ Yo) (φ : Yo ⟶ Xo) :
    setMap (Ω := ℂ) ψ C ≫ setMap φ C = setMap (ψ ≫ φ) C := by
  rw [setMap, setMap, setMap, Category.assoc, ← Category.assoc ((holim _).map _),
    ← holimRestrict_naturality, Category.assoc, ← Category.assoc (holimRestrict _ _),
    ← holimRestrict_comp, ← CategoryTheory.Functor.map_comp]
  have e : Functor.whiskerLeft (pullS (fgt φ)) (Functor.whiskerRight (singBetaS (Ω := ℂ) ψ) C) ≫
      Functor.whiskerRight (singBetaS φ) C =
      Functor.whiskerRight (Functor.whiskerLeft (pullS (fgt φ)) (singBetaS ψ) ≫ singBetaS φ) C := by
    ext a : 2
    simp
  rw [e]
  refine setRes_congr C ((pullS_comp (fgt φ) (fgt ψ)).trans (by rw [fgt_comp])) (ψ ≫ φ) _ _
    (fun a => ⟨_, singOver_comp_singOver φ _ _ ψ _ _ _⟩) (fun a => ⟨_, rfl⟩)

end functor

variable {Yo Xo : SimplicialObject (Over SpecC)} (φ : Yo ⟶ Xo)

lemma fgt_piX : fgt φ ≫ piX Xo = piX Yo := by
  ext n : 2
  exact Over.w (φ.app n)

/-- The map of complex points induced by `φ`. -/
def ptsMap : pts Yo ⟶ pts Xo :=
  complexPointsMap (k := ℂ) (fgt φ) (fgt_piX φ)

/-- The induced map of discrete models over `Spec ℂ`. -/
def discMap : discOver (pts Yo) ⟶ discOver (pts Xo) where
  app n := Over.homMk ((discreteFunctor ℂ).map ((ptsMap φ).app n)) (by
    refine Sigma.hom_ext _ _ fun s => ?_
    change Sigma.ι (fun _ : (pts Yo).obj n => Spec (.of ℂ)) s ≫ (discreteFunctor ℂ).map _ ≫
        Sigma.desc (fun _ : (pts Xo).obj n => 𝟙 (Spec (.of ℂ))) =
      Sigma.ι (fun _ : (pts Yo).obj n => Spec (.of ℂ)) s ≫ Sigma.desc (fun _ => 𝟙 (Spec (.of ℂ)))
    rw [ι_discreteFunctor_map_assoc, Sigma.ι_desc, Sigma.ι_desc])
  naturality _ _ α := Over.OverMorphism.ext
    ((Functor.whiskerRight (ptsMap φ) (discreteFunctor ℂ)).naturality α)

lemma fgt_discMap : fgt (discMap φ) = Functor.whiskerRight (ptsMap φ) (discreteFunctor ℂ) := rfl

lemma discMap_tautOver : discMap φ ≫ tautOver Xo = tautOver Yo ≫ φ := by
  ext n : 2
  exact congrArg (fun f => NatTrans.app f n) (taut_naturality (k := ℂ) (fgt φ) (fgt_piX φ))

variable (C : SSet.{0} ⥤ SSet.{0}) (P : NaturalPairing C)
  [∀ n, IsLocallyNoetherian ((Yo ⋙ Over.forget SpecC).obj (op n))]

/-- `α` on the discrete models is natural. -/
lemma alphaDiscIso_inv_setMap :
    (alphaDiscIso (pts Yo) C).inv ≫ setMap (Ω := ℂ) (discMap φ) C =
      etMap C (fgt (discMap φ)) ≫ (alphaDiscIso (pts Xo) C).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, alphaDiscIso_hom, alphaDiscIso_hom,
    setMap_alphaC]

/-- The discrete pairing is natural. -/
lemma pairDiscP_naturality :
    pairDiscP C P (pts Yo) ≫ etMap C (fgt (discMap φ)) =
      (_ ◁ SSet.uliftFunctor.map (C.map (ptsMap φ))) ≫ pairDiscP C P (pts Xo) := by
  have hnat := etDiscreteIso_naturality (k := ℂ) (Ω := ℂ) C
    (Functor.whiskerRight (ptsMap φ) (discreteFunctor ℂ)) (egal ℂ ℂ ◁ ptsMap φ)
    (tupleMap_discreteFunctor _)
  have h2 : (etDiscreteIso (k := ℂ) (Ω := ℂ) C (pts Yo)).inv ≫
      etMap C (Functor.whiskerRight (ptsMap φ) (discreteFunctor ℂ)) =
      SSet.uliftFunctor.map (C.map (egal ℂ ℂ ◁ ptsMap φ)) ≫ (etDiscreteIso C _).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have h3 : SSet.uliftFunctor.map (P.μ (egal ℂ ℂ) (pts Yo)) ≫
      SSet.uliftFunctor.map (C.map (egal ℂ ℂ ◁ ptsMap φ)) =
      SSet.uliftFunctor.map (C.map (𝟙 (egal ℂ ℂ)) ⊗ₘ C.map (ptsMap φ)) ≫
        SSet.uliftFunctor.map (P.μ _ _) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, ← id_tensorHom,
      P.naturality]
  have hpre : ((etSpecIso (k := ℂ) (Ω := ℂ) C).hom ▷ SSet.uliftFunctor.{1, 0}.obj
        (C.obj (pts Yo))) ≫
      (SSet.uliftFunctor.{1, 0}.map (C.map (𝟙 (egal ℂ ℂ))) ⊗ₘ
        SSet.uliftFunctor.{1, 0}.map (C.map (ptsMap φ))) =
      (_ ◁ SSet.uliftFunctor.{1, 0}.map (C.map (ptsMap φ))) ≫ ((etSpecIso C).hom ▷ _) := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, id_tensorHom,
      whisker_exchange]
  have key : (SSet.uliftFunctor.map (P.μ (egal ℂ ℂ) (pts Yo)) ≫
      (etDiscreteIso (k := ℂ) (Ω := ℂ) C (pts Yo)).inv) ≫ etMap C (fgt (discMap φ)) =
      SSet.uliftFunctor.map (C.map (𝟙 (egal ℂ ℂ)) ⊗ₘ C.map (ptsMap φ)) ≫
        SSet.uliftFunctor.map (P.μ _ _) ≫ (etDiscreteIso C (pts Xo)).inv := by
    rw [Category.assoc]
    erw [h2]
    erw [reassoc_of% h3]
    rfl
  unfold pairDiscP
  simp only [Category.assoc]
  erw [key, reassoc_of% (uliftTensorIso_naturality _ _), reassoc_of% hpre]
  rfl

variable [∀ n, IsLocallyNoetherian ((Xo ⋙ Over.forget SpecC).obj (op n))]

/-- **Naturality of the lift `η̃`.** -/
theorem etaTildeP_naturality :
    etaTildeP Yo C P ≫ (ihom _).map (setMap (Ω := ℂ) φ C) =
      SSet.uliftFunctor.map (C.map (ptsMap φ)) ≫ etaTildeP Xo C P := by
  rw [etaTildeP, etaTildeP, ← curry_natural_right, ← curry_natural_left]
  apply congrArg curry
  have h1 : setMap (Ω := ℂ) (tautOver Yo) C ≫ setMap φ C =
      setMap (discMap φ) C ≫ setMap (tautOver Xo) C := by
    rw [setMap_comp, setMap_comp, discMap_tautOver]
  unfold pairSetP
  simp only [Category.assoc]
  erw [h1, reassoc_of% (alphaDiscIso_inv_setMap φ C), reassoc_of% (pairDiscP_naturality φ C P)]

end EtaLift

end StableAdams.EtaleHomotopyType
