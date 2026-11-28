module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.Functoriality
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCech.SpecField
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.TautologicalMap
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.Discrete
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The discrete simplicial scheme of complex points and `α̃`

Let `Xo` be a simplicial complex scheme and `P = Xo(ℂ)` its simplicial set of complex points
(`pts`). The comparison `η = etaH : C(P) ⟶ Map(ét_C(Spec ℂ), ét_C(Xo))` is adjoint to the composite
`ét_C(Spec ℂ) ⊗ C(P) ⟶ ét_C(P_ℂ) ⟶ ét_C(Xo)`, where `P_ℂ = ∐_P Spec ℂ` is the discrete simplicial
scheme and the last map is induced by the tautological map `taut : P_ℂ ⟶ Xo`.

* `discOver P`: the discrete simplicial scheme `P_ℂ` over `Spec ℂ`, with every term étale over `ℂ`;
  `tautOver : discOver P ⟶ Xo`.
* `isIso_alphaC_disc`: on `P_ℂ` the map `α : Sét_C(P_ℂ) ⟶ ét_C(P_ℂ)` is an isomorphism of
  simplicial sets (`alphaDiscIso`). Each component map `singCech ⟶ rigidCechType` is an
  isomorphism, since singular simplices of a discrete space are constant
  (`AnalyticMiddle.isIso_singCechComp_app`).
* `alphaTilde`: `α̃ = Map(ét_C(Spec ℂ), α)`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory
open MonoidalClosed

namespace StableAdams.EtaleHomotopyType

namespace EtaLift

open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover HoLim

variable (Xo : SimplicialObject (Over SpecC))

/-- The structure map of the underlying simplicial scheme to the constant `Spec ℂ`. -/
def piX : Xo ⋙ Over.forget SpecC ⟶ (SimplicialObject.const Scheme.{0}).obj (Spec (.of ℂ)) where
  app n := (Xo.obj n).hom
  naturality _ _ f := by
    simp only [Functor.comp_map, Over.forget_map, Functor.const_obj_map]
    exact Over.w (Xo.map f)

/-- The simplicial set `Xo(ℂ)` of complex points. -/
abbrev pts : SSet.{0} := complexPoints ℂ (Xo ⋙ Over.forget SpecC) (piX Xo)

variable (P : SSet.{0})

/-- The discrete simplicial scheme `∐_P Spec ℂ` over `Spec ℂ`. -/
def discOver : SimplicialObject (Over SpecC) where
  obj n := Over.mk (Sigma.desc fun _ : P.obj n => 𝟙 (Spec (.of ℂ)) :
    (discreteSimplicial ℂ P).obj n ⟶ SpecC)
  map {m n} α := Over.homMk ((discreteSimplicial ℂ P).map α) (by
    refine Sigma.hom_ext _ _ fun s => ?_
    change Sigma.ι (fun _ : P.obj m => Spec (.of ℂ)) s ≫ (discreteFunctor ℂ).map (P.map α) ≫
        Sigma.desc (fun _ : P.obj n => 𝟙 (Spec (.of ℂ))) =
      Sigma.ι (fun _ : P.obj m => Spec (.of ℂ)) s ≫ Sigma.desc (fun _ : P.obj m => 𝟙 (Spec (.of ℂ)))
    rw [ι_discreteFunctor_map_assoc, Sigma.ι_desc, Sigma.ι_desc])
  map_id n := Over.OverMorphism.ext ((discreteSimplicial ℂ P).map_id n)
  map_comp α β := Over.OverMorphism.ext ((discreteSimplicial ℂ P).map_comp α β)

lemma discOver_forget : discOver P ⋙ Over.forget SpecC = discreteSimplicial ℂ P := rfl

instance discOver_etale (n : SimplexCategoryᵒᵖ) : Etale ((discOver P).obj n).hom := by
  change Etale (Sigma.desc fun _ : P.obj n => 𝟙 (Spec (.of ℂ)))
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale)
  exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun _ => inferInstance

instance discOver_noeth (n : SimplexCategoryᵒᵖ) :
    IsLocallyNoetherian ((discOver P ⋙ Over.forget SpecC).obj n) :=
  inferInstanceAs (IsLocallyNoetherian (discreteScheme ℂ (P.obj n)))

instance discOver_noeth' (n : SimplexCategory) :
    IsLocallyNoetherian ((discOver P ⋙ Over.forget SpecC).obj (op n)) :=
  inferInstanceAs (IsLocallyNoetherian (discreteScheme ℂ (P.obj (op n))))

/-- The tautological map `∐_{Xo(ℂ)} Spec ℂ ⟶ Xo` over `Spec ℂ`. -/
def tautOver : discOver (pts Xo) ⟶ Xo where
  app n := Over.homMk ((taut (Xo ⋙ Over.forget SpecC) (piX Xo)).app n) (by
    refine Sigma.hom_ext _ _ fun s => ?_
    change Sigma.ι (fun _ : (pts Xo).obj n => Spec (.of ℂ)) s ≫
        Sigma.desc (fun s : (pts Xo).obj n => s.1) ≫ (Xo.obj n).hom =
      Sigma.ι (fun _ : (pts Xo).obj n => Spec (.of ℂ)) s ≫
        Sigma.desc (fun _ : (pts Xo).obj n => 𝟙 (Spec (.of ℂ)))
    rw [Sigma.ι_desc_assoc, Sigma.ι_desc]
    exact s.2)
  naturality _ _ α := Over.OverMorphism.ext ((taut (Xo ⋙ Over.forget SpecC) (piX Xo)).naturality α)

lemma fgt_tautOver : fgt (tautOver Xo) = taut (Xo ⋙ Over.forget SpecC) (piX Xo) := rfl

variable (C : SSet.{0} ⥤ SSet.{0})

/-- **On the discrete model, `α` is an isomorphism of simplicial sets.** -/
theorem isIso_alphaC_disc : IsIso (alphaC ℂ C (discOver P)) := by
  have : ∀ U, IsIso ((singCechComp (Xo := discOver P)).app U) :=
    AnalyticMiddle.isIso_singCechComp_app (discOver P) (fun n => inferInstance)
  have : ∀ a, IsIso ((Functor.whiskerRight (Functor.whiskerLeft (fromSkeleton _)
      (singCechComp (Ω := ℂ) (Xo := discOver P))) C).app a) := fun a => by
    dsimp only [Functor.whiskerRight_app, Functor.whiskerLeft_app]
    infer_instance
  have : IsIso (Functor.whiskerRight (Functor.whiskerLeft (fromSkeleton _)
      (singCechComp (Ω := ℂ) (Xo := discOver P))) C) :=
    NatIso.isIso_of_isIso_app _
  exact Functor.map_isIso _ _

/-- `α` on the discrete model, as an isomorphism. -/
def alphaDiscIso : setC ℂ C (discOver P) ≅ etC ℂ C (discOver P ⋙ Over.forget SpecC) :=
  @asIso _ _ _ _ (alphaC ℂ C (discOver P)) (isIso_alphaC_disc P C)

lemma alphaDiscIso_hom : (alphaDiscIso P C).hom = alphaC ℂ C (discOver P) := rfl

variable [C.LaxMonoidal]

/-- `α̃ = Map(ét_C(Spec ℂ), α)`. -/
def alphaTilde : (ihom (etC ℂ C (constSpec ℂ))).obj (setC ℂ C Xo) ⟶
    (ihom (etC ℂ C (constSpec ℂ))).obj (etC ℂ C (Xo ⋙ Over.forget SpecC)) :=
  (ihom _).map (alphaC ℂ C Xo)

end EtaLift

end StableAdams.EtaleHomotopyType
