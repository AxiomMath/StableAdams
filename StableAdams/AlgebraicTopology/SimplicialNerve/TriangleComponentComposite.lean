module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Triangle
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-!
# Triangles of a coherent nerve compose in components (enriched, universe-general)

For any simplicial category `O` (`O : Type u`, hom simplicial sets in `SSet.{v}`) and a `2`-simplex `σ`
of `N_hc O`, the image under `σ` of the inclusion of paths `{0, 2} ⊆ {0, 1, 2}` is an actual edge of
`O(σ 0, σ 2)` from the long-face vertex to the composite of the two short-face vertices
(`face_joined`). This is the universe-general (objects and homs in different universes) version of
`CoherentNerveDwyerKanRecognition.face_joined`, which is stated for Mathlib simplicial categories with `C : Type u`,
`Category.{u} C`.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory SimplicialThickening

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.CoherentNerveTriangleComposite.Face

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve

variable {O : Type u} [EnrichedCategory SSet.{v} O]

/-- `0, 1 ∈ T[1]`. -/
abbrev s0 : Binerve.T.{v} 1 := ⟨⟨0⟩⟩
abbrev s1 : Binerve.T.{v} 1 := ⟨⟨1⟩⟩

/-- The full path of `T[1]`. -/
def Q01 : s0.{v} ⟶ s1 :=
  ⟨Set.univ, trivial, trivial, fun k _ => Fin.zero_le k.down,
    fun k _ => by have := k.down.isLt; change k.down.val ≤ 1; omega⟩

/-- Its vertex. -/
def q01 : (EnrichedCategory.Hom (V := SSet.{v}) s0.{v} s1).obj (op ⦋0⦌) := ComposableArrows.mk₀ Q01

/-- **The arrow vertex of a `1`-simplex of `N_hc O`.** -/
abbrev av (G : (hcNerve.{v, u} O).obj (op ⦋1⦌)) :
    (EnrichedCategory.Hom (V := SSet.{v}) ((G : EnrichedFunctor SSet.{v} (Binerve.T.{v} 1) O).obj s0)
      ((G : EnrichedFunctor SSet.{v} (Binerve.T.{v} 1) O).obj s1)).obj (op ⦋0⦌) :=
  ((G : EnrichedFunctor SSet.{v} (Binerve.T.{v} 1) O).map s0 s1).app _ q01

/-- The image path of a face map. -/
abbrev dmap (i : Fin 3) : ULift.{v} (Fin 2) →o ULift.{v} (Fin 3) := (SimplexCategory.δ i).toOrderHom.uliftMap

/-- The image path of a face map. -/
abbrev qf (i : Fin 3) :
    (functor (dmap.{v} i)).obj (s0 : SimplicialThickening (ULift.{v} (Fin 2))) ⟶ (functor (dmap.{v} i)).obj s1 :=
  (functorMap (dmap.{v} i) s0 s1).obj Q01.{v}

/-- **Triangles compose in components**: for a `2`-simplex `σ` of `N_hc O`, the image of
`{0, 2} ⊆ {0, 1, 2}` is an actual edge of `O(σ 0, σ 2)` from the long-face vertex to the composite of
the two short-face vertices. -/
theorem face_joined (σ : (hcNerve.{v, u} O).obj (op ⦋2⦌)) :
    StandardLocalizationComparison.CohNerve.Joined (av ((hcNerve.{v, u} O).δ 1 σ))
      (lcomp 0 (av ((hcNerve.{v, u} O).δ 2 σ)) (av ((hcNerve.{v, u} O).δ 0 σ))) := by
  let σ' : EnrichedFunctor SSet.{v} (Binerve.T.{v} 2) O := σ
  have hsub : (qf.{v} 1).I ⊆ (qf.{v} 2 ≫ qf.{v} 0).I := by
    rintro _ ⟨⟨k⟩, -, rfl⟩
    fin_cases k
    · exact Or.inl ⟨⟨0⟩, trivial, rfl⟩
    · exact Or.inr ⟨⟨1⟩, trivial, rfl⟩
  let φ : qf.{v} 1 ⟶ qf.{v} 2 ≫ qf.{v} 0 := ⟨⟨⟨hsub⟩⟩⟩
  have key : ∀ (i : Fin 2) (ψ : (EnrichedCategory.Hom (V := SSet.{v}) (⟨⟨0⟩⟩ : Binerve.T.{v} 2) ⟨⟨2⟩⟩).obj (op ⦋1⦌)),
      (EnrichedCategory.Hom (V := SSet.{v}) (σ'.obj ⟨⟨0⟩⟩) (σ'.obj ⟨⟨2⟩⟩)).δ i ((σ'.map _ _).app _ ψ) =
        (σ'.map _ _).app _ ((EnrichedCategory.Hom (V := SSet.{v}) (⟨⟨0⟩⟩ : Binerve.T.{v} 2) ⟨⟨2⟩⟩).δ i ψ) :=
    fun i ψ => (NatTrans.naturality_apply (σ'.map _ _) _ ψ).symm
  refine ⟨(σ'.map _ _).app (op ⦋1⦌) (ComposableArrows.mk₁ φ), ?_, ?_⟩
  · refine (key 1 _).trans ?_
    change _ = (σ'.map _ _).app _ ((nerveMap (functorMap (dmap.{v} 1) s0 s1)).app _ q01)
    congr 1
    exact ComposableArrows.ext₀ rfl
  · refine (key 0 _).trans ?_
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (σ'.map_comp
      (⟨⟨0⟩⟩ : Binerve.T.{v} 2) ⟨⟨1⟩⟩ ⟨⟨2⟩⟩) (op ⦋0⦌))
      (show ((EnrichedCategory.Hom (V := SSet.{v}) (⟨⟨0⟩⟩ : Binerve.T.{v} 2) ⟨⟨1⟩⟩) ⊗
        (EnrichedCategory.Hom (V := SSet.{v}) (⟨⟨1⟩⟩ : Binerve.T.{v} 2) ⟨⟨2⟩⟩)).obj (op ⦋0⦌) from
        (ComposableArrows.mk₀ (qf.{v} 2), ComposableArrows.mk₀ (qf.{v} 0)))
    refine Eq.trans ?_ h
    change (σ'.map _ _).app _ _ = (σ'.map _ _).app _ _
    congr 1
    exact ComposableArrows.ext₀ rfl

/-- **Degenerate `1`-simplices have identity arrow vertex.** -/
theorem av_degen (x : (hcNerve.{v, u} O).obj (op ⦋0⦌)) :
    av ((hcNerve.{v, u} O).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) =
      lid 0 ((x : EnrichedFunctor SSet.{v} (Binerve.T.{v} 0) O).obj ⟨⟨0⟩⟩) := by
  have hp : ((SimplicialThickening.functor (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap).map s0 s1).app
      (op ⦋0⦌) q01 = (eId SSet.{v} (⟨⟨0⟩⟩ : Binerve.T.{v} 0)).app (op ⦋0⦌) PUnit.unit := by
    have hs := StandardLocalizationComparison.CohNerve.fin1_path_subsingleton.{v} ⟨⟨0⟩⟩ ⟨⟨0⟩⟩
    exact ComposableArrows.ext₀ (@Subsingleton.elim _ hs _ _)
  change ((x : EnrichedFunctor SSet.{v} (Binerve.T.{v} 0) O).map _ _).app _
    (((SimplicialThickening.functor (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap).map s0 s1).app
      (op ⦋0⦌) q01) = _
  rw [hp]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    ((x : EnrichedFunctor SSet.{v} (Binerve.T.{v} 0) O).map_id ⟨⟨0⟩⟩) (op ⦋0⦌)) PUnit.unit

end StableAdams.GammaSpaceHomotopyTheory.CoherentNerveTriangleComposite.Face
