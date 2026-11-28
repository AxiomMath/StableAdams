module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.Discrete
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.GaloisAction.Equivariance
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.TrivialIndexRestriction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps of homotopy-limit étale types of trivial poset models

When `P(X)` and `P(Y)` have one object, `ét_C(φ)` becomes, under evaluation, `C` applied to the
induced map of rigid Čech types. For `Spec k` and for discrete simplicial schemes these maps are
computed explicitly on `EGal` and on `EGal ⊗ X`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory

namespace StableAdams.EtaleHomotopyType

open StableAdams.AlgebraicPermutativeCategories HoLim

variable {Ω : Type u} [Field Ω] (C : SSet.{u} ⥤ SSet.{u})

/-- `ét_C(φ)` between trivial poset models, after evaluation. -/
lemma etMap_evalH {X Y : SimplicialObject Scheme.{u}} [Unique (PS Ω X)] [Unique (PS Ω Y)]
    [∀ n, IsLocallyNoetherian (Y.obj (op n))] (φ : Y ⟶ X) :
    etMap C φ ≫ evalH (retS Ω X ⋙ C) =
      evalH (retS Ω Y ⋙ C) ≫ SSet.uliftFunctor.map (C.map
        ((retS Ω Y).map (uMap ((pullS φ).obj default)) ≫ (betaS φ).app default)) := by
  rw [etMap, Category.assoc, evalH_map, ← Category.assoc, evalH_restrict, Category.assoc,
    ← CategoryTheory.Functor.map_comp]
  congr 2
  exact (C.map_comp _ _).symm

lemma isOver_etMap_comp {X Y : SimplicialObject Scheme.{u}} [Unique (PS Ω X)] [Unique (PS Ω Y)]
    [∀ n, IsLocallyNoetherian (Y.obj (op n))] (φ : Y ⟶ X) :
    SimplicialRigidCover.IsOver φ
      ((retS Ω Y).map (uMap ((pullS φ).obj default)) ≫ (betaS φ).app default) := by
  have := (SimplicialRigidCover.isOver_map
    ((fromSkeleton _).map (uMap (J := PS Ω Y) ((pullS φ).obj default)))).comp
      (isOver_betaS φ default)
  exact isOver_of_eq' (Category.id_comp φ) this

section discrete

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **Equivariance of `ét_C(X_k) ≅ C(EGal ⊗ X)`.** -/
lemma etDiscreteIso_naturality {P Q : SSet.{u}}
    (χ : discreteSimplicial k P ⟶ discreteSimplicial k Q) (M : egal k Ω ⊗ P ⟶ egal k Ω ⊗ Q)
    (hM : tupleMap k Ω χ ≫ (tupleSSetIso Q).hom = (tupleSSetIso P).hom ≫ M) :
    etMap C χ ≫ (etDiscreteIso (Ω := Ω) C Q).hom =
      (etDiscreteIso C P).hom ≫ SSet.uliftFunctor.map (C.map M) := by
  obtain ⟨h, hm⟩ := isOver_etMap_comp (Ω := Ω) χ
  have key := retOver_discrete χ _ _ h
  rw [← hm] at key
  have key' : ((retS Ω (discreteSimplicial k P)).map (uMap ((pullS χ).obj default)) ≫
      (betaS χ).app default) ≫ (rigidCechType_discrete_iso Q _).hom =
      (rigidCechType_discrete_iso P _).hom ≫ M := by
    rw [rigidCechType_discrete_iso, rigidCechType_discrete_iso, Iso.trans_hom, Iso.trans_hom,
      ← Category.assoc, key, Category.assoc, hM, Category.assoc]
  simp only [etDiscreteIso, Iso.trans_hom, holimTrivialIso_hom, ← Category.assoc, etMap_evalH,
    Functor.mapIso_hom]
  rw [Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, key']

end discrete

end StableAdams.EtaleHomotopyType
