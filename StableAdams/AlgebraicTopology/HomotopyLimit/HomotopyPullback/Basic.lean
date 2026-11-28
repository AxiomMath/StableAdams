module

public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
public import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Derived pullbacks: generic and simplicial conventions

In a model category with finite limits
and chosen functorial (trivial cofibration, fibration) factorizations `F`, for a cospan
`A --a--> D <--b-- B`, factor `b = p_b ∘ j_b` through `B^f` and put `A ×ʰ_D B = A ×_D B^f`
(`hPullback`). A strict square with corner `P` has the comparison `P ⟶ A ×ʰ_D B` determined by
`P ⟶ A` and `j_b ∘ (P ⟶ B)` (`comparison`); the square is homotopy cartesian when this
comparison is a weak equivalence (`IsHomotopyCartesian`). A map of cospans induces the
comparison map through the chosen arrow-functor factorization (`hPullbackMap`), compatibly with
comparisons (`comparison_hPullbackMap`) and functorially (`hPullbackMap_id`, `hPullbackMap_comp`).
No independence or invariance is part of the definitions.

The same for `SSet.{u}` with the selected
Kan–Quillen weak equivalences and the specified small-object (anodyne, Kan fibration)
factorization `sSetFact`, with pointwise pullbacks of simplicial sets; derived fibres use
`A = Δ[0]` with an indicated vertex (`sSetHFiber`).
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Simplicial

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

section Generic

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  (F : FunctorialFactorizationData (trivialCofibrations C) (fibrations C))

/-- The fibrant replacement `B^f` of `b : B ⟶ D` over `D`. -/
noncomputable abbrev fibRep {B D : C} (b : B ⟶ D) : C := (F.factorizationData b).Z

/-- `j_b : B ⟶ B^f`, a trivial cofibration. -/
noncomputable abbrev fibRepI {B D : C} (b : B ⟶ D) : B ⟶ fibRep F b := (F.factorizationData b).i

/-- `p_b : B^f ⟶ D`, a fibration. -/
noncomputable abbrev fibRepP {B D : C} (b : B ⟶ D) : fibRep F b ⟶ D := (F.factorizationData b).p

@[reassoc (attr := simp)]
lemma fibRep_fac {B D : C} (b : B ⟶ D) : fibRepI F b ≫ fibRepP F b = b :=
  (F.factorizationData b).fac

lemma trivialCofibration_fibRepI {B D : C} (b : B ⟶ D) :
    trivialCofibrations C (fibRepI F b) := (F.factorizationData b).hi

lemma fibration_fibRepP {B D : C} (b : B ⟶ D) : fibrations C (fibRepP F b) :=
  (F.factorizationData b).hp

/-- **The homotopy pullback** `A ×ʰ_D B = A ×_D B^f`. -/
noncomputable abbrev hPullback {A B D : C} (a : A ⟶ D) (b : B ⟶ D) : C :=
  pullback a (fibRepP F b)

/-- **The comparison** from a strict square `P ⟶ A`, `P ⟶ B` over the cospan: the map with
components `P ⟶ A` and `j_b ∘ (P ⟶ B)`. -/
noncomputable def comparison {A B D P : C} (a : A ⟶ D) (b : B ⟶ D) (pa : P ⟶ A) (pb : P ⟶ B)
    (w : pa ≫ a = pb ≫ b) : P ⟶ hPullback F a b :=
  pullback.lift pa (pb ≫ fibRepI F b) (by simp [w])

@[reassoc (attr := simp)]
lemma comparison_fst {A B D P : C} (a : A ⟶ D) (b : B ⟶ D) (pa : P ⟶ A) (pb : P ⟶ B)
    (w : pa ≫ a = pb ≫ b) : comparison F a b pa pb w ≫ pullback.fst _ _ = pa :=
  by unfold comparison; exact pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma comparison_snd {A B D P : C} (a : A ⟶ D) (b : B ⟶ D) (pa : P ⟶ A) (pb : P ⟶ B)
    (w : pa ≫ a = pb ≫ b) : comparison F a b pa pb w ≫ pullback.snd _ _ = pb ≫ fibRepI F b :=
  by unfold comparison; exact pullback.lift_snd _ _ _

/-- **Homotopy cartesian squares**: the particular comparison is an (old) weak equivalence. -/
def IsHomotopyCartesian {A B D P : C} (a : A ⟶ D) (b : B ⟶ D) (pa : P ⟶ A) (pb : P ⟶ B)
    (w : pa ≫ a = pb ≫ b) : Prop :=
  weakEquivalences C (comparison F a b pa pb w)

/-- **The map of homotopy pullbacks induced by a map of cospans**, through the chosen
arrow-functor factorization. -/
noncomputable def hPullbackMap {A B D A' B' D' : C} (a : A ⟶ D) (b : B ⟶ D) (a' : A' ⟶ D')
    (b' : B' ⟶ D') (αA : A ⟶ A') (αB : B ⟶ B') (αD : D ⟶ D') (wa : a ≫ αD = αA ≫ a')
    (wb : b ≫ αD = αB ≫ b') : hPullback F a b ⟶ hPullback F a' b' :=
  pullback.map a (fibRepP F b) a' (fibRepP F b') αA
    (F.mapZ (CategoryTheory.Arrow.homMk αB αD wb.symm : CategoryTheory.Arrow.mk b ⟶ CategoryTheory.Arrow.mk b')) αD wa
    (F.mapZ_p (f := b) (g := b') (CategoryTheory.Arrow.homMk αB αD wb.symm)).symm

@[reassoc (attr := simp)]
lemma hPullbackMap_fst {A B D A' B' D' : C} (a : A ⟶ D) (b : B ⟶ D) (a' : A' ⟶ D')
    (b' : B' ⟶ D') (αA : A ⟶ A') (αB : B ⟶ B') (αD : D ⟶ D') (wa : a ≫ αD = αA ≫ a')
    (wb : b ≫ αD = αB ≫ b') :
    hPullbackMap F a b a' b' αA αB αD wa wb ≫ pullback.fst _ _ = pullback.fst _ _ ≫ αA :=
  by unfold hPullbackMap; exact pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma hPullbackMap_snd {A B D A' B' D' : C} (a : A ⟶ D) (b : B ⟶ D) (a' : A' ⟶ D')
    (b' : B' ⟶ D') (αA : A ⟶ A') (αB : B ⟶ B') (αD : D ⟶ D') (wa : a ≫ αD = αA ≫ a')
    (wb : b ≫ αD = αB ≫ b') :
    hPullbackMap F a b a' b' αA αB αD wa wb ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ F.mapZ (CategoryTheory.Arrow.homMk αB αD wb.symm : CategoryTheory.Arrow.mk b ⟶ CategoryTheory.Arrow.mk b') :=
  by unfold hPullbackMap; exact pullback.lift_snd _ _ _

/-- The induced map is compatible with the comparisons of strict squares. -/
lemma comparison_hPullbackMap {A B D P A' B' D' P' : C} (a : A ⟶ D) (b : B ⟶ D) (pa : P ⟶ A)
    (pb : P ⟶ B) (w : pa ≫ a = pb ≫ b) (a' : A' ⟶ D') (b' : B' ⟶ D') (pa' : P' ⟶ A')
    (pb' : P' ⟶ B') (w' : pa' ≫ a' = pb' ≫ b') (αA : A ⟶ A') (αB : B ⟶ B') (αD : D ⟶ D')
    (αP : P ⟶ P') (wa : a ≫ αD = αA ≫ a') (wb : b ≫ αD = αB ≫ b')
    (hA : pa ≫ αA = αP ≫ pa') (hB : pb ≫ αB = αP ≫ pb') :
    comparison F a b pa pb w ≫ hPullbackMap F a b a' b' αA αB αD wa wb =
      αP ≫ comparison F a' b' pa' pb' w' := by
  apply pullback.hom_ext
  · simp [hA]
  · simp only [Category.assoc, hPullbackMap_snd, comparison_snd_assoc, comparison_snd]
    rw [fibRepI, fibRepI, FunctorialFactorizationData.i_mapZ, ← Category.assoc]
    change (pb ≫ αB) ≫ _ = _
    rw [hB, Category.assoc]

lemma hPullbackMap_id {A B D : C} (a : A ⟶ D) (b : B ⟶ D) :
    hPullbackMap F a b a b (𝟙 A) (𝟙 B) (𝟙 D) (by simp) (by simp) = 𝟙 _ := by
  apply pullback.hom_ext
  · simp
  · simp only [hPullbackMap_snd, Category.id_comp]
    have : (CategoryTheory.Arrow.homMk (𝟙 B) (𝟙 D) (by simp) : CategoryTheory.Arrow.mk b ⟶ CategoryTheory.Arrow.mk b) = 𝟙 _ := by
      ext <;> simp
    rw [this, FunctorialFactorizationData.mapZ_id, Category.comp_id]

lemma hPullbackMap_comp {A B D A' B' D' A'' B'' D'' : C} (a : A ⟶ D) (b : B ⟶ D)
    (a' : A' ⟶ D') (b' : B' ⟶ D') (a'' : A'' ⟶ D'') (b'' : B'' ⟶ D'')
    (αA : A ⟶ A') (αB : B ⟶ B') (αD : D ⟶ D') (wa : a ≫ αD = αA ≫ a') (wb : b ≫ αD = αB ≫ b')
    (βA : A' ⟶ A'') (βB : B' ⟶ B'') (βD : D' ⟶ D'') (wa' : a' ≫ βD = βA ≫ a'')
    (wb' : b' ≫ βD = βB ≫ b'') :
    hPullbackMap F a b a' b' αA αB αD wa wb ≫ hPullbackMap F a' b' a'' b'' βA βB βD wa' wb' =
      hPullbackMap F a b a'' b'' (αA ≫ βA) (αB ≫ βB) (αD ≫ βD)
        (by rw [← Category.assoc, wa, Category.assoc, wa', Category.assoc])
        (by rw [← Category.assoc, wb, Category.assoc, wb', Category.assoc]) := by
  apply pullback.hom_ext
  · simp
  · simp only [Category.assoc, hPullbackMap_snd, hPullbackMap_snd_assoc]
    congr 1
    rw [← FunctorialFactorizationData.mapZ_comp]
    congr 1

end Generic

section Simplicial

open SSet SSet.modelCategoryQuillen

attribute [local instance] KanQuillen.modelCategory Cardinal.fact_isRegular_aleph0
  Cardinal.orderBotAleph0OrdToType

/-- The specified functorial (trivial cofibration, Kan fibration) factorization of simplicial
sets: the small-object factorization through anodyne extensions. -/
noncomputable def sSetFact :
    FunctorialFactorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) :=
  (SmallObject.functorialFactorizationData J.{u} Cardinal.aleph0.{u}).ofLE
    (fun _ _ f hf => KanQuillen.anodyne_le_trivialCofibrations _
      (by rw [anodyneExtensions_eq_llp_rlp]; exact hf))
    (fun _ _ f hf => by rw [fibrations_eq]; exact hf)

/-- The simplicial homotopy pullback `A ×ʰ_D B = A ×_D B^f` (a pointwise pullback). -/
noncomputable abbrev sSetHPullback {A B D : SSet.{u}} (a : A ⟶ D) (b : B ⟶ D) : SSet.{u} :=
  hPullback sSetFact a b

/-- Its comparison from a strict square. -/
noncomputable abbrev sSetComparison {A B D P : SSet.{u}} (a : A ⟶ D) (b : B ⟶ D) (pa : P ⟶ A)
    (pb : P ⟶ B) (w : pa ≫ a = pb ≫ b) : P ⟶ sSetHPullback a b :=
  comparison sSetFact a b pa pb w

/-- A simplicial square is homotopy cartesian when this comparison is a selected Kan–Quillen
weak equivalence. -/
lemma sSetIsHomotopyCartesian_iff {A B D P : SSet.{u}} (a : A ⟶ D) (b : B ⟶ D) (pa : P ⟶ A)
    (pb : P ⟶ B) (w : pa ≫ a = pb ≫ b) :
    IsHomotopyCartesian sSetFact a b pa pb w ↔
      SSetW.IsWeakEquivalence (sSetComparison a b pa pb w) := Iff.rfl

/-- **Derived fibres**: `A = Δ[0]` with the indicated vertex `c`. -/
noncomputable abbrev sSetHFiber {B D : SSet.{u}} (b : B ⟶ D) (c : Δ[0] ⟶ D) : SSet.{u} :=
  sSetHPullback c b

end Simplicial

end StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback
