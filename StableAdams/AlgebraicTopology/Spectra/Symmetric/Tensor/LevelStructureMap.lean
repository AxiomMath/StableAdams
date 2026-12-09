module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Tensor.LevelNaturality
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.SmashGenerators
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The level isomorphism `(A ∧_𝕊 F₀K)_n ≅ A_n ∧ K` and the structure maps

* `tensor_hom_ext₃`: maps out of `F ⊙ (G ⊙ H)` are determined on iterated Day units (generic
  for symmetric sequences).
* `dayPtSmash_assoc`: `X ⊙ (Y ∧ K) ≅ (X ⊙ Y) ∧ K` is compatible with the Day associator.
* `thetaIso_natural`, `thetaIso_assoc`: `Θ_X : X ⊙ F₀^{seq}K ≅ X ∧ K` is natural and associative.
* `levSeqIso_action`: the level isomorphism intertwines the module action of `A ∧_𝕊 F₀K` with the
  levelwise action `𝕊 ⊙ (A ∧ K) ≅ (𝕊 ⊙ A) ∧ K → A ∧ K`.
* `levIso_structure`: on generators, `(c, [a, k]) ↦ [c · a, k]`.
-/
open CategoryTheory MonoidalCategory Limits Opposite
open scoped DayFunctor MonoidalCategory.ExternalProduct
namespace StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra RelSmash ModLim ProjLevel
local notation "𝔽" => FiniteBijection
local notation "𝕊" => SymmetricSequence.sphere
local notation "𝔪" => FiniteBijection.mk

/-- The Day unit exhibits each level of `G ⊙ H` as a pointwise colimit. -/
noncomputable def dayPw (G H : SymmetricSequence.{0}) :
    (Functor.LeftExtension.mk _ (DayFunctor.η G H)).IsPointwiseLeftKanExtension :=
  LawfulDayConvolutionMonoidalCategoryStruct.isPointwiseLeftKanExtensionConvolutionExtensionUnit
    (C := 𝔽) (V := PointedSSet.{0}) G H

@[reassoc]
lemma η_natural_right (F G : SymmetricSequence.{0}) (x : 𝔽) {y y' : 𝔽} (u : y ⟶ y') :
    F.functor.obj x ◁ G.functor.map u ≫ ηd F G x y' = ηd F G x y ≫ (F ⊗ G).functor.map (x ◁ u) := by
  have h := (DayFunctor.η F G).naturality ((𝟙 x, u) : (x, y) ⟶ (x, y'))
  dsimp at h
  rw [CategoryTheory.Functor.map_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
    id_tensorHom] at h
  exact h

/-- Maps out of `F ⊙ (G ⊙ H)` are determined on the iterated Day units. -/
lemma tensor_hom_ext₃ {F G H T : SymmetricSequence.{0}} {f g : F ⊗ (G ⊗ H) ⟶ T}
    (h : ∀ x y z : 𝔽, F.functor.obj x ◁ ηd G H y z ≫ ηd F (G ⊗ H) x (y ⊗ z) ≫
        f.natTrans.app (x ⊗ (y ⊗ z)) =
      F.functor.obj x ◁ ηd G H y z ≫ ηd F (G ⊗ H) x (y ⊗ z) ≫ g.natTrans.app (x ⊗ (y ⊗ z))) :
    f = g := by
  apply DayFunctor.tensor_hom_ext
  intro x w
  have hc := isColimitOfPreserves (tensorLeft (F.functor.obj x)) (dayPw G H w)
  refine hc.hom_ext fun j => ?_
  obtain ⟨⟨y, z⟩, ⟨⟨⟩⟩, u⟩ := j
  change y ⊗ z ⟶ w at u
  change F.functor.obj x ◁ (ηd G H y z ≫ (G ⊗ H).functor.map u) ≫ ηd F (G ⊗ H) x w ≫ f.natTrans.app (x ⊗ w) =
    F.functor.obj x ◁ (ηd G H y z ≫ (G ⊗ H).functor.map u) ≫ ηd F (G ⊗ H) x w ≫ g.natTrans.app (x ⊗ w)
  rw [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    η_natural_right_assoc F (G ⊗ H) x u, η_natural_right_assoc F (G ⊗ H) x u, f.natTrans.naturality, g.natTrans.naturality,
    reassoc_of% (h x y z)]

end StableAdams.SectionedFibrationClassification.SymSp

namespace StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra RelSmash ModLim ProjLevel
local notation "𝔽" => FiniteBijection

@[reassoc]
lemma η_dps (K : PointedSSet.{0}) (X Y : SymmetricSequence.{0}) (x y : 𝔽) :
    ηd X (ptSmash K Y) x y ≫ (dayPtSmashSeqIso K X Y).hom.natTrans.app (x ⊗ y) =
      (α_ (X.functor.obj x) (Y.functor.obj y) K).inv ≫ (ηd X Y x y ▷ K) :=
  η_dayPtSmashIso_hom K X Y x y

lemma ptSmash_map (K : PointedSSet.{0}) (Z : SymmetricSequence.{0}) {b b' : 𝔽} (a : b ⟶ b') :
    (ptSmash K Z).functor.map a = Z.functor.map a ▷ K := rfl

set_option maxHeartbeats 1000000 in
/-- **Associativity of `X ⊙ (Y ∧ K) ≅ (X ⊙ Y) ∧ K`.** -/
theorem dayPtSmash_assoc (K : PointedSSet.{0}) (X Y W : SymmetricSequence.{0}) :
    (α_ X Y (ptSmash K W)).inv ≫ (dayPtSmashSeqIso K (X ⊗ Y) W).hom =
      X ◁ (dayPtSmashSeqIso K Y W).hom ≫ (dayPtSmashSeqIso K X (Y ⊗ W)).hom ≫
        ptSmashHom K (α_ X Y W).inv := by
  apply tensor_hom_ext₃
  intro x y z
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app]
  rw [ηd_assoc_inv_assoc, (dayPtSmashSeqIso K (X ⊗ Y) W).hom.natTrans.naturality,
    η_dps_assoc, ηd_whiskerLeft_assoc, η_dps_assoc, ptSmash_map,
    ← MonoidalCategory.whiskerLeft_comp_assoc, η_dps]
  change (α_ (X.functor.obj x) (Y.functor.obj y) (W.functor.obj z ⊗ K)).inv ≫
      ηd X Y x y ▷ (W.functor.obj z ⊗ K) ≫
        ((α_ ((X ⊗ Y).functor.obj (x ⊗ y)) (W.functor.obj z) K).inv ≫
          ηd (X ⊗ Y) W (x ⊗ y) z ▷ K) ≫ (((X ⊗ Y) ⊗ W).functor.map (α_ x y z).hom ▷ K) =
    X.functor.obj x ◁ ((α_ (Y.functor.obj y) (W.functor.obj z) K).inv ≫ ηd Y W y z ▷ K) ≫
      ((α_ (X.functor.obj x) ((Y ⊗ W).functor.obj (y ⊗ z)) K).inv ≫
        ηd X (Y ⊗ W) x (y ⊗ z) ▷ K) ≫ ((α_ X Y W).inv.natTrans.app (x ⊗ (y ⊗ z)) ▷ K)
  have e := congrArg (· ▷ K) (ηd_assoc_inv X Y W x y z)
  simp only [comp_whiskerRight] at e
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_middle_assoc, e]
  monoidal

end StableAdams.SectionedFibrationClassification.SymSp

namespace StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra RelSmash ModLim ProjLevel
local notation "𝔽" => FiniteBijection
local notation "𝕊" => SymmetricSequence.sphere
local notation "𝔪" => FiniteBijection.mk

@[reassoc]
lemma dayPtSmashSeqIso_natural_left (K : PointedSSet.{0}) {X X' : SymmetricSequence.{0}}
    (g : X ⟶ X') (Y : SymmetricSequence.{0}) :
    g ▷ ptSmash K Y ≫ (dayPtSmashSeqIso K X' Y).hom =
      (dayPtSmashSeqIso K X Y).hom ≫ ptSmashHom K (g ▷ Y) :=
  DayFunctor.hom_ext (dayPtSmashIso_natural_left K g Y)

@[reassoc]
lemma dayPtSmashSeqIso_natural_right (K : PointedSSet.{0}) (X : SymmetricSequence.{0})
    {Y Y' : SymmetricSequence.{0}} (g : Y ⟶ Y') :
    X ◁ ptSmashHom K g ≫ (dayPtSmashSeqIso K X Y').hom =
      (dayPtSmashSeqIso K X Y).hom ≫ ptSmashHom K (X ◁ g) :=
  DayFunctor.hom_ext (dayPtSmashIso_natural_right K X g)

lemma thetaIso_hom (K : PointedSSet.{0}) (X : SymmetricSequence.{0}) :
    (thetaIso K X).hom = X ◁ (seqFreeSmashIso 0 K).hom ≫ (dayPtSmashSeqIso K X (Yk 0)).hom ≫
      ptSmashHom K (unitR X).hom := rfl

/-- `Θ` is natural in the symmetric sequence. -/
lemma thetaIso_natural (K : PointedSSet.{0}) {X X' : SymmetricSequence.{0}} (g : X ⟶ X') :
    g ▷ (seqFree 0).obj K ≫ (thetaIso K X').hom = (thetaIso K X).hom ≫ ptSmashHom K g := by
  rw [thetaIso_hom, thetaIso_hom, ← whisker_exchange_assoc, dayPtSmashSeqIso_natural_left_assoc,
    ← ptSmashHom_comp, unitR_natural, ptSmashHom_comp]
  simp only [Category.assoc]

lemma unitR_assoc (X Y : SymmetricSequence.{0}) :
    (α_ X Y (Yk 0)).inv ≫ (unitR (X ⊗ Y)).hom = X ◁ (unitR Y).hom := by
  simp only [unitR, Iso.trans_hom, whiskerLeftIso_hom, MonoidalCategory.whiskerLeft_comp]
  rw [← associator_inv_naturality_right_assoc]
  monoidal

/-- `Θ` is compatible with the associativity of Day convolution. -/
lemma thetaIso_assoc (K : PointedSSet.{0}) (X Y : SymmetricSequence.{0}) :
    (α_ X Y ((seqFree 0).obj K)).inv ≫ (thetaIso K (X ⊗ Y)).hom =
      X ◁ (thetaIso K Y).hom ≫ (dayPtSmashSeqIso K X Y).hom := by
  rw [thetaIso_hom, thetaIso_hom, ← associator_inv_naturality_right_assoc,
    reassoc_of% (dayPtSmash_assoc K X Y (Yk 0)), ← ptSmashHom_comp, unitR_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [dayPtSmashSeqIso_natural_right]

end StableAdams.SectionedFibrationClassification.SymSp

namespace StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra RelSmash ModLim ProjLevel
local notation "𝔽" => FiniteBijection
local notation "𝕊" => SymmetricSequence.sphere
local notation "𝔪" => FiniteBijection.mk

lemma levSeqIso_hom (A : SymmetricSpectrum) (K : PointedSSet.{0}) :
    (levSeqIso A K).hom = (relFreeHom 𝕊 A ((seqFree 0).obj K)).hom ≫ (thetaIso K A.X).hom := rfl

lemma act_aux (A : SymmetricSpectrum) (K : PointedSSet.{0}) {T : SymmetricSequence.{0}}
    (smT : 𝕊 ⊗ T ⟶ T) (r : T ⟶ A.X ⊗ (seqFree 0).obj K)
    (hm : smT ≫ r = 𝕊 ◁ r ≫ (α_ 𝕊 A.X ((seqFree 0).obj K)).inv ≫ sm 𝕊 A.X ▷ (seqFree 0).obj K) :
    smT ≫ r ≫ (thetaIso K A.X).hom =
      𝕊 ◁ (r ≫ (thetaIso K A.X).hom) ≫ (dayPtSmashSeqIso K 𝕊 A.X).hom ≫ ptSmashHom K (sm 𝕊 A.X) := by
  rw [reassoc_of% hm, MonoidalCategory.whiskerLeft_comp, thetaIso_natural,
    reassoc_of% (thetaIso_assoc K 𝕊 A.X)]
  simp only [Category.assoc]

/-- **The level isomorphism intertwines the sphere actions**: on `A ∧_𝕊 F₀K` the module action,
on `A ∧ K` the levelwise action `𝕊 ⊙ (A ∧ K) ≅ (𝕊 ⊙ A) ∧ K → A ∧ K`. -/
theorem levSeqIso_action (A : SymmetricSpectrum) (K : PointedSSet.{0}) :
    sm 𝕊 ((TK.obj A).obj K).X ≫ (levSeqIso A K).hom =
      𝕊 ◁ (levSeqIso A K).hom ≫ (dayPtSmashSeqIso K 𝕊 A.X).hom ≫ ptSmashHom K (sm 𝕊 A.X) :=
  act_aux A K _ _ (relFreeHom 𝕊 A ((seqFree 0).obj K)).isModHom.smul_hom

lemma levSeqIso_app (n : ℕ) (A : SymmetricSpectrum) (K : PointedSSet.{0}) :
    (levSeqIso A K).hom.natTrans.app (𝔪 n) = (levIso n A K).hom := rfl

lemma structure_aux (A : SymmetricSpectrum) (K : PointedSSet.{0}) {T : SymmetricSequence.{0}}
    (smT : 𝕊 ⊗ T ⟶ T) (L : T ⟶ ptSmash K A.X)
    (h : smT ≫ L = 𝕊 ◁ L ≫ (dayPtSmashSeqIso K 𝕊 A.X).hom ≫ ptSmashHom K (sm 𝕊 A.X)) (p n : ℕ) :
    ηd 𝕊 T (𝔪 p) (𝔪 n) ≫ smT.natTrans.app (𝔪 p ⊗ 𝔪 n) ≫ L.natTrans.app (𝔪 p ⊗ 𝔪 n) =
      SymmetricSequence.sphere.functor.obj (𝔪 p) ◁ L.natTrans.app (𝔪 n) ≫
        (α_ (SymmetricSequence.sphere.functor.obj (𝔪 p)) (A.X.functor.obj (𝔪 n)) K).inv ≫
          (ηd 𝕊 A.X (𝔪 p) (𝔪 n) ▷ K) ≫ (ptSmashHom K (sm 𝕊 A.X)).natTrans.app (𝔪 p ⊗ 𝔪 n) := by
  have h' := congrArg (fun φ => ηd 𝕊 T (𝔪 p) (𝔪 n) ≫ φ.natTrans.app (𝔪 p ⊗ 𝔪 n)) h
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app] at h'
  rw [ηd_whiskerLeft_assoc, η_dps_assoc] at h'
  exact h'

/-- **Compatibility of the level isomorphism with the structure maps**: for sphere coordinates
in degree `p`, `(c, [a, k]) ↦ [c · a, k]`, i.e. the module action of `A ∧_𝕊 F₀K` corresponds
to `S^p ∧ (A_n ∧ K) ≅ (S^p ∧ A_n) ∧ K → A_{p+n} ∧ K`. -/
theorem levIso_structure (p n : ℕ) (A : SymmetricSpectrum) (K : PointedSSet.{0}) :
    ηd 𝕊 ((TK.obj A).obj K).X (𝔪 p) (𝔪 n) ≫
        (sm 𝕊 ((TK.obj A).obj K).X).natTrans.app (𝔪 p ⊗ 𝔪 n) ≫
          (levSeqIso A K).hom.natTrans.app (𝔪 p ⊗ 𝔪 n) =
      SymmetricSequence.sphere.functor.obj (𝔪 p) ◁ (levSeqIso A K).hom.natTrans.app (𝔪 n) ≫
        (α_ (SymmetricSequence.sphere.functor.obj (𝔪 p)) (A.X.functor.obj (𝔪 n)) K).inv ≫
          (ηd 𝕊 A.X (𝔪 p) (𝔪 n) ▷ K) ≫ (ptSmashHom K (sm 𝕊 A.X)).natTrans.app (𝔪 p ⊗ 𝔪 n) :=
  structure_aux A K _ _ (levSeqIso_action A K) p n

/-- `levIso_structure` with the degree-`n` component written as `levIso`. -/
theorem levIso_structure' (p n : ℕ) (A : SymmetricSpectrum) (K : PointedSSet.{0}) :
    ηd 𝕊 ((TK.obj A).obj K).X (𝔪 p) (𝔪 n) ≫
        (sm 𝕊 ((TK.obj A).obj K).X).natTrans.app (𝔪 p ⊗ 𝔪 n) ≫
          (levSeqIso A K).hom.natTrans.app (𝔪 p ⊗ 𝔪 n) =
      SymmetricSequence.sphere.functor.obj (𝔪 p) ◁ (levIso n A K).hom ≫
        (α_ (SymmetricSequence.sphere.functor.obj (𝔪 p)) (A.X.functor.obj (𝔪 n)) K).inv ≫
          ((ηd 𝕊 A.X (𝔪 p) (𝔪 n) ≫ (sm 𝕊 A.X).natTrans.app (𝔪 p ⊗ 𝔪 n)) ▷ K) := by
  rw [← levSeqIso_app, comp_whiskerRight]
  exact levIso_structure p n A K

end StableAdams.SectionedFibrationClassification.SymSp
