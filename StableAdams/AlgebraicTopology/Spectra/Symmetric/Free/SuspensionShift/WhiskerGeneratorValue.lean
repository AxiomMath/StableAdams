module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.WhiskerFreeSphere
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.FreeModuleGenerator
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.DayGeneratorWhisker
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.MixedDegreeGenerator
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `λ_n ∧ F_aS⁰` on the generator pair

For an arbitrary map `l : F_{n+1}C ⟶ F_nS⁰` with the generator value of `λ_n` (`lam_gen`):

* `lhs_value_gen`: the module map induced by `l ⊙ F_aS⁰`, followed by `F_nS⁰ ⊙ F_aS⁰ ≅ F_{n+a}S⁰`,
  on the generator pair of `F_{n+1}C ⊙ F_aS⁰`;
* `rhs_value_gen`: the comparison `F_{n+1}C ⊙ F_aS⁰ ≅ F_{n+a+1}C` followed by `l'`, on the same pair.

Both equal `ρ ≫ [c, gen_{n+a}] ≫ map(ordCast (n + a)) ≫ map(cast)`.  The maps are kept abstract so the
kernel never unfolds `λ_n`.
-/

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp RelSmash ModLim
open scoped DayFunctor MonoidalCategory.ExternalProduct

local notation "𝔪" => FiniteBijection.mk
local notation "𝕊" => SymmetricSequence.sphere

private lemma eq_of_eq_of_heq.{u} {α β : Sort u} {a d : α} {b c : β} (hbc : b = c) (hab : HEq a b)
    (hcd : HEq c d) : a = d :=
  eq_of_heq (hab.trans ((heq_of_eq hbc).trans hcd))

private lemma comp_heq_of.{v, u} {C : Type u} [Category.{v} C] {X Y Z X' Y' Z' : C} {f : X ⟶ Y}
    {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst hX hY hZ
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rfl

private lemma app_heq_of.{v₁, v₂, u₁, u₂} {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] {F G F' G' : C ⥤ D} (hF : F = F') (hG : G = G') {τ : F ⟶ G} {τ' : F' ⟶ G'}
    (hτ : HEq τ τ') {a a' : C} (ha : a = a') : HEq (τ.app a) (τ'.app a') := by
  subst hF hG ha
  obtain rfl := eq_of_heq hτ
  rfl

private lemma map_heq_of.{v₁, v₂, u₁, u₂} {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] {F F' : C ⥤ D} (hF : F = F') {X Y X' Y' : C} (hX : X = X') (hY : Y = Y')
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (hf : HEq f f') : HEq (F.map f) (F'.map f') := by
  subst hF hX hY
  obtain rfl := eq_of_heq hf
  rfl

private lemma whiskerLeft_heq_of.{v, u} {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {X Y Z Z' : V} (hZ : Z = Z') {f : Y ⟶ Z} {f' : Y ⟶ Z'} (hf : HEq f f') :
    HEq (X ◁ f) (X ◁ f') := by
  subst hZ
  obtain rfl := eq_of_heq hf
  rfl

private lemma comp_natTrans_comp_app.{v₁, v₂, u₁, u₂} {C : Type u₁} [Category.{v₁} C] {V : Type u₂}
    [Category.{v₂} V] [MonoidalCategory C] [MonoidalCategory V] {X Y Z : C ⊛⥤ V} (f : X ⟶ Y)
    (g : Y ⟶ Z) (x : C) {A : V} (u : A ⟶ X.functor.obj x) :
    u ≫ (f ≫ g).natTrans.app x = (u ≫ f.natTrans.app x) ≫ g.natTrans.app x :=
  (Category.assoc _ _ _).symm

private lemma lam_core.{v₁, v₂, u₁, u₂} {C : Type u₁} [Category.{v₁} C] {V : Type u₂}
    [Category.{v₂} V] [MonoidalCategory C] [MonoidalCategory V]
    [∀ (F G : C ⥤ V), (tensor C).HasPointwiseLeftKanExtension (F ⊠ G)]
    [(Functor.fromPUnit.{0} <| 𝟙_ C).HasPointwiseLeftKanExtension
      (Functor.fromPUnit.{0} <| 𝟙_ V)]
    [∀ (v : V) (d : C), Limits.PreservesColimitsOfShape
      (CostructuredArrow (tensor C) d) (tensorLeft v)]
    [∀ (v : V) (d : C), Limits.PreservesColimitsOfShape
      (CostructuredArrow (tensor C) d) (tensorRight v)]
    [∀ (v : V) (d : C), Limits.PreservesColimitsOfShape
      (CostructuredArrow (Functor.fromPUnit.{0} <| 𝟙_ C) d) (tensorLeft v)]
    [∀ (v : V) (d : C), Limits.PreservesColimitsOfShape
      (CostructuredArrow (Functor.fromPUnit.{0} <| 𝟙_ C) d) (tensorRight v)]
    [∀ (v : V) (d : C × C), Limits.PreservesColimitsOfShape
      (CostructuredArrow ((𝟭 C).prod <| Functor.fromPUnit.{0} <| 𝟙_ C) d) (tensorRight v)]
    [∀ (v : V) (d : C × C), Limits.PreservesColimitsOfShape
      (CostructuredArrow ((tensor C).prod (𝟭 C)) d) (tensorRight v)]
    (S X X' Y Z : C ⊛⥤ V) (φ : X ⟶ S ⊗ X') (ψ : X' ⊗ Y ⟶ Z) {x₁ xn w ya w' : C} (o : x₁ ⊗ xn ⟶ w)
    (o' : x₁ ⊗ (xn ⊗ ya) ⟶ w') (c : w' ⟶ w ⊗ ya) (ho : (α_ x₁ xn ya).inv ≫ o ▷ ya = o' ≫ c)
    {A : V} (u : A ⟶ X.functor.obj w) (P : A ⟶ S.functor.obj x₁ ⊗ 𝟙_ V)
    (ιn : 𝟙_ V ⟶ X'.functor.obj xn) (v : 𝟙_ V ⟶ Y.functor.obj ya)
    (ι' : 𝟙_ V ⟶ Z.functor.obj (xn ⊗ ya))
    (e3 : u ≫ φ.natTrans.app w =
      P ≫ (S.functor.obj x₁ ◁ ιn ≫ MixedGen.ηd S X' x₁ xn) ≫ (S ⊗ X').functor.map o)
    (h5 : (ιn ⊗ₘ v) ≫ MixedGen.ηd X' Y xn ya ≫ ψ.natTrans.app (xn ⊗ ya) = (ρ_ (𝟙_ V)).hom ≫ ι')
    (K : X ⊗ Y ⟶ S ⊗ Z) (hK : K = φ ▷ Y ≫ (α_ S X' Y).hom ≫ S ◁ ψ) :
    (u ⊗ₘ v) ≫ MixedGen.ηd X Y w ya ≫ K.natTrans.app (w ⊗ ya) =
      (ρ_ A).hom ≫ (P ≫ (S.functor.obj x₁ ◁ ι' ≫ MixedGen.ηd S Z x₁ (xn ⊗ ya)) ≫
        (S ⊗ Z).functor.map o') ≫ (S ⊗ Z).functor.map c := by
  subst hK
  rw [gen_whiskerRight_app, e3]
  exact core_assemble S X' Y Z ψ o o' c ho P ιn v ι' h5

private lemma rhs_tail {k k' : ℕ} (h : k = k') {A B : PointedSSet.{0}} {E : SymmetricSpectrum}
    (r : A ⟶ B) (l' : (freeSpectrum k').obj B ⟶ E) :
    (freeSpectrumAdj k).homEquiv A E
      (@CategoryStruct.comp (Mod SymmetricSequence.{0} 𝕊) _
        ((freeModuleFunctor 𝕊).obj ((seqFree k).obj A)) _ _ ((freeSpectrum k).map r)
        ((castFree h B).hom ≫ l')) =
      r ≫ (fgen k' B ≫ l'.hom.natTrans.app (𝔪 k')) ≫
        E.X.functor.map (FiniteBijection.isoMk (finCongr (congrArg id h.symm))).hom := by
  have nat := (freeSpectrumAdj k).homEquiv_naturality_left r ((castFree h B).hom ≫ l')
  rw [homEquiv_castFree, ← fgen_comp_eq k' B l'] at nat
  refine eq_of_eq_of_heq nat (heq_of_eq (congrArg ((freeSpectrumAdj k).homEquiv A E)
    (eq_of_heq (comp_heq_of rfl rfl rfl HEq.rfl HEq.rfl)))) ?_
  exact comp_heq_of rfl rfl rfl HEq.rfl
    (comp_heq_of rfl rfl rfl (comp_heq_of rfl rfl rfl HEq.rfl HEq.rfl) HEq.rfl)

lemma lhs_value_gen (n a : ℕ) (h : n + 1 + a = n + a + 1)
    (l : (freeSpectrum (n + 1)).obj PointedSSet.circle ⟶ (freeSpectrum n).obj (𝟙_ PointedSSet.{0}))
    (hl : fgen (n + 1) PointedSSet.circle ≫ l.hom.natTrans.app (𝔪 (n + 1)) =
      ((ρ_ PointedSSet.circle).inv ≫ toSmashPowOne PointedSSet.circle ▷ 𝟙_ PointedSSet.{0}) ≫
        (SymmetricSequence.sphere.functor.obj (𝔪 1) ◁
            Sigma.ι (fun _ : 𝔪 n ⟶ 𝔪 n => 𝟙_ PointedSSet.{0}) (𝟙 _) ≫
          MixedGen.ηd 𝕊 ((seqFree n).obj (𝟙_ PointedSSet.{0})) (𝔪 1) (𝔪 n)) ≫
        (𝕊 ⊗ (seqFree n).obj (𝟙_ PointedSSet.{0})).functor.map (ordCast n)) :
    genPair (n + 1) a PointedSSet.circle (𝟙_ PointedSSet.{0}) ≫
      (DayFunctor.η (fX (n + 1) PointedSSet.circle) (fY a (𝟙_ PointedSSet.{0}))).app (𝔪 (n + 1), 𝔪 a) ≫
        (GenFree.fU 𝕊 ((seqFree (n + 1)).obj PointedSSet.circle ⊗ (seqFree a).obj (𝟙_ PointedSSet.{0})) ≫
          (((freeRtModIso 𝕊 ((seqFree (n + 1)).obj PointedSSet.circle)
                ((seqFree a).obj (𝟙_ PointedSSet.{0}))).inv ≫
              rtModMap 𝕊 l (𝟙 ((seqFree a).obj (𝟙_ PointedSSet.{0}))) ≫
              (freeRtModIso 𝕊 ((seqFree n).obj (𝟙_ PointedSSet.{0}))
                ((seqFree a).obj (𝟙_ PointedSSet.{0}))).hom) ≫
            (freeModuleFunctor 𝕊).map (freeTensorIso n a (𝟙_ PointedSSet.{0}) (𝟙_ PointedSSet.{0})).hom ≫
            (freeSpectrum (n + a)).map (ρ_ (𝟙_ PointedSSet.{0})).hom).hom).natTrans.app (𝔪 (n + 1) ⊗ 𝔪 a) =
      (ρ_ PointedSSet.circle).hom ≫
        (((ρ_ PointedSSet.circle).inv ≫ toSmashPowOne PointedSSet.circle ▷ 𝟙_ PointedSSet.{0}) ≫
          (SymmetricSequence.sphere.functor.obj (𝔪 1) ◁
              Sigma.ι (fun _ : 𝔪 (n + a) ⟶ 𝔪 (n + a) => 𝟙_ PointedSSet.{0}) (𝟙 _) ≫
            MixedGen.ηd 𝕊 ((seqFree (n + a)).obj (𝟙_ PointedSSet.{0})) (𝔪 1) (𝔪 (n + a))) ≫
          (𝕊 ⊗ (seqFree (n + a)).obj (𝟙_ PointedSSet.{0})).functor.map (ordCast (n + a))) ≫
        ((freeSpectrum (n + a)).obj (𝟙_ PointedSSet.{0})).X.functor.map
          (FiniteBijection.isoMk (finCongr (congrArg id h.symm))).hom := by
  refine eq_of_eq_of_heq (lam_core 𝕊 ((seqFree (n + 1)).obj PointedSSet.circle)
    ((seqFree n).obj (𝟙_ PointedSSet.{0})) ((seqFree a).obj (𝟙_ PointedSSet.{0}))
    ((seqFree (n + a)).obj (𝟙_ PointedSSet.{0}))
    (GenFree.fU 𝕊 ((seqFree (n + 1)).obj PointedSSet.circle) ≫ l.hom :)
    ((freeTensorIso n a (𝟙_ PointedSSet.{0}) (𝟙_ PointedSSet.{0})).hom ≫
      (seqFree (n + a)).map (ρ_ (𝟙_ PointedSSet.{0})).hom)
    (ordCast n) (ordCast (n + a)) (FiniteBijection.isoMk (finCongr (congrArg id h.symm))).hom
    (ordCast_index n a h)
    (Sigma.ι (fun _ : 𝔪 (n + 1) ⟶ 𝔪 (n + 1) => PointedSSet.circle) (𝟙 _))
    ((ρ_ PointedSSet.circle).inv ≫ toSmashPowOne PointedSSet.circle ▷ 𝟙_ PointedSSet.{0} :)
    (Sigma.ι (fun _ : 𝔪 n ⟶ 𝔪 n => 𝟙_ PointedSSet.{0}) (𝟙 _))
    (Sigma.ι (fun _ : 𝔪 a ⟶ 𝔪 a => 𝟙_ PointedSSet.{0}) (𝟙 _))
    (Sigma.ι (fun _ : 𝔪 (n + a) ⟶ 𝔪 (n + a) => 𝟙_ PointedSSet.{0}) (𝟙 _)) ?e3 ?h5
    (GenFree.fU 𝕊 ((seqFree (n + 1)).obj PointedSSet.circle ⊗ (seqFree a).obj (𝟙_ PointedSSet.{0})) ≫
    (((freeRtModIso 𝕊 ((seqFree (n + 1)).obj PointedSSet.circle)
              ((seqFree a).obj (𝟙_ PointedSSet.{0}))).inv ≫
            rtModMap 𝕊 l (𝟙 ((seqFree a).obj (𝟙_ PointedSSet.{0}))) ≫
            (freeRtModIso 𝕊 ((seqFree n).obj (𝟙_ PointedSSet.{0}))
              ((seqFree a).obj (𝟙_ PointedSSet.{0}))).hom) ≫
          (freeModuleFunctor 𝕊).map (freeTensorIso n a (𝟙_ PointedSSet.{0}) (𝟙_ PointedSSet.{0})).hom ≫
          (freeSpectrum (n + a)).map (ρ_ (𝟙_ PointedSSet.{0})).hom).hom :) ?hK) ?A ?B
  case hK =>
    have e := fU_rtMod 𝕊 l ((seqFree a).obj (𝟙_ PointedSSet.{0}))
    rw [MonoidalCategory.whiskerLeft_comp]
    refine (Eq.trans ?_ (congrArg (· ≫ (𝕊 ◁ (freeTensorIso n a (𝟙_ PointedSSet.{0}) (𝟙_ PointedSSet.{0})).hom ≫
      𝕊 ◁ (seqFree (n + a)).map (ρ_ (𝟙_ PointedSSet.{0})).hom)) e)).trans (Category.assoc _ _ _)
    exact (Category.assoc _ _ _).symm
  case A =>
    exact comp_heq_of rfl rfl rfl HEq.rfl (comp_heq_of rfl rfl rfl
      ((HEq.refl (MixedGen.ηd (fX (n + 1) PointedSSet.circle) (fY a (𝟙_ PointedSSet.{0}))
        (𝔪 (n + 1)) (𝔪 a))).trans HEq.rfl)
      (app_heq_of rfl rfl HEq.rfl rfl))
  case B =>
    exact comp_heq_of rfl rfl rfl HEq.rfl (comp_heq_of rfl rfl rfl (comp_heq_of rfl rfl rfl HEq.rfl
      (comp_heq_of rfl rfl rfl (comp_heq_of rfl rfl rfl (whiskerLeft_heq_of rfl HEq.rfl) HEq.rfl)
        (map_heq_of rfl rfl rfl HEq.rfl))) (map_heq_of rfl rfl rfl HEq.rfl))
  case e3 =>
    have hl' := hl
    rw [fgen_eq] at hl'
    have s1 := comp_natTrans_comp_app (GenFree.fU 𝕊 ((seqFree (n + 1)).obj PointedSSet.circle)) l.hom
      (𝔪 (n + 1)) (Sigma.ι (fun _ : 𝔪 (n + 1) ⟶ 𝔪 (n + 1) => PointedSSet.circle) (𝟙 _))
    have s3 := s1.trans (eq_of_eq_of_heq hl' (comp_heq_of rfl rfl rfl
      (comp_heq_of rfl rfl rfl HEq.rfl HEq.rfl) (app_heq_of rfl rfl HEq.rfl rfl)) HEq.rfl)
    exact eq_of_eq_of_heq s3 (comp_heq_of rfl rfl rfl HEq.rfl (app_heq_of rfl rfl HEq.rfl rfl))
      (comp_heq_of rfl rfl rfl HEq.rfl (comp_heq_of rfl rfl rfl
        (comp_heq_of rfl rfl rfl (whiskerLeft_heq_of rfl HEq.rfl) HEq.rfl)
        (map_heq_of rfl rfl rfl HEq.rfl)))
  case h5 =>
    have h5 : (Sigma.ι (fun _ : 𝔪 n ⟶ 𝔪 n => 𝟙_ PointedSSet.{0}) (𝟙 _) ⊗ₘ
          Sigma.ι (fun _ : 𝔪 a ⟶ 𝔪 a => 𝟙_ PointedSSet.{0}) (𝟙 _)) ≫
        MixedGen.ηd ((seqFree n).obj (𝟙_ PointedSSet.{0})) ((seqFree a).obj (𝟙_ PointedSSet.{0})) (𝔪 n) (𝔪 a) ≫
          ((freeTensorIso n a (𝟙_ PointedSSet.{0}) (𝟙_ PointedSSet.{0})).hom ≫
            (seqFree (n + a)).map (ρ_ (𝟙_ PointedSSet.{0})).hom).natTrans.app (𝔪 n ⊗ 𝔪 a) =
        (ρ_ (𝟙_ PointedSSet.{0})).hom ≫ Sigma.ι (fun _ : 𝔪 (n + a) ⟶ 𝔪 (n + a) => 𝟙_ PointedSSet.{0}) (𝟙 _) := by
      have f1 := fTI_gen n a (𝟙_ PointedSSet.{0}) (𝟙_ PointedSSet.{0})
      have f2 := ι_seqFree_map (n + a) (ρ_ (𝟙_ PointedSSet.{0})).hom (𝔪 (n + a)) (𝟙 _)
      have f1' := congrArg (· ≫ ((seqFree (n + a)).map (ρ_ (𝟙_ PointedSSet.{0})).hom).natTrans.app (𝔪 (n + a))) f1
      simp only [Category.assoc] at f1'
      exact f1'.trans f2
    exact eq_of_eq_of_heq h5 (comp_heq_of rfl rfl rfl HEq.rfl (comp_heq_of rfl rfl rfl HEq.rfl
      (app_heq_of rfl rfl HEq.rfl rfl))) (comp_heq_of rfl rfl rfl HEq.rfl HEq.rfl)


lemma rhs_value_gen (n a : ℕ) (h : n + 1 + a = n + a + 1)
    (l' : (freeSpectrum (n + a + 1)).obj PointedSSet.circle ⟶ (freeSpectrum (n + a)).obj (𝟙_ PointedSSet.{0}))
    (hl' : fgen (n + a + 1) PointedSSet.circle ≫ l'.hom.natTrans.app (𝔪 (n + a + 1)) =
      ((ρ_ PointedSSet.circle).inv ≫ toSmashPowOne PointedSSet.circle ▷ 𝟙_ PointedSSet.{0}) ≫
        (SymmetricSequence.sphere.functor.obj (𝔪 1) ◁
            Sigma.ι (fun _ : 𝔪 (n + a) ⟶ 𝔪 (n + a) => 𝟙_ PointedSSet.{0}) (𝟙 _) ≫
          MixedGen.ηd 𝕊 ((seqFree (n + a)).obj (𝟙_ PointedSSet.{0})) (𝔪 1) (𝔪 (n + a))) ≫
        (𝕊 ⊗ (seqFree (n + a)).obj (𝟙_ PointedSSet.{0})).functor.map (ordCast (n + a))) :
    genPair (n + 1) a PointedSSet.circle (𝟙_ PointedSSet.{0}) ≫
      (DayFunctor.η (fX (n + 1) PointedSSet.circle) (fY a (𝟙_ PointedSSet.{0}))).app (𝔪 (n + 1), 𝔪 a) ≫
        (GenFree.fU 𝕊 ((seqFree (n + 1)).obj PointedSSet.circle ⊗ (seqFree a).obj (𝟙_ PointedSSet.{0})) ≫
          ((freeModuleFunctor 𝕊).map (freeTensorIso (n + 1) a PointedSSet.circle (𝟙_ PointedSSet.{0})).hom ≫
            (freeSpectrum (n + 1 + a)).map (ρ_ PointedSSet.circle).hom ≫ (castFree h PointedSSet.circle).hom ≫
              l').hom).natTrans.app (𝔪 (n + 1) ⊗ 𝔪 a) =
      (ρ_ PointedSSet.circle).hom ≫
        (((ρ_ PointedSSet.circle).inv ≫ toSmashPowOne PointedSSet.circle ▷ 𝟙_ PointedSSet.{0}) ≫
          (SymmetricSequence.sphere.functor.obj (𝔪 1) ◁
              Sigma.ι (fun _ : 𝔪 (n + a) ⟶ 𝔪 (n + a) => 𝟙_ PointedSSet.{0}) (𝟙 _) ≫
            MixedGen.ηd 𝕊 ((seqFree (n + a)).obj (𝟙_ PointedSSet.{0})) (𝔪 1) (𝔪 (n + a))) ≫
          (𝕊 ⊗ (seqFree (n + a)).obj (𝟙_ PointedSSet.{0})).functor.map (ordCast (n + a))) ≫
        ((freeSpectrum (n + a)).obj (𝟙_ PointedSSet.{0})).X.functor.map
          (FiniteBijection.isoMk (finCongr (congrArg id h.symm))).hom := by
  refine (rhs_reduce (n + 1) a PointedSSet.circle (𝟙_ PointedSSet.{0})
    (M := (freeSpectrum (n + a)).obj (𝟙_ PointedSSet.{0})) _).trans ?_
  have t := rhs_tail h (ρ_ PointedSSet.circle).hom l'
  rw [hl'] at t
  exact eq_of_eq_of_heq t HEq.rfl
    (comp_heq_of rfl rfl rfl HEq.rfl (comp_heq_of rfl rfl rfl HEq.rfl HEq.rfl))

end StableAdams.ConnectiveComplexKTheory.SymStab
