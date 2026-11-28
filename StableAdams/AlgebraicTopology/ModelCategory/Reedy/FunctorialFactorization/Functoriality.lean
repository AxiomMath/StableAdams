


module

public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.ModelStructure
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.Factorization
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.TrivialClasses

@[expose] public section

/-!
# Functorial Reedy factorizations

Given chosen functorial base factorizations for a pair `(L, Q)`, the degree-by-degree Reedy
factorization is functorial on the arrow category: a commutative square `(u, v) : f → f'` with a
lower map `H → H'` of factorizations induces `A_x → A'_x` and `B_x → B'_x`, hence a square
`a_x → a'_x`, and the base middle-object functor supplies `H_x → H'_x` commuting with the
latching and matching maps; the one-degree theorem extends the map. Identities and composition
hold stage by stage.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization

namespace Reedy

universe u v' u'

variable {R : Type u} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] {r : ReedyStructure W₁ W₂ ℕ}

variable {C : Type u'} [Category.{v'} C] [HasColimitsOfSize.{u, u} C] [HasLimitsOfSize.{u, u} C]

attribute [local instance] hasPushouts_of_small hasPullbacks_of_small

namespace Factorization

variable {F G F' G' : R ⥤ C} {f : F ⟶ G} {f' : F' ⟶ G'} (u : F ⟶ F') (v : G ⟶ G')

/-- A map of factorizations below degree `n` over the square `(u, v)`. -/
structure StageMap {n : ℕ} (S : Stage r f n) (S' : Stage r f' n) where
  θ : S.H ⟶ S'.H
  wi : S.i ≫ θ = Functor.whiskerLeft (lt r n).ι u ≫ S'.i
  wp : θ ≫ S'.p = S.p ≫ Functor.whiskerLeft (lt r n).ι v

variable {u v} {n : ℕ} {S : Stage r f n} {S' : Stage r f' n} (T : StageMap u v S S')

section Local

variable {x : R} (hx : r.deg x = n)

/-- The induced map `A_x → A'_x`. -/
noncomputable def Amap : A S hx ⟶ A S' hx :=
  pushout.desc (u.app x ≫ pushout.inl _ _) (latchingMap r T.θ hx.le ≫ pushout.inr _ _) (by
    rw [reassoc_of% (latchMapAt_comm r u hx.le), pushout.condition, ← latchingMap_comp_assoc,
      ← latchingMap_comp_assoc, T.wi])

/-- The induced map `B_x → B'_x`. -/
noncomputable def Bmap : B S hx ⟶ B S' hx :=
  pullback.lift (pullback.fst _ _ ≫ v.app x) (pullback.snd _ _ ≫ matchingMap r T.θ hx.le) (by
    rw [Category.assoc, matchMapAt_comm r v hx.le, ← Category.assoc, pullback.condition,
      Category.assoc, Category.assoc, ← matchingMap_comp, ← matchingMap_comp, T.wp])

@[reassoc (attr := simp)]
lemma inl_Amap : pushout.inl _ _ ≫ Amap T hx = u.app x ≫ pushout.inl _ _ := by
  rw [Amap, pushout.inl_desc]

@[reassoc (attr := simp)]
lemma inr_Amap : pushout.inr _ _ ≫ Amap T hx = latchingMap r T.θ hx.le ≫ pushout.inr _ _ := by
  rw [Amap, pushout.inr_desc]

@[reassoc (attr := simp)]
lemma Bmap_fst : Bmap T hx ≫ pullback.fst _ _ = pullback.fst _ _ ≫ v.app x := by
  rw [Bmap, pullback.lift_fst]

@[reassoc (attr := simp)]
lemma Bmap_snd : Bmap T hx ≫ pullback.snd _ _ = pullback.snd _ _ ≫ matchingMap r T.θ hx.le := by
  rw [Bmap, pullback.lift_snd]

variable (w : u ≫ f' = f ≫ v)

include w in
lemma a_square : Amap T hx ≫ a S' hx = a S hx ≫ Bmap T hx := by
  refine pushout.hom_ext (pullback.hom_ext ?_ ?_) (pullback.hom_ext ?_ ?_)
  · simp only [Category.assoc]
    rw [inl_Amap_assoc, inl_a_fst, Bmap_fst, inl_a_fst_assoc]
    exact NatTrans.congr_app w x
  · simp only [Category.assoc]
    rw [inl_Amap_assoc, inl_a_snd, Bmap_snd, inl_a_snd_assoc,
      reassoc_of% (matchMapAt_comm r u hx.le), ← matchingMap_comp, ← T.wi, matchingMap_comp]
  · simp only [Category.assoc]
    rw [inr_Amap_assoc, inr_a_fst, Bmap_fst, inr_a_fst_assoc,
      latchMapAt_comm r v hx.le, ← latchingMap_comp_assoc, ← latchingMap_comp_assoc, T.wp]
  · simp only [Category.assoc]
    rw [inr_Amap_assoc, inr_a_snd, Bmap_snd, inr_a_snd_assoc, kappa_natural]

/-- The induced square `a_x → a'_x` in the arrow category. -/
noncomputable def aSquare : Arrow.mk (a S hx) ⟶ Arrow.mk (a S' hx) :=
  Arrow.homMk (Amap T hx) (Bmap T hx) (a_square T hx w)

end Local

variable (L Q : MorphismProperty C) (ffd : FunctorialFactorizationData L Q) (w : u ≫ f' = f ≫ v)

/-- The middle-object map at a degree-`n` object, from the base functorial factorization. -/
noncomputable def Zmap (x : {x : R // r.deg x = n}) :
    Z S L Q ffd.factorizationData x ⟶ Z S' L Q ffd.factorizationData x :=
  ffd.mapZ (aSquare T x.2 w)

lemma Zmap_ℓ (x : {x : R // r.deg x = n}) :
    (data S L Q ffd.factorizationData x).ℓ ≫ Zmap T L Q ffd w x =
      latchingMap r T.θ x.2.le ≫ (data S' L Q ffd.factorizationData x).ℓ := by
  change (pushout.inr _ _ ≫ _) ≫ ffd.mapZ _ = _ ≫ pushout.inr _ _ ≫ _
  rw [Category.assoc, ffd.i_mapZ]
  change pushout.inr _ _ ≫ Amap T x.2 ≫ _ = _
  rw [inr_Amap_assoc]

lemma Zmap_m (x : {x : R // r.deg x = n}) :
    Zmap T L Q ffd w x ≫ (data S' L Q ffd.factorizationData x).m =
      (data S L Q ffd.factorizationData x).m ≫ matchingMap r T.θ x.2.le := by
  change ffd.mapZ _ ≫ _ ≫ pullback.snd _ _ = (_ ≫ pullback.snd _ _) ≫ _
  rw [ffd.mapZ_p_assoc]
  change _ ≫ Bmap T x.2 ≫ _ = _
  rw [Bmap_snd, Category.assoc]

lemma φ_Zmap (x : {x : R // r.deg x = n}) :
    φ S L Q ffd.factorizationData x ≫ Zmap T L Q ffd w x = u.app x.1 ≫ φ S' L Q ffd.factorizationData x := by
  change (pushout.inl _ _ ≫ _) ≫ ffd.mapZ _ = _ ≫ pushout.inl _ _ ≫ _
  rw [Category.assoc, ffd.i_mapZ]
  change pushout.inl _ _ ≫ Amap T x.2 ≫ _ = _
  rw [inl_Amap_assoc]

lemma Zmap_ψ (x : {x : R // r.deg x = n}) :
    Zmap T L Q ffd w x ≫ ψ S' L Q ffd.factorizationData x = ψ S L Q ffd.factorizationData x ≫ v.app x.1 := by
  change ffd.mapZ _ ≫ _ ≫ pullback.fst _ _ = (_ ≫ pullback.fst _ _) ≫ _
  rw [ffd.mapZ_p_assoc]
  change _ ≫ Bmap T x.2 ≫ _ = _
  rw [Bmap_fst, Category.assoc]

open Glue in
/-- Components of the extended map of middle objects on `R_{≤n}`. -/
noncomputable def θApp (y : (le r n).FullSubcategory) :
    (extend r (data S L Q ffd.factorizationData)).obj y ⟶
      (extend r (data S' L Q ffd.factorizationData)).obj y :=
  if h : r.deg y.obj < n then
    eqToHom (Xo_lt (data S L Q ffd.factorizationData) y.property h) ≫ T.θ.app ⟨y.obj, h⟩ ≫
      eqToHom (Xo_lt (data S' L Q ffd.factorizationData) y.property h).symm
  else
    eqToHom (Xo_eq (data S L Q ffd.factorizationData) y.property (by have := y.property; omega)) ≫
      Zmap T L Q ffd w ⟨y.obj, by have := y.property; omega⟩ ≫
      eqToHom (Xo_eq (data S' L Q ffd.factorizationData) y.property (by have := y.property; omega)).symm

open Glue in
lemma θApp_lt (y : (le r n).FullSubcategory) (h : r.deg y.obj < n) :
    θApp T L Q ffd w y = eqToHom (Xo_lt (data S L Q ffd.factorizationData) y.property h) ≫
      T.θ.app ⟨y.obj, h⟩ ≫ eqToHom (Xo_lt (data S' L Q ffd.factorizationData) y.property h).symm :=
  dite_eq_left h

open Glue in
lemma θApp_eq (y : (le r n).FullSubcategory) (h : r.deg y.obj = n) :
    θApp T L Q ffd w y = eqToHom (Xo_eq (data S L Q ffd.factorizationData) y.property h) ≫
      Zmap T L Q ffd w ⟨y.obj, h⟩ ≫ eqToHom (Xo_eq (data S' L Q ffd.factorizationData) y.property h).symm :=
  dite_eq_right (by omega)

open Glue in
/-- The extended map of middle objects. -/
noncomputable def θExt :
    extend r (data S L Q ffd.factorizationData) ⟶ extend r (data S' L Q ffd.factorizationData) :=
  natTransOfPure r (θApp T L Q ffd w)
    (fun {y z} i hi => by
      have hzy := r.le₁ _ hi
      have hy := y.property
      rw [extend_map_inv _ i hi, extend_map_inv _ i hi]
      by_cases hy' : r.deg y.obj < n
      · rw [θApp_lt _ _ _ _ _ y hy', θApp_lt _ _ _ _ _ z (by omega), invPart_lt _ _ _ _ hy',
          invPart_lt _ _ _ _ hy']
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← T.θ.naturality_assoc]
      · by_cases hz : r.deg z.obj < n
        · rw [θApp_eq _ _ _ _ _ y (by omega), θApp_lt _ _ _ _ _ z hz, invPart_eq _ _ _ _ (by omega) hz,
            invPart_eq _ _ _ _ (by omega) hz]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          congr 1
          rw [reassoc_of% (Zmap_m T L Q ffd w ⟨y.obj, by omega⟩), matchingMap_matchπ_assoc]
        · have hid := r.identities_of_prop₁_of_eq hi (by omega)
          obtain ⟨y, hy⟩ := y
          obtain ⟨z, hz⟩ := z
          obtain ⟨i⟩ := i
          dsimp only at hid
          cases hid
          rw [invPart_id, invPart_id]
          simp)
    (fun {z y} p hp => by
      have hzy := r.le₂ _ hp
      have hy := y.property
      rw [extend_map_dir _ p hp, extend_map_dir _ p hp]
      by_cases hy' : r.deg y.obj < n
      · rw [θApp_lt _ _ _ _ _ y hy', θApp_lt _ _ _ _ _ z (by omega), dirPart_lt _ _ _ _ hy',
          dirPart_lt _ _ _ _ hy']
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← T.θ.naturality_assoc]
      · by_cases hz : r.deg z.obj < n
        · rw [θApp_eq _ _ _ _ _ y (by omega), θApp_lt _ _ _ _ _ z hz, dirPart_eq _ _ _ _ (by omega) hz,
            dirPart_eq _ _ _ _ (by omega) hz]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          congr 1
          have h₂ := Zmap_ℓ T L Q ffd w ⟨y.obj, by omega⟩
          simp only [Category.assoc] at h₂
          rw [reassoc_of% h₂, latchι_latchingMap_assoc]
        · have hid := r.identities_of_prop₂_of_eq hp (by omega)
          obtain ⟨y, hy⟩ := y
          obtain ⟨z, hz⟩ := z
          obtain ⟨p⟩ := p
          dsimp only at hid
          cases hid
          rw [dirPart_id, dirPart_id]
          simp)

/-- The stage map at the next level. -/
noncomputable def stepMap :
    StageMap u v (step S L Q ffd.factorizationData) (step S' L Q ffd.factorizationData) where
  θ := Functor.whiskerLeft (ObjectProperty.ιOfLE (lt_succ_le r n)) (θExt T L Q ffd w)
  wi := by
    ext y
    change iApp S L Q _ ⟨y.obj, _⟩ ≫ θApp T L Q ffd w ⟨y.obj, _⟩ =
      u.app y.obj ≫ iApp S' L Q _ ⟨y.obj, _⟩
    by_cases h : r.deg y.obj < n
    · rw [iApp_lt _ _ _ _ _ h, θApp_lt _ _ _ _ _ _ h, iApp_lt _ _ _ _ _ h]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc, ← Category.assoc]
      exact NatTrans.congr_app T.wi ⟨y.obj, h⟩ =≫ _
    · have h' : r.deg y.obj = n := by have := y.property; change r.deg y.obj < n + 1 at this; omega
      rw [iApp_eq _ _ _ _ _ h', θApp_eq _ _ _ _ _ _ h', iApp_eq _ _ _ _ _ h']
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% (φ_Zmap T L Q ffd w ⟨y.obj, h'⟩)]
  wp := by
    ext y
    change θApp T L Q ffd w ⟨y.obj, _⟩ ≫ pApp S' L Q _ ⟨y.obj, _⟩ =
      pApp S L Q _ ⟨y.obj, _⟩ ≫ v.app y.obj
    by_cases h : r.deg y.obj < n
    · rw [θApp_lt _ _ _ _ _ _ h, pApp_lt _ _ _ _ _ h, pApp_lt _ _ _ _ _ h]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      congr 1
      exact NatTrans.congr_app T.wp ⟨y.obj, h⟩
    · have h' : r.deg y.obj = n := by have := y.property; change r.deg y.obj < n + 1 at this; omega
      rw [θApp_eq _ _ _ _ _ _ h', pApp_eq _ _ _ _ _ h', pApp_eq _ _ _ _ _ h']
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      congr 1
      exact Zmap_ψ T L Q ffd w ⟨y.obj, h'⟩

end Factorization

namespace Factorization

variable (L Q : MorphismProperty C) (ffd : FunctorialFactorizationData L Q)
variable {F G F' G' : R ⥤ C} {f : F ⟶ G} {f' : F' ⟶ G'} {u : F ⟶ F'} {v : G ⟶ G'}
  (w : u ≫ f' = f ≫ v)

variable (r) in
/-- The stage maps over a square, at every level. -/
noncomputable def stageMaps : ∀ n, StageMap u v (stages (r := r) f L Q ffd.factorizationData n)
    (stages (r := r) f' L Q ffd.factorizationData n)
  | 0 => ⟨Functor.whiskerLeft (lt r 0).ι u, by
      ext y
      exact absurd y.property (Nat.not_lt_zero _), by
      ext y
      exact NatTrans.congr_app w y.obj⟩
  | n + 1 => stepMap (stageMaps n) L Q ffd w

lemma stageMaps_succ_app {n : ℕ} (y : R) (hy : r.deg y < n) :
    (stageMaps r L Q ffd w (n + 1)).θ.app ⟨y, Nat.lt_succ_of_lt hy⟩ =
      eqToHom (Functor.congr_obj (step_compat (stages f L Q ffd.factorizationData n) L Q _) ⟨y, hy⟩) ≫
        (stageMaps r L Q ffd w n).θ.app ⟨y, hy⟩ ≫
          eqToHom (Functor.congr_obj (step_compat (stages f' L Q ffd.factorizationData n) L Q _)
            ⟨y, hy⟩).symm :=
  θApp_lt (stageMaps r L Q ffd w n) L Q ffd w ⟨y, hy.le⟩ hy

lemma stageMaps_app {m N : ℕ} (h : m ≤ N) (y : R) (hy : r.deg y < m) :
    (stageMaps r L Q ffd w N).θ.app ⟨y, lt_of_lt_of_le hy h⟩ =
      eqToHom ((tower f L Q ffd.factorizationData).objEq h y hy) ≫
        (stageMaps r L Q ffd w m).θ.app ⟨y, hy⟩ ≫
          eqToHom ((tower f' L Q ffd.factorizationData).objEq h y hy).symm := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hmN ih =>
    rw [stageMaps_succ_app L Q ffd w y (lt_of_lt_of_le hy hmN), ih]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    rfl

lemma stageMaps_top {N : ℕ} (x : R) (hx : r.deg x < N) :
    (stageMaps r L Q ffd w (r.deg x + 1)).θ.app ⟨x, Nat.lt_succ_self _⟩ =
      eqToHom ((tower f L Q ffd.factorizationData).objEq' x hx).symm ≫
        (stageMaps r L Q ffd w N).θ.app ⟨x, hx⟩ ≫
          eqToHom ((tower f' L Q ffd.factorizationData).objEq' x hx) := by
  rw [stageMaps_app L Q ffd w (Nat.succ_le_of_lt hx) x (Nat.lt_succ_self _)]
  simp

lemma θ_natural_aux {x y : R} (g : x ⟶ y) {N : ℕ} (hx : r.deg x < N) (hy : r.deg y < N) :
    (tower f L Q ffd.factorizationData).mapAt N hx hy g ≫
        (stageMaps r L Q ffd w (r.deg y + 1)).θ.app ⟨y, Nat.lt_succ_self _⟩ =
      (stageMaps r L Q ffd w (r.deg x + 1)).θ.app ⟨x, Nat.lt_succ_self _⟩ ≫
        (tower f' L Q ffd.factorizationData).mapAt N hx hy g := by
  rw [Tower.mapAt, Tower.mapAt, stageMaps_top L Q ffd w x hx, stageMaps_top L Q ffd w y hy]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  exact (stageMaps r L Q ffd w N).θ.naturality (X := ⟨x, hx⟩) (Y := ⟨y, hy⟩)
    (ObjectProperty.homMk g) =≫ _

/-- The glued map of middle objects over a square. -/
noncomputable def θInf : Hinf r f L Q ffd.factorizationData ⟶ Hinf r f' L Q ffd.factorizationData where
  app x := (stageMaps r L Q ffd w (r.deg x + 1)).θ.app ⟨x, Nat.lt_succ_self _⟩
  naturality _ _ g := θ_natural_aux L Q ffd w g _ _

lemma iInf_θInf : u ≫ iInf r f' L Q ffd.factorizationData =
    iInf r f L Q ffd.factorizationData ≫ θInf L Q ffd w :=
  NatTrans.ext (funext fun x =>
    (NatTrans.congr_app (stageMaps r L Q ffd w (r.deg x + 1)).wi ⟨x, Nat.lt_succ_self _⟩).symm)

lemma θInf_pInf : θInf L Q ffd w ≫ pInf r f' L Q ffd.factorizationData =
    pInf r f L Q ffd.factorizationData ≫ v :=
  NatTrans.ext (funext fun x =>
    NatTrans.congr_app (stageMaps r L Q ffd w (r.deg x + 1)).wp ⟨x, Nat.lt_succ_self _⟩)

end Factorization

namespace Factorization

variable (L Q : MorphismProperty C) (ffd : FunctorialFactorizationData L Q)

lemma stageMaps_id {F G : R ⥤ C} {f : F ⟶ G} (w : 𝟙 F ≫ f = f ≫ 𝟙 G) :
    ∀ n, (stageMaps r L Q ffd w n).θ = 𝟙 _
  | 0 => by ext; rfl
  | n + 1 => by
    have ih := stageMaps_id w n
    ext y
    change θApp (stageMaps r L Q ffd w n) L Q ffd w ⟨y.obj, _⟩ = 𝟙 _
    by_cases h : r.deg y.obj < n
    · rw [θApp_lt _ _ _ _ _ _ h, ih]
      simp
    · have h' : r.deg y.obj = n := by have := y.property; change r.deg y.obj < n + 1 at this; omega
      rw [θApp_eq _ _ _ _ _ _ h']
      have hsq : aSquare (stageMaps r L Q ffd w n) h' w = 𝟙 _ := by
        refine Arrow.hom_ext _ _ ?_ ?_
        · refine pushout.hom_ext ?_ ?_
          · change pushout.inl _ _ ≫ Amap _ h' = pushout.inl _ _ ≫ 𝟙 _
            rw [inl_Amap]
            simp
          · change pushout.inr _ _ ≫ Amap _ h' = pushout.inr _ _ ≫ 𝟙 _
            rw [inr_Amap, ih, latchingMap_id]
            simp
        · refine pullback.hom_ext ?_ ?_
          · change Bmap _ h' ≫ pullback.fst _ _ = 𝟙 _ ≫ pullback.fst _ _
            rw [Bmap_fst]
            simp
          · change Bmap _ h' ≫ pullback.snd _ _ = 𝟙 _ ≫ pullback.snd _ _
            rw [Bmap_snd, ih, matchingMap_id]
            simp
      change _ ≫ ffd.mapZ (aSquare (stageMaps r L Q ffd w n) h' w) ≫ _ = _
      rw [hsq, ffd.mapZ_id]
      simp

lemma stageMaps_comp {F G F' G' F'' G'' : R ⥤ C} {f : F ⟶ G} {f' : F' ⟶ G'} {f'' : F'' ⟶ G''}
    {u : F ⟶ F'} {v : G ⟶ G'} {u' : F' ⟶ F''} {v' : G' ⟶ G''} (w : u ≫ f' = f ≫ v)
    (w' : u' ≫ f'' = f' ≫ v') (w'' : (u ≫ u') ≫ f'' = f ≫ (v ≫ v')) :
    ∀ n, (stageMaps r L Q ffd w'' n).θ = (stageMaps r L Q ffd w n).θ ≫ (stageMaps r L Q ffd w' n).θ
  | 0 => by ext; rfl
  | n + 1 => by
    have ih := stageMaps_comp w w' w'' n
    ext y
    change θApp (stageMaps r L Q ffd w'' n) L Q ffd w'' ⟨y.obj, _⟩ =
      θApp (stageMaps r L Q ffd w n) L Q ffd w ⟨y.obj, _⟩ ≫
        θApp (stageMaps r L Q ffd w' n) L Q ffd w' ⟨y.obj, _⟩
    by_cases h : r.deg y.obj < n
    · rw [θApp_lt _ _ _ _ _ _ h, θApp_lt _ _ _ _ _ _ h, θApp_lt _ _ _ _ _ _ h, ih]
      simp
    · have h' : r.deg y.obj = n := by have := y.property; change r.deg y.obj < n + 1 at this; omega
      rw [θApp_eq _ _ _ _ _ _ h', θApp_eq _ _ _ _ _ _ h', θApp_eq _ _ _ _ _ _ h']
      have hsq : aSquare (stageMaps r L Q ffd w'' n) h' w'' =
          aSquare (stageMaps r L Q ffd w n) h' w ≫ aSquare (stageMaps r L Q ffd w' n) h' w' := by
        refine Arrow.hom_ext _ _ ?_ ?_
        · refine pushout.hom_ext ?_ ?_
          · change pushout.inl _ _ ≫ Amap _ h' = pushout.inl _ _ ≫ Amap _ h' ≫ Amap _ h'
            rw [inl_Amap, inl_Amap_assoc, inl_Amap]
            simp
          · change pushout.inr _ _ ≫ Amap _ h' = pushout.inr _ _ ≫ Amap _ h' ≫ Amap _ h'
            rw [inr_Amap, inr_Amap_assoc, inr_Amap, ih, latchingMap_comp_assoc]
        · refine pullback.hom_ext ?_ ?_
          · change Bmap _ h' ≫ pullback.fst _ _ = (Bmap _ h' ≫ Bmap _ h') ≫ pullback.fst _ _
            rw [Bmap_fst, Category.assoc, Bmap_fst, Bmap_fst_assoc]
            simp
          · change Bmap _ h' ≫ pullback.snd _ _ = (Bmap _ h' ≫ Bmap _ h') ≫ pullback.snd _ _
            rw [Bmap_snd, Category.assoc, Bmap_snd, Bmap_snd_assoc, ih, matchingMap_comp]
      change _ ≫ ffd.mapZ (aSquare (stageMaps r L Q ffd w'' n) h' w'') ≫ _ =
        (_ ≫ ffd.mapZ (aSquare (stageMaps r L Q ffd w n) h' w) ≫ _) ≫
          _ ≫ ffd.mapZ (aSquare (stageMaps r L Q ffd w' n) h' w') ≫ _
      rw [hsq, ffd.mapZ_comp]
      simp

end Factorization

variable (r) in
/-- The class of diagram maps all of whose relative latching maps lie in `L`. -/
def relL (L : MorphismProperty C) : MorphismProperty (R ⥤ C) := fun _ _ g => ∀ x, L (relLatch r g x)

variable (r) in
/-- The class of diagram maps all of whose relative matching maps lie in `Q`. -/
def relQ (Q : MorphismProperty C) : MorphismProperty (R ⥤ C) := fun _ _ g => ∀ x, Q (relMatch r g x)

variable (r) in
/-- **Functorial Reedy factorizations.** Chosen functorial base factorizations for `(L, Q)`
(respecting isomorphisms) give a functorial factorization of maps of diagrams into a map with all
relative latching maps in `L` followed by a map with all relative matching maps in `Q`;
functoriality is on the arrow category, including identities and composition. -/
noncomputable def reedyFunctorialFactorization (L Q : MorphismProperty C) [L.RespectsIso]
    [Q.RespectsIso] (ffd : FunctorialFactorizationData L Q) :
    FunctorialFactorizationData (relL r L) (relQ r Q) where
  Z :=
    { obj := fun f => Factorization.Hinf r f.hom L Q ffd.factorizationData
      map := fun φ => Factorization.θInf L Q ffd (Arrow.w φ)
      map_id := fun f => NatTrans.ext (funext fun x =>
        NatTrans.congr_app (Factorization.stageMaps_id L Q ffd (Arrow.w (𝟙 f)) (r.deg x + 1)) ⟨x, _⟩)
      map_comp := fun φ ψ => NatTrans.ext (funext fun x =>
        NatTrans.congr_app (Factorization.stageMaps_comp L Q ffd (Arrow.w φ) (Arrow.w ψ)
          (Arrow.w (φ ≫ ψ)) (r.deg x + 1)) ⟨x, _⟩) }
  i :=
    { app := fun f => Factorization.iInf r f.hom L Q ffd.factorizationData
      naturality := fun _ _ φ => Factorization.iInf_θInf L Q ffd (Arrow.w φ) }
  p :=
    { app := fun f => Factorization.pInf r f.hom L Q ffd.factorizationData
      naturality := fun _ _ φ => Factorization.θInf_pInf L Q ffd (Arrow.w φ) }
  fac := by
    ext f : 2
    exact Factorization.iInf_pInf L Q ffd.factorizationData
  hi f x := (L.arrow_mk_iso_iff (Factorization.relLatchIso L Q ffd.factorizationData x)).1
    (ffd.factorizationData _).hi
  hp f x := (Q.arrow_mk_iso_iff (Factorization.relMatchIso L Q ffd.factorizationData x)).1
    (ffd.factorizationData _).hp

section Model

variable (r) [ModelCategory C]

/-- **Both Reedy factorizations are functorial**: chosen functorial factorizations for
`(Cof, Fib ∩ W)` and `(Cof ∩ W, Fib)` in `C` give functorial factorizations for
`(Cof_R, Fib_R ∩ W_R)` and `(Cof_R ∩ W_R, Fib_R)` on Reedy diagrams. -/
noncomputable def reedyFunctorialFactorizations
    (ffd₁ : FunctorialFactorizationData (cofibrations C) (trivialFibrations C))
    (ffd₂ : FunctorialFactorizationData (trivialCofibrations C) (fibrations C)) :
    FunctorialFactorizationData (cofibrations (ReedyDiagram r C)) (trivialFibrations (ReedyDiagram r C)) ×
      FunctorialFactorizationData (trivialCofibrations (ReedyDiagram r C)) (fibrations (ReedyDiagram r C)) :=
  ⟨(reedyFunctorialFactorization r _ _ ffd₁).ofLE (fun _ _ _ h => h)
      (fun _ _ g h => (reedyTrivFib_iff r g).2 h),
    (reedyFunctorialFactorization r _ _ ffd₂).ofLE (fun _ _ g h => (reedyTrivCof_iff r g).2 h)
      (fun _ _ _ h => h)⟩

end Model

end Reedy

end StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization
