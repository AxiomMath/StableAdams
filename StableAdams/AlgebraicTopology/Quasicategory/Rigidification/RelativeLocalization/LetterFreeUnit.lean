module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.LetterFree
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.HomMapMono
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `ℓ` on the letter-free part

For a monomorphism `i : L ⟶ K` surjective on vertices:

* **`siq_inj`**, **`siq_surj`**: in every degree, `S(𝔖 i)` is injective on morphisms of
  `S(𝔖L, 𝔖L)` and its image is exactly the letter-free morphisms of `S(𝔖K, 𝔖L)`;
* `rV : 𝔖L(a, b) ≅ HV(i a, i b)` (`𝔖 i` on homs) and `siV : S(𝔖L, 𝔖L)(a, b) ≅ HVS(i a, i b)`
  (`S(𝔖 i)` on homs), both isomorphisms of simplicial sets;
* `rV_ellV`: `rV ≫ ℓ = ℓ ≫ siV`;
* **`ellV_weak_of`**: if `ℓ : 𝔖L ⥤ S(𝔖L, 𝔖L)` is homwise weak, then `ℓ : HV(x, y) ⟶ HVS(x, y)`
  is weak for all vertices `x, y` of `K`.
-/

open CategoryTheory Limits Opposite MonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration

open _root_.SSet StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair
  StableAdams.GammaSpaceHomotopyTheory.DwyerKanFreeMap StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.PiLatch StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.SLocU
  StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.StdLocNat

variable {K L : SSet.{u}} {i : L ⟶ K} [Mono i]
  (hs : Function.Surjective (i.app (op (SimplexCategory.mk 0)))) {q : ℕ}

lemma eqToHom_sandwich {C : Type*} [Category C] {X Y : C} (h1 : X = X) (h2 : Y = Y)
    (f : X ⟶ Y) : eqToHom h1 ≫ f ≫ eqToHom h2 = f := by simp

lemma C1_map {a b : KV L} (t : lw (Mx (𝟙 L) q) a ⟶ lw (Mx (𝟙 L) q) b) :
    (siq i hs q).map ((ΛL L q).map t) = (ΛK i q).map ((Wl i q).map t) := by
  have := Functor.congr_hom (C1 hs (q := q)) t
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at this
  exact this

/-- **`S(𝔖 i)` is injective on morphisms in every degree.** -/
theorem siq_inj {a b : KV L}
    {g g' : (markLq (𝟙 L) q).Q.obj (toDeg q (rob a)) ⟶ (markLq (𝟙 L) q).Q.obj (toDeg q (rob b))}
    (h : (siq i hs q).map g = (siq i hs q).map g') : g = g' := by
  obtain ⟨t, rfl⟩ := ΛL_surj g
  obtain ⟨t', rfl⟩ := ΛL_surj g'
  have h0 := (C1_map hs t).symm.trans (h.trans (C1_map hs t'))
  have h1 := congrArg (Rl i hs q).map (ΛK_inj h0)
  have h3 := (map_eq_of_comp_id (Wl_Rl hs (q := q)) t).symm.trans
    (h1.trans (map_eq_of_comp_id (Wl_Rl hs (q := q)) t'))
  have h2 := (cancel_mono _).1 ((cancel_epi _).1 h3)
  rw [h2]

/-- **The image of `S(𝔖 i)` is exactly the letter-free morphisms.** -/
theorem siq_surj {a b : KV L}
    (h : (markLq i q).Q.obj (toDeg q (rob (i.app _ a))) ⟶
      (markLq i q).Q.obj (toDeg q (rob (i.app _ b)))) (hh : lets h = []) :
    ∃ g : (markLq (𝟙 L) q).Q.obj (toDeg q (rob a)) ⟶ (markLq (𝟙 L) q).Q.obj (toDeg q (rob b)),
      (siq i hs q).map g = h := by
  obtain ⟨t, rfl⟩ := ΛK_surj h hh
  have e1 : (lw (Mx (𝟙 L) q) a : LW (Mx (𝟙 L) q)) = (Rl i hs q).obj (lw (Mx i q) (i.app _ a)) :=
    congrArg (lw (Mx (𝟙 L) q)) ((eV i hs).symm_apply_apply a).symm
  have e2 : (Rl i hs q).obj (lw (Mx i q) (i.app _ b)) = (lw (Mx (𝟙 L) q) b : LW (Mx (𝟙 L) q)) :=
    congrArg (lw (Mx (𝟙 L) q)) ((eV i hs).symm_apply_apply b)
  refine ⟨(ΛL L q).map (eqToHom e1 ≫ (Rl i hs q).map t ≫ eqToHom e2), ?_⟩
  refine (C1_map hs _).trans ?_
  congr 1
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
    map_eq_of_comp_id (Rl_Wl hs)]
  simp only [eqToHom_trans_assoc, Category.assoc, eqToHom_trans]
  exact eqToHom_sandwich _ _ t

lemma siq_lets {a b : KV L}
    (g : (markLq (𝟙 L) q).Q.obj (toDeg q (rob a)) ⟶ (markLq (𝟙 L) q).Q.obj (toDeg q (rob b))) :
    lets ((siq i hs q).map g) = [] := by
  obtain ⟨t, rfl⟩ := ΛL_surj g
  exact (congrArg lets (C1_map hs t)).trans (ΛK_lets _)

/-! ### Simplicial isomorphisms -/

lemma isIso_of_bij {X Y : SSet.{u}} (f : X ⟶ Y) (hf : ∀ q : ℕ,
    Function.Bijective (f.app (op (SimplexCategory.mk q)))) : IsIso f := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun n => ?_
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = op (SimplexCategory.mk q) := ⟨n.unop.len, rfl⟩
  exact (isIso_iff_bijective _).2 (hf q)

variable (i) in
/-- **`S(𝔖 i)` on homs, onto the letter-free part.** -/
def siV (a b : KV L) :
    sHomL (allMark L) (rob a) (rob b) ⟶ (HVS i hs (i.app _ a) (i.app _ b) : SSet.{u}) :=
  SSet.Subcomplex.lift ((si i hs).map (rob a) (rob b)) (by
    rintro U _ ⟨g, rfl⟩
    exact siq_lets hs (q := U.unop.len) g)

lemma siV_app {a b : KV L} (g : (sHomL (allMark L) (rob a) (rob b)).obj (op (SimplexCategory.mk q))) :
    ((siV i hs a b).app _ g).1 = (siq i hs q).map g := rfl

instance siV_isIso (a b : KV L) : IsIso (siV i hs a b) := by
  refine isIso_of_bij _ fun q => ⟨fun g g' h => siq_inj hs (congrArg Subtype.val h), fun h => ?_⟩
  obtain ⟨g, hg⟩ := siq_surj hs (q := q) h.1 h.2
  exact ⟨g, Subtype.ext hg⟩

variable (i) in
/-- **`𝔖 i` on homs, onto the `L`-words.** -/
def rV (a b : KV L) : HB (K := L) a b ⟶ (HV i (i.app _ a) (i.app _ b) : SSet.{u}) :=
  SSet.Subcomplex.lift ((rigMap i).map (Rig.mk a) (Rig.mk b)) (by
    rintro U _ ⟨w, rfl⟩
    exact markLq_rigMap (i := i) (q := U.unop.len) a b w)

instance rV_isIso (a b : KV L) : IsIso (rV i a b) := by
  refine isIso_of_bij _ fun q => ⟨fun w w' h => ?_, fun f => ?_⟩
  · have := (mono_iff_injective _).1 (HomwiseAnodyneRigidification.mono_app_aux i a b q)
    exact this (congrArg Subtype.val h)
  · obtain ⟨w, hw⟩ := markLq_lift (i := i) (q := q) (x' := a) (y' := b) f.1 f.2
    exact ⟨w, Subtype.ext hw⟩

/-- **`rV ≫ ℓ = ℓ ≫ siV`.** -/
lemma rV_ellV (a b : KV L) :
    rV i a b ≫ ellV i hs (i.app _ a) (i.app _ b) =
      (lFun (allMark L)).map (rob a) (rob b) ≫ siV i hs a b := by
  ext U w
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, U = op (SimplexCategory.mk q) := ⟨U.unop.len, rfl⟩
  apply Subtype.ext
  exact (siq_Q hs (q := q) (X := toDeg q (rob a)) (Y := toDeg q (rob b)) w).symm

/-- **`ℓ` on the `L`-words is weak** as soon as `ℓ : 𝔖L ⥤ S(𝔖L, 𝔖L)` is homwise weak. -/
theorem ellV_weak_of
    (hL : ∀ x y : RigS L, SSetW.IsWeakEquivalence ((lFun (allMark L)).map x y)) (x y : KV K) :
    SSetW.IsWeakEquivalence (ellV i hs x y) := by
  obtain ⟨a, rfl⟩ := hs x
  obtain ⟨b, rfl⟩ := hs y
  have h1 : SSetW.IsWeakEquivalence (rV i a b ≫ ellV i hs (i.app _ a) (i.app _ b)) := by
    rw [rV_ellV]
    exact (hL _ _).comp (@SSetW.isWeakEquivalence_of_isIso _ _ _ (siV_isIso hs a b))
  exact SSetW.IsWeakEquivalence.of_comp_right
    (@SSetW.isWeakEquivalence_of_isIso _ _ _ (rV_isIso a b)) h1

end StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration
