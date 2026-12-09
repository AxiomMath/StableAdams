/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.Analytification.ClosedBaseChange
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeZero.HypersurfaceComparison
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.FiberClassStalk
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The degree-zero stratum comparison for an arbitrary stratum

The data:
* `σ : AffPt A → Y` and a subset `W ⊆ Y`;
* a finite-type `ℂ`-algebra `C` with `q : A → C`;
* `ρ : AffPt C → W` with `ρ ≫ i = ptHom q ≫ σ`.

This generalises the comparison from the hypersurface `W = {δ = 0}` (with `C = A ⧸ √(G' δ)`) to any stratum, in
particular the iterated strata of the `ConsLoc` recursion.

* `gRestr`, `gPushApp`, **`gStratPushHom`**: the natural comparison `σ_* k ⟶ i_*(ρ_* k)`, by restriction of singular
  `H⁰` along `ρ⁻¹(i⁻¹ V) → σ⁻¹ V`; `gStratPushStalk_germ` is its germ formula.
* `gFib`, `gFibreClass_res`, `gFibreClass_push`: the fibre map `ρ⁻¹{z} → σ⁻¹{z}` and the fibre classes.
* **`gStratPushStalk_bijective`**: the stalk map at `z` is bijective under three assumptions:
  * the fibre map induces a bijection on `H⁰`;
  * the fibre classes of `σ_* k` at `z` detect germs and are all attained (for curve families, at every
    base point);
  * the fibre classes of `ρ_* k` at `z` are injective on arbitrarily small neighbourhoods (Serre sheets).

  The proof is `bijective_of_fibreClasses`.
-/
noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian MvPolynomial StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic
  AlgebraicGeometry StableAdams.EtaleHomotopyType.Artin StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech StableAdams.AlgebraicPermutativeCategories.AffPt

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable (k : Type) [Field k] {A C : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  [CommRing C] [Algebra ℂ C] [Algebra.FiniteType ℂ C] {Y : TopCat.{0}} (σ : TopCat.of (AffPt A) ⟶ Y)
  (W : Set Y) (q : A →ₐ[ℂ] C) (ρ : TopCat.of (AffPt C) ⟶ TopCat.of W)
  (hsq : ρ ≫ zIncl (Bs := Y) W = ptHom q ≫ σ)

omit [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ C] in
include hsq in
lemma gRestr_mem (V : Opens Y) (x : (Opens.map ρ).obj ((Opens.map (zIncl (Bs := Y) W)).obj V)) :
    ptHom q x.1 ∈ (Opens.map σ).obj V := by
  have h : (ρ ≫ zIncl (Bs := Y) W) x.1 ∈ V := x.2
  rw [hsq] at h
  exact h

/-- The restriction `ρ⁻¹(i⁻¹ V) → σ⁻¹ V`. -/
def gRestr (V : Opens Y) :
    TopCat.of ((Opens.map ρ).obj ((Opens.map (zIncl (Bs := Y) W)).obj V)) ⟶ TopCat.of ((Opens.map σ).obj V) :=
  TopCat.ofHom ⟨fun x => ⟨ptHom q x.1, gRestr_mem σ W q ρ hsq V x⟩,
    ((ptHom q).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The component of the general stratum comparison on sections over `V`. -/
@[irreducible] def gPushApp (V : Opens Y) :
    (kX k A).obj.obj (op ((Opens.map σ).obj V)) →+
      (kX k C).obj.obj (op ((Opens.map ρ).obj ((Opens.map (zIncl (Bs := Y) W)).obj V))) :=
  (sing0 k C _).symm.toAddMonoidHom.comp
    ((ConstCoh.Hmap k (TopCat.toSSet.map (gRestr σ W q ρ hsq V)) 0).toAddMonoidHom.comp
      (sing0 k A ((Opens.map σ).obj V)).toAddMonoidHom)

lemma sing0_gPushApp (V : Opens Y) (s : (kX k A).obj.obj (op ((Opens.map σ).obj V))) :
    sing0 k C _ (gPushApp k σ W q ρ hsq V s) =
      ConstCoh.Hmap k (TopCat.toSSet.map (gRestr σ W q ρ hsq V)) 0 (sing0 k A _ s) := by
  unfold gPushApp
  exact AddEquiv.apply_symm_apply _ _

set_option maxHeartbeats 1600000 in
/-- **The general degree-zero stratum comparison** `σ_* k ⟶ i_*(ρ_* k)`. -/
def gStratPushHom :
    (oPush σ).obj (kX k A) ⟶ (oPush (zIncl (Bs := Y) W)).obj ((oPush ρ).obj (kX k C)) where
  hom :=
    { app := fun V => AddCommGrpCat.ofHom (gPushApp k σ W q ρ hsq V.unop)
      naturality := fun V V' f => by
        refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s => ?_)
        change gPushApp k σ W q ρ hsq V'.unop ((kX k A).obj.map (homOfLE ((Opens.map σ).monotone f.unop.le)).op s) =
          (kX k C).obj.map
            (homOfLE ((Opens.map ρ).monotone ((Opens.map (zIncl (Bs := Y) W)).monotone f.unop.le))).op
            (gPushApp k σ W q ρ hsq V.unop s)
        have h1 := (Opens.map σ).monotone f.unop.le
        have h2 := (Opens.map ρ).monotone ((Opens.map (zIncl (Bs := Y) W)).monotone f.unop.le)
        have key : sing0 k C ((Opens.map ρ).obj ((Opens.map (zIncl (Bs := Y) W)).obj V'.unop))
            (gPushApp k σ W q ρ hsq V'.unop ((kX k A).obj.map (homOfLE h1).op s)) =
            sing0 k C ((Opens.map ρ).obj ((Opens.map (zIncl (Bs := Y) W)).obj V'.unop))
              ((kX k C).obj.map (homOfLE h2).op (gPushApp k σ W q ρ hsq V.unop s)) := by
          rw [sing0_gPushApp k σ W q ρ hsq V'.unop, sing0_res k A h1 s,
            sing0_res k C h2 (gPushApp k σ W q ρ hsq V.unop s), sing0_gPushApp k σ W q ρ hsq V.unop s]
          exact Hmap_comp_eq k 0 (gRestr σ W q ρ hsq V'.unop) (inclOp (homOfLE h1)) (inclOp (homOfLE h2))
            (gRestr σ W q ρ hsq V.unop) (by ext; rfl) _
        exact (sing0 k C ((Opens.map ρ).obj ((Opens.map (zIncl (Bs := Y) W)).obj V'.unop))).injective key }

lemma gStratPushHom_app (V : Opens Y) (s : (kX k A).obj.obj (op ((Opens.map σ).obj V))) :
    (gStratPushHom k σ W q ρ hsq).hom.app (op V) s = gPushApp k σ W q ρ hsq V s := rfl

/-- Germs through the general comparison followed by `stalkPushforward`. -/
lemma gStratPushStalk_germ (z : W) (V : Opens Y) (hV : (zIncl (Bs := Y) W) z ∈ V)
    (s : (kX k A).obj.obj (op ((Opens.map σ).obj V))) :
    TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} (zIncl (Bs := Y) W) ((oPush ρ).obj (kX k C)).obj z
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} ((zIncl (Bs := Y) W) z)).map
          (gStratPushHom k σ W q ρ hsq).hom (TopCat.Presheaf.germ ((oPush σ).obj (kX k A)).obj V _ hV s)) =
      TopCat.Presheaf.germ ((oPush ρ).obj (kX k C)).obj ((Opens.map (zIncl (Bs := Y) W)).obj V) z hV
        (gPushApp k σ W q ρ hsq V s) := by
  have h1 := TopCat.Presheaf.stalkFunctor_map_germ V ((zIncl (Bs := Y) W) z) hV (gStratPushHom k σ W q ρ hsq).hom
  have h2 := TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{0} (zIncl (Bs := Y) W)
    ((oPush ρ).obj (kX k C)).obj V z hV
  have h := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2)))
  exact congrArg (fun φ => (ConcreteCategory.hom φ) s) h

omit [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ C] in
include hsq in
lemma gFib_mem (z : W) (x : ρ ⁻¹' ({z} : Set W)) :
    ptHom q x.1 ∈ σ ⁻¹' ({(zIncl (Bs := Y) W) z} : Set Y) := by
  have h : (ρ ≫ zIncl (Bs := Y) W) x.1 = (zIncl (Bs := Y) W) z := congrArg Subtype.val x.2
  rw [hsq] at h
  exact h

/-- The fibre map `ρ⁻¹{z} → σ⁻¹{z}`. -/
def gFib (z : W) : TopCat.of (ρ ⁻¹' ({z} : Set W)) ⟶ TopCat.of (σ ⁻¹' ({(zIncl (Bs := Y) W) z} : Set Y)) :=
  TopCat.ofHom ⟨fun x => ⟨ptHom q x.1, gFib_mem σ W q ρ hsq z x⟩,
    ((ptHom q).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

omit [Algebra.FiniteType ℂ A] in
/-- Naturality of the fibre classes of `ρ_* k`. -/
lemma gFibreClass_res (z : W) {V' V : Opens (TopCat.of W)} (h : V' ≤ V) (hz : z ∈ V')
    (u : (kX k C).obj.obj (op ((Opens.map ρ).obj V))) :
    ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl ρ (Set.singleton_subset_iff.2 hz))) 0
        (sing0 k C ((Opens.map ρ).obj V') ((kX k C).obj.map (homOfLE ((Opens.map ρ).monotone h)).op u)) =
      ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl ρ (Set.singleton_subset_iff.2 (h hz)))) 0
        (sing0 k C ((Opens.map ρ).obj V) u) :=
  (congrArg (ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl ρ (Set.singleton_subset_iff.2 hz))) 0)
    (sing0_res k C ((Opens.map ρ).monotone h) u)).trans (Hmap_comp_eq' k 0 _ _ _ (by ext; rfl) _)

/-- The comparison carries the fibre classes of `σ_* k` to those of `ρ_* k`. -/
lemma gFibreClass_push (z : W) (V : Opens Y) (hV : (zIncl (Bs := Y) W) z ∈ V)
    (s : (kX k A).obj.obj (op ((Opens.map σ).obj V))) :
    ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl ρ (Set.singleton_subset_iff.2
        (show z ∈ (Opens.map (zIncl (Bs := Y) W)).obj V from hV)))) 0
        (sing0 k C ((Opens.map ρ).obj ((Opens.map (zIncl (Bs := Y) W)).obj V)) (gPushApp k σ W q ρ hsq V s)) =
      ConstCoh.Hmap k (TopCat.toSSet.map (gFib σ W q ρ hsq z)) 0
        (ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl σ (Set.singleton_subset_iff.2 hV))) 0
          (sing0 k A ((Opens.map σ).obj V) s)) :=
  (congrArg (ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl ρ (Set.singleton_subset_iff.2
    (show z ∈ (Opens.map (zIncl (Bs := Y) W)).obj V from hV)))) 0) (sing0_gPushApp k σ W q ρ hsq V s)).trans
    (Hmap_comp_eq k 0 _ _ _ _ (by ext; rfl) _)

/-- **Stalk bijectivity of the general stratum comparison.** Assume that the fibre map `ρ⁻¹{z} → σ⁻¹{z}` induces a
bijection on `H⁰`. Assume also that the fibre classes of `σ_* k` at `z` detect germs and are all attained (for curve families), and that those of `ρ_* k` at `z` are injective on arbitrarily small neighbourhoods (Serre
sheets). Then the stalk map of `σ_* k ⟶ i_*(ρ_* k)` at `z` is bijective. -/
theorem gStratPushStalk_bijective (z : W)
    (hrf : Function.Bijective (ConstCoh.Hmap k (TopCat.toSSet.map (gFib σ W q ρ hsq z)) 0))
    (hσ0 : ∀ (V : Opens Y) (hV : (zIncl (Bs := Y) W) z ∈ V) (s : (kX k A).obj.obj (op ((Opens.map σ).obj V))),
      ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl σ (Set.singleton_subset_iff.2 hV))) 0 (sing0 k A ((Opens.map σ).obj V) s) = 0 →
        TopCat.Presheaf.germ ((oPush σ).obj (kX k A)).obj V _ hV s = 0)
    (hσsurj : ∀ e : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (σ ⁻¹' ({(zIncl (Bs := Y) W) z} : Set Y)))) 0,
      ∃ (V : Opens Y) (hV : (zIncl (Bs := Y) W) z ∈ V) (s : (kX k A).obj.obj (op ((Opens.map σ).obj V))),
        ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl σ (Set.singleton_subset_iff.2 hV))) 0 (sing0 k A ((Opens.map σ).obj V) s) = e)
    (hρinj : ∀ V : Opens (TopCat.of W), z ∈ V → ∃ V' : Opens (TopCat.of W), ∃ hz : z ∈ V', V' ≤ V ∧
      Function.Injective (ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl ρ (Set.singleton_subset_iff.2 hz))) 0)) :
    Function.Bijective (ConcreteCategory.hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} ((zIncl (Bs := Y) W) z)).map
        (gStratPushHom k σ W q ρ hsq).hom ≫ TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} (zIncl (Bs := Y) W)
          ((oPush ρ).obj (kX k C)).obj z)) := by
  let E := ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (ρ ⁻¹' ({z} : Set W)))) 0
  let T := ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} ((zIncl (Bs := Y) W) z)).map
    (gStratPushHom k σ W q ρ hsq).hom ≫ TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} (zIncl (Bs := Y) W)
      ((oPush ρ).obj (kX k C)).obj z).hom
  have hb := bijective_of_fibreClasses (zIncl (Bs := Y) W) ((oPush σ).obj (kX k A)).obj
    ((oPush ρ).obj (kX k C)).obj z E T (fun V => gPushApp k σ W q ρ hsq V)
    (fun V hV s => gStratPushStalk_germ k σ W q ρ hsq z V hV s)
    (fun V hV => (ConstCoh.Hmap k (TopCat.toSSet.map (gFib σ W q ρ hsq z)) 0).toAddMonoidHom.comp
      ((ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl σ (Set.singleton_subset_iff.2 hV))) 0).toAddMonoidHom.comp
        (sing0 k A ((Opens.map σ).obj V)).toAddMonoidHom))
    (fun V hz => (ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl ρ (Set.singleton_subset_iff.2 hz))) 0).toAddMonoidHom.comp
        (sing0 k C ((Opens.map ρ).obj V)).toAddMonoidHom)
    (fun {V' V} h hz u => gFibreClass_res k W ρ z h hz u)
    (fun V hV s => gFibreClass_push k σ W q ρ hsq z V hV s)
    (fun V hV s h0 => hσ0 V hV s (hrf.1 (h0.trans (map_zero _).symm)))
    (fun e => by
      obtain ⟨e', rfl⟩ := hrf.2 e
      obtain ⟨V, hV, s, hs⟩ := hσsurj e'
      exact ⟨V, hV, s, congrArg (ConstCoh.Hmap k (TopCat.toSSet.map (gFib σ W q ρ hsq z)) 0) hs⟩)
    (fun V hz => by
      obtain ⟨V', hz', hV', hinj⟩ := hρinj V hz
      exact ⟨V', hz', hV', hinj.comp (sing0 k C _).injective⟩)
  exact hb

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
