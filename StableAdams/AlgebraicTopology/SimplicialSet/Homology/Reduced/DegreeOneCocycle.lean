module

public import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.BottomHomologyIso
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import StableAdams.Algebra.Homology.ChainComplex.HomologyOne
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Degree-one cocycles on reduced chains

For a pointed simplicial set `X`, maps out of the reduced chains `ZT_R(X_n)` are the functions
`X_n → (R ⟶ T)` vanishing at the base point (`tfun`, `tfun_injective`, `exists_tfun`), naturally in
`X` (`tfun_map`). The degree-`2 → 1` differential acts by `g ↦ g ∘ d₀ - g ∘ d₁ + g ∘ d₂` (`tfun_d`).

**`isIso_redHomology_one`**: a map `f : X ⟶ Y` of pointed simplicial sets with one vertex induces an
isomorphism `H̃₁(X; R) ≅ H̃₁(Y; R)` as soon as every pointed degree-`1` cocycle `X₁ → (R ⟶ T)` extends uniquely
along `f₁` to a pointed cocycle `Y₁ → (R ⟶ T)`, for every `T`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology HomologicalComplex

universe u

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaConnectivity

variable (R : ModuleCat.{u} ℤ)

theorem ι_sigmaConst_map {α β : Type u} (f : α → β) (a : α) :
    Sigma.ι (fun _ : α => R) a ≫ (sigmaConst.obj R).map (TypeCat.ofHom f) = Sigma.ι (fun _ : β => R) (f a) := by
  simp [sigmaConst]

variable {R}

/-- The projection `∐_X R ⟶ ZT_R(X)`. -/
def zπ (X : Pointed.{u}) : (sigmaConst.obj R).obj X.X ⟶ (ZT R).obj X := cokernel.π (ptSummand R X)

theorem ptSummand_zπ (X : Pointed.{u}) : ptSummand R X ≫ zπ X = 0 := cokernel.condition _

theorem zπ_map {X Y : Pointed.{u}} (f : X ⟶ Y) :
    zπ X ≫ (ZT R).map f = (sigmaConst.obj R).map (TypeCat.ofHom f.toFun) ≫ zπ Y := π_ZT_map R f

instance (X : Pointed.{u}) : Epi (zπ (R := R) X) := coequalizer.π_epi

/-- Descent along `zπ`. -/
def zdesc {X : Pointed.{u}} {T : ModuleCat.{u} ℤ} (g : (sigmaConst.obj R).obj X.X ⟶ T)
    (h : ptSummand R X ≫ g = 0) : (ZT R).obj X ⟶ T := cokernel.desc _ g h

theorem zπ_zdesc {X : Pointed.{u}} {T : ModuleCat.{u} ℤ} (g : (sigmaConst.obj R).obj X.X ⟶ T)
    (h : ptSummand R X ≫ g = 0) : zπ X ≫ zdesc g h = g := cokernel.π_desc _ _ _

/-- The test function of a map out of `ZT_R(X)`. -/
def tfun {X : Pointed.{u}} {T : ModuleCat.{u} ℤ} (k : (ZT R).obj X ⟶ T) : X → (R ⟶ T) :=
  fun x => Sigma.ι (fun _ : X.X => R) x ≫ zπ X ≫ k

theorem tfun_injective {X : Pointed.{u}} {T : ModuleCat.{u} ℤ} {k k' : (ZT R).obj X ⟶ T}
    (h : tfun k = tfun k') : k = k' := by
  rw [← cancel_epi (zπ X)]
  refine Sigma.hom_ext _ _ fun x => ?_
  exact congrFun h x

theorem tfun_point {X : Pointed.{u}} {T : ModuleCat.{u} ℤ} (k : (ZT R).obj X ⟶ T) : tfun k X.point = 0 := by
  have h : Sigma.ι (fun _ : X.X => R) X.point = Sigma.ι (fun _ : PUnit.{u + 1} => R) PUnit.unit ≫ ptSummand R X :=
    (ι_sigmaConst_map R (ptFun X) PUnit.unit).symm
  simp only [tfun]
  rw [h, Category.assoc, ← Category.assoc (ptSummand R X), ptSummand_zπ, zero_comp, comp_zero]

theorem exists_tfun {X : Pointed.{u}} {T : ModuleCat.{u} ℤ} (g : X → (R ⟶ T)) (hg : g X.point = 0) :
    ∃ k : (ZT R).obj X ⟶ T, tfun k = g := by
  have h0 : ptSummand R X ≫ Sigma.desc g = 0 := by
    refine Sigma.hom_ext _ _ fun p => ?_
    rw [← Category.assoc, ι_sigmaConst_map, Sigma.ι_desc, comp_zero]
    exact hg
  refine ⟨zdesc (Sigma.desc g) h0, funext fun x => ?_⟩
  simp only [tfun]
  rw [zπ_zdesc, Sigma.ι_desc]

theorem tfun_map {X Y : Pointed.{u}} {T : ModuleCat.{u} ℤ} (f : X ⟶ Y) (k : (ZT R).obj Y ⟶ T) :
    tfun ((ZT R).map f ≫ k) = fun x => tfun k (f.toFun x) := by
  funext x
  simp only [tfun]
  rw [← Category.assoc (zπ X), zπ_map, Category.assoc, ← Category.assoc (Sigma.ι _ x), ι_sigmaConst_map]

theorem tfun_sub {X : Pointed.{u}} {T : ModuleCat.{u} ℤ} (k k' : (ZT R).obj X ⟶ T) :
    tfun (k - k') = tfun k - tfun k' := by
  funext x
  simp only [tfun, Pi.sub_apply, Preadditive.comp_sub]

theorem tfun_add {X : Pointed.{u}} {T : ModuleCat.{u} ℤ} (k k' : (ZT R).obj X ⟶ T) :
    tfun (k + k') = tfun k + tfun k' := by
  funext x
  simp only [tfun, Pi.add_apply, Preadditive.comp_add]

theorem tfun_zero {X : Pointed.{u}} {T : ModuleCat.{u} ℤ} : tfun (0 : (ZT R).obj X ⟶ T) = 0 := by
  funext x
  simp only [tfun, Pi.zero_apply, comp_zero]

/-- The face maps `X₂ → X₁` on elements. -/
abbrev face (X : PtSSet.{u}) (i : Fin 3) : X.obj (op ⦋2⦌) → X.obj (op ⦋1⦌) :=
  (X.map (SimplexCategory.δ i).op).toFun

theorem redChains_d_two_one (X : PtSSet.{u}) :
    (redChains R X).d 2 1 = (ZT R).map (X.map (SimplexCategory.δ (0 : Fin 3)).op) -
      (ZT R).map (X.map (SimplexCategory.δ (1 : Fin 3)).op) +
        (ZT R).map (X.map (SimplexCategory.δ (2 : Fin 3)).op) := by
  rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two]
  rw [show ((-1 : ℤ) ^ 2) = 1 by norm_num, one_smul, ← sub_eq_add_neg]
  rfl

/-- **The differential on test functions.** -/
theorem tfun_d (X : PtSSet.{u}) {T : ModuleCat.{u} ℤ} (k : (ZT R).obj (X.obj (op ⦋1⦌)) ⟶ T) :
    tfun ((redChains R X).d 2 1 ≫ k) = fun x => tfun k (face X 0 x) - tfun k (face X 1 x) + tfun k (face X 2 x) := by
  rw [redChains_d_two_one, Preadditive.add_comp, Preadditive.sub_comp, tfun_add, tfun_sub, tfun_map, tfun_map,
    tfun_map]
  rfl

/-- Pointed cocycles. -/
def IsPtCocycle (X : PtSSet.{u}) {T : ModuleCat.{u} ℤ} (g : X.obj (op ⦋1⦌) → (R ⟶ T)) : Prop :=
  g (X.obj (op ⦋1⦌)).point = 0 ∧ ∀ x, g (face X 0 x) - g (face X 1 x) + g (face X 2 x) = 0

theorem d_comp_eq_zero_iff (X : PtSSet.{u}) {T : ModuleCat.{u} ℤ} (k : (ZT R).obj (X.obj (op ⦋1⦌)) ⟶ T) :
    (redChains R X).d 2 1 ≫ k = 0 ↔ IsPtCocycle X (tfun k) := by
  constructor
  · intro h
    refine ⟨tfun_point k, fun x => ?_⟩
    have := congrFun (tfun_d X k) x
    rw [h, tfun_zero] at this
    exact this.symm
  · intro h
    apply tfun_injective
    rw [tfun_d, tfun_zero]
    funext x
    exact h.2 x

/-- **`H̃₁(f)` is an isomorphism when pointed cocycles extend uniquely.** -/
theorem isIso_redHomology_one {X Y : PtSSet.{u}} (f : X ⟶ Y)
    (hX : IsZero ((redChains R X).X 0)) (hY : IsZero ((redChains R Y).X 0))
    (h : ∀ (T : ModuleCat.{u} ℤ) (g : X.obj (op ⦋1⦌) → (R ⟶ T)), IsPtCocycle X g →
      ∃! g' : Y.obj (op ⦋1⦌) → (R ⟶ T), IsPtCocycle Y g' ∧ (fun x => g' ((f.app (op ⦋1⦌)).toFun x)) = g) :
    IsIso (homologyMap (redChainsMap R f) 1) := by
  refine isIso_homologyMap_one _ hX hY fun T k hk => ?_
  have hφ : (redChainsMap R f).f 1 = (ZT R).map (f.app (op ⦋1⦌)) := rfl
  obtain ⟨g', ⟨hg'c, hg'f⟩, hg'u⟩ := h T (tfun k) ((d_comp_eq_zero_iff X k).1 hk)
  obtain ⟨l, hl⟩ := exists_tfun g' hg'c.1
  refine ⟨l, ⟨(d_comp_eq_zero_iff Y l).2 (hl ▸ hg'c), ?_⟩, ?_⟩
  · apply tfun_injective
    rw [hφ, tfun_map, hl]
    exact hg'f
  · rintro l' ⟨hl'0, hl'1⟩
    apply tfun_injective
    rw [hl]
    refine hg'u _ ⟨(d_comp_eq_zero_iff Y l').1 hl'0, ?_⟩
    rw [← hl'1, hφ, tfun_map]

end StableAdams.ConnectiveComplexKTheory.HZ
