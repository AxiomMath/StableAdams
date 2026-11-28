module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
public import StableAdams.AlgebraicTopology.Spectra.Sequential.SimplicialEnrichment
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Limits
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.ZeroSpectrum
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.Binary
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite products and wedges of spectra on stable homotopy groups

* every `π_q^{seq} = stableFunctor q` preserves finite products
  (`stableFunctor_preservesFiniteProducts`); elementwise, for every finite family and every
  actual limit fan, `x ↦ (π_q(p_j) x)_j` is a bijection `π_q(∏ E) → ∀ j, π_q(E_j)`
  (`bijective_stableHomotopyGroupMap_pi`);
* `π_q` preserves finite coproducts (`stableFunctor_preservesFiniteCoproducts`); elementwise,
  `x ↦ Σ_j π_q(i_j)(x_j)` is a bijection `(∀ j, π_q E_j) → π_q(⋁ E)`
  (`bijective_stableHomotopyGroupMap_sigma`); a map out of a binary wedge acts by the sum of its
  restrictions (`stableHomotopyGroupMap_coprod_desc`);
* `π_q` of the zero spectrum is zero (`isZero_stableFunctor_obj_zero`).

The zero morphisms of `Spectrum` are those of its zero object `Spectrum.zero`
(`spectrumHasZeroMorphisms`): a map is zero iff it factors through the zero spectrum.
-/

open CategoryTheory Limits

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.StableHomotopyFiniteProducts

open Spectrum

/-- The zero morphisms of sequential spectra: those factoring through the zero spectrum. -/
instance spectrumHasZeroMorphisms : HasZeroMorphisms Spectrum.{u} :=
  HasZeroObject.zeroMorphismsOfZeroObject

instance : HasColimits Spectrum.{u} := Spectrum.hasColimits
instance : HasFiniteProducts Spectrum.{u} := hasFiniteProducts_of_hasProducts _
instance : HasFiniteCoproducts Spectrum.{u} := hasFiniteCoproducts_of_hasCoproducts _

lemma zero_eq_factor {X Y : Spectrum.{u}} :
    (0 : X ⟶ Y) = (0 : X ⟶ Spectrum.zero) ≫ (0 : Spectrum.zero ⟶ Y) :=
  (zero_comp).symm

/-- `π_q` sends zero maps to zero maps. -/
lemma stableHomotopyGroupMap_zero {X Y : Spectrum.{u}} (q : ℤ) : stableHomotopyGroupMap (0 : X ⟶ Y) q = 0 := by
  rw [zero_eq_factor]
  exact stableHomotopyGroupMap_eq_zero_of_factor Spectrum.isZero_zero _ _ q

instance (q : ℤ) : (stableFunctor.{u} q).PreservesZeroMorphisms where
  map_zero X Y := stableHomotopyGroupMap_zero q

/-! ### Abelian-group criteria -/

/-- A binary fan of abelian groups whose pair map is bijective is a product. -/
def isLimitBinaryFanOfBijective {A B C : AddCommGrpCat.{u}} (f : C ⟶ A) (g : C ⟶ B)
    (h : Function.Bijective (fun x => (f x, g x))) : IsLimit (BinaryFan.mk f g) :=
  let e : C ≃+ A × B :=
    AddEquiv.ofBijective ((f.hom).prod g.hom) h
  BinaryFan.IsLimit.mk _ (fun l r => AddCommGrpCat.ofHom (e.symm.toAddMonoidHom.comp
      (l.hom.prod r.hom)))
    (fun l r => by
      ext x
      change (e (e.symm (l x, r x))).1 = l x
      rw [AddEquiv.apply_symm_apply])
    (fun l r => by
      ext x
      change (e (e.symm (l x, r x))).2 = r x
      rw [AddEquiv.apply_symm_apply])
    (fun l r m h1 h2 => by
      ext x
      apply e.injective
      change e (m x) = e (e.symm (l x, r x))
      rw [AddEquiv.apply_symm_apply]
      exact Prod.ext (ConcreteCategory.congr_hom h1 x) (ConcreteCategory.congr_hom h2 x))

/-- A binary cofan of abelian groups whose sum map is bijective is a coproduct. -/
def isColimitBinaryCofanOfBijective {A B C : AddCommGrpCat.{u}} (f : A ⟶ C) (g : B ⟶ C)
    (h : Function.Bijective (fun x : A × B => f x.1 + g x.2)) : IsColimit (BinaryCofan.mk f g) :=
  let e : A × B ≃+ C := AddEquiv.ofBijective ((f.hom).coprod g.hom) h
  BinaryCofan.IsColimit.mk _ (fun l r => AddCommGrpCat.ofHom
      ((l.hom.coprod r.hom).comp e.symm.toAddMonoidHom))
    (fun l r => by
      ext a
      have : e.symm (f a) = (a, 0) := by
        apply e.injective
        rw [AddEquiv.apply_symm_apply]
        change f a = f a + g 0
        rw [map_zero, add_zero]
      change l.hom.coprod r.hom (e.symm (f a)) = l a
      rw [this]
      change l a + r 0 = l a
      rw [map_zero, add_zero])
    (fun l r => by
      ext b
      have : e.symm (g b) = (0, b) := by
        apply e.injective
        rw [AddEquiv.apply_symm_apply]
        change g b = f 0 + g b
        rw [map_zero, zero_add]
      change l.hom.coprod r.hom (e.symm (g b)) = r b
      rw [this]
      change l 0 + r b = r b
      rw [map_zero, zero_add])
    (fun l r m h1 h2 => by
      ext c
      obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective c
      change m.hom (f a + g b) = l.hom.coprod r.hom (e.symm (e (a, b)))
      rw [AddEquiv.symm_apply_apply]
      refine (map_add m.hom (f a) (g b)).trans ?_
      exact congrArg₂ (· + ·) (ConcreteCategory.congr_hom h1 a) (ConcreteCategory.congr_hom h2 b))

/-! ### Preservation by `π_q` -/

instance (q : ℤ) (X Y : Spectrum.{u}) : PreservesLimit (pair X Y) (stableFunctor q) :=
  preservesLimit_of_preserves_limit_cone (prodIsProd X Y)
    ((isLimitMapConeBinaryFanEquiv _ _ _).symm
      (isLimitBinaryFanOfBijective _ _ (bijective_stableHomotopyGroupMap_prod (prodIsProd X Y) q)))

instance (q : ℤ) : PreservesLimitsOfShape (Discrete WalkingPair) (stableFunctor.{u} q) :=
  ⟨fun {K} => preservesLimit_of_iso_diagram _ (diagramIsoPair K).symm⟩

instance (q : ℤ) (X Y : Spectrum.{u}) : PreservesColimit (pair X Y) (stableFunctor q) :=
  preservesColimit_of_preserves_colimit_cocone (coprodIsCoprod X Y)
    ((isColimitMapCoconeBinaryCofanEquiv _ _ _).symm
      (isColimitBinaryCofanOfBijective _ _ (bijective_stableHomotopyGroupMap_coprod (coprodIsCoprod X Y) q)))

instance (q : ℤ) : PreservesColimitsOfShape (Discrete WalkingPair) (stableFunctor.{u} q) :=
  ⟨fun {K} => preservesColimit_of_iso_diagram _ (diagramIsoPair K).symm⟩

lemma isZero_stableFunctor_obj_zero (q : ℤ) : IsZero ((stableFunctor.{u} q).obj Spectrum.zero) :=
  isZero_stableHomotopyGroup_zero q

instance (q : ℤ) : PreservesLimit (Functor.empty.{0} Spectrum.{u}) (stableFunctor q) :=
  preservesLimit_of_preserves_limit_cone
    (IsTerminal.ofIso Spectrum.isTerminalZero (Iso.refl _) : IsLimit (asEmptyCone Spectrum.zero))
    ((isLimitMapConeEmptyConeEquiv _ _).symm (isZero_stableFunctor_obj_zero q).isTerminal)

instance (q : ℤ) : PreservesColimit (Functor.empty.{0} Spectrum.{u}) (stableFunctor q) :=
  preservesColimit_of_preserves_colimit_cocone
    (IsInitial.ofIso Spectrum.isInitialZero (Iso.refl _) : IsColimit (asEmptyCocone Spectrum.zero))
    ((isColimitMapCoconeEmptyCoconeEquiv _ _).symm (isZero_stableFunctor_obj_zero q).isInitial)

instance (q : ℤ) : PreservesLimitsOfShape (Discrete.{0} PEmpty) (stableFunctor.{u} q) :=
  preservesLimitsOfShape_pempty_of_preservesTerminal _

instance (q : ℤ) : PreservesColimitsOfShape (Discrete.{0} PEmpty) (stableFunctor.{u} q) :=
  preservesColimitsOfShape_pempty_of_preservesInitial _

/-- **`π_q` preserves finite products.** -/
instance stableFunctor_preservesFiniteProducts (q : ℤ) :
    PreservesFiniteProducts (stableFunctor.{u} q) :=
  PreservesFiniteProducts.of_preserves_binary_and_terminal _

/-- **`π_q` preserves finite coproducts.** -/
instance stableFunctor_preservesFiniteCoproducts (q : ℤ) (J : Type*) [Finite J] :
    PreservesColimitsOfShape (Discrete J) (stableFunctor.{u} q) :=
  PreservesFiniteCoproducts.of_preserves_binary_and_initial _ J

/-! ### Elementwise finite statements -/

lemma addCommGrp_sum_apply {P Q : AddCommGrpCat.{u}} {ι : Type*} (s : Finset ι)
    (f : ι → (P ⟶ Q)) (x : P) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddCommGrpCat.hom_add_apply, ih]

variable {J : Type} [Finite J]

/-- **Finite products of stable groups**: for an actual limit fan `(P, p_j)` of a finite family,
`x ↦ (π_q(p_j) x)_j : π_q P → ∀ j, π_q E_j` is bijective. -/
theorem bijective_stableHomotopyGroupMap_pi {E : J → Spectrum.{u}} {P : Spectrum.{u}} (p : ∀ j, P ⟶ E j)
    (hc : IsLimit (Fan.mk P p)) (q : ℤ) :
    Function.Bijective (fun (x : ToType (P.stableHomotopyGroup q)) (j : J) =>
      stableHomotopyGroupMap (p j) q x) := by
  have h : IsLimit (Fan.mk ((stableFunctor q).obj P) fun j => (stableFunctor q).map (p j)) :=
    isLimitMapConeFanMkEquiv _ _ _ (isLimitOfPreserves (stableFunctor q) hc)
  let e := h.conePointUniqueUpToIso
    (AddCommGrpCat.HasLimit.productLimitCone (fun j => (stableFunctor.{u} q).obj (E j))).isLimit
  have he : ∀ x j, e.hom x j = stableHomotopyGroupMap (p j) q x := by
    intro x j
    have := h.conePointUniqueUpToIso_hom_comp
      (AddCommGrpCat.HasLimit.productLimitCone
        (fun j => (stableFunctor.{u} q).obj (E j))).isLimit ⟨j⟩
    exact ConcreteCategory.congr_hom this x
  have : (fun (x : ToType (P.stableHomotopyGroup q)) (j : J) => stableHomotopyGroupMap (p j) q x) = e.hom := by
    funext x j; exact (he x j).symm
  rw [this]
  exact (ConcreteCategory.bijective_of_isIso e.hom)

/-- **Finite wedges of stable groups**: for an actual colimit cofan `(W, i_j)` of a finite family,
`x ↦ Σ_j π_q(i_j)(x_j) : (∀ j, π_q E_j) → π_q W` is bijective. -/
theorem bijective_stableHomotopyGroupMap_sigma [Fintype J] {E : J → Spectrum.{u}} {W : Spectrum.{u}}
    (i : ∀ j, E j ⟶ W) (hc : IsColimit (Cofan.mk W i)) (q : ℤ) :
    Function.Bijective (fun (x : ∀ j, ToType ((E j).stableHomotopyGroup q)) =>
      ∑ j, stableHomotopyGroupMap (i j) q (x j)) := by
  have h : IsColimit (Cofan.mk ((stableFunctor q).obj W) fun j => (stableFunctor q).map (i j)) :=
    isColimitMapCoconeCofanMkEquiv _ _ _ (isColimitOfPreserves (stableFunctor q) hc)
  let F : J → AddCommGrpCat.{u} := fun j => (stableFunctor.{u} q).obj (E j)
  let e := (biproduct.isColimit F).coconePointUniqueUpToIso h
  have hι : ∀ j, biproduct.ι F j ≫ e.hom = stableHomotopyGroupMap (i j) q := fun j =>
    (biproduct.isColimit F).comp_coconePointUniqueUpToIso_hom h ⟨j⟩
  let g := (AddCommGrpCat.biproductIsoPi F).symm ≪≫ e
  have hg : ∀ x : ∀ j, ToType ((E j).stableHomotopyGroup q), g.hom x =
      ∑ j, stableHomotopyGroupMap (i j) q (x j) := by
    intro x
    have hy : ∀ y : ToType (⨁ F), y = ∑ j, biproduct.ι F j (biproduct.π F j y) := by
      intro y
      have := ConcreteCategory.congr_hom (biproduct.total (f := F)) y
      rw [addCommGrp_sum_apply] at this
      exact this.symm
    change e.hom ((AddCommGrpCat.biproductIsoPi F).inv x) = _
    rw [hy ((AddCommGrpCat.biproductIsoPi F).inv x)]
    refine (map_sum (ConcreteCategory.hom e.hom) _ _).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have hπ : biproduct.π F j ((AddCommGrpCat.biproductIsoPi F).inv x) = x j :=
      ConcreteCategory.congr_hom (AddCommGrpCat.biproductIsoPi_inv_comp_π F j) x
    exact (congrArg (fun y => e.hom (biproduct.ι F j y)) hπ).trans
      (ConcreteCategory.congr_hom (hι j) (x j))
  have : (fun (x : ∀ j, ToType ((E j).stableHomotopyGroup q)) => ∑ j, stableHomotopyGroupMap (i j) q (x j)) =
      g.hom := by funext x; exact (hg x).symm
  rw [this]
  exact ConcreteCategory.bijective_of_isIso g.hom

/-- A map out of a binary wedge acts on `π_q` by the sum of its two restriction homomorphisms. -/
theorem stableHomotopyGroupMap_coprod_desc {E F Z : Spectrum.{u}} (f : E ⟶ Z) (g : F ⟶ Z) (q : ℤ)
    (a : ToType (E.stableHomotopyGroup q)) (b : ToType (F.stableHomotopyGroup q)) :
    stableHomotopyGroupMap (coprod.desc f g) q (stableHomotopyGroupMap coprod.inl q a + stableHomotopyGroupMap coprod.inr q b) =
      stableHomotopyGroupMap f q a + stableHomotopyGroupMap g q b := by
  rw [map_add, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← stableHomotopyGroupMap_comp,
    ← stableHomotopyGroupMap_comp, coprod.inl_desc, coprod.inr_desc]

variable [DecidableEq J]

end StableAdams.GammaSpaceHomotopyTheory.StableHomotopyFiniteProducts
