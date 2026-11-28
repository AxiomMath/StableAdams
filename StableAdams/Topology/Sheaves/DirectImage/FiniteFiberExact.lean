/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.Abelian
public import StableAdams.Topology.Sheaves.DirectImage.FiniteFiberStalk
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.Functors
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.Abelian
import StableAdams.AlgebraicGeometry.EtaleCohomology.DirectImage.FiniteAffineExact
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Exactness of finite-fibre direct images of sheaves on spaces

`IsFiniteClosed f` bundles the hypotheses of the stalk formula: `f` is a closed map, its fibres
are fibre-separated (`FibreSeparated`, implied by `T2Space X`), and every fibre is finite.

* `stalkProdIso`: the isomorphism `stalk_y (f_* F) ≅ ∏_{x ∈ f⁻¹{y}} F_x` of
  `isIso_stalkProd`; `stalkProd_naturality` gives naturality in the sheaf;
* `isZero_stalk_pushforward_of_isEmpty`: empty fibres have zero stalks;
* `epi_stalk_of_epi`, `epi_of_epi_stalk`: epimorphisms of abelian sheaves are detected and
  preserved by stalks (Mathlib's `exact_iff_stalkFunctor_map_exact`);
* **`preservesEpimorphisms_pushforward`**, **`preservesHomology_pushforward`**: `f_*` is exact;
  **`shortExact_map_pushforward`**.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite Topology AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

namespace FiniteAnalytic

/-- Closed with finite, fibre-separated fibres. -/
structure IsFiniteClosed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) :
    Prop where
  isClosedMap : IsClosedMap f
  fibreSeparated : FibreSeparated f
  finite_fib : ∀ y, Finite (Fib f y)

lemma IsFiniteClosed.of_t2 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    {f : X → Y} (hf : IsClosedMap f) (hfin : ∀ y, (f ⁻¹' {y}).Finite) : IsFiniteClosed f where
  isClosedMap := hf
  fibreSeparated := fibreSeparated_of_t2 f
  finite_fib y := (hfin y).to_subtype

lemma assoc4 {C : Type*} [Category C] {P Q R S T : C} (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ S)
    (d : S ⟶ T) : (a ≫ b ≫ c) ≫ d = a ≫ b ≫ c ≫ d := by
  simp only [Category.assoc]

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- **The stalk-product isomorphism.** -/
def stalkProdIso (hf : IsFiniteClosed f) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (y : Y) :
    (f _* F.presheaf).stalk y ≅ ∏ᶜ (fun x : Fib f y => F.presheaf.stalk x.1) :=
  haveI := hf.finite_fib y
  have := isIso_stalkProd f F y hf.isClosedMap hf.fibreSeparated
  asIso (stalkProd f F y)

@[simp]
lemma stalkProdIso_hom (hf : IsFiniteClosed f) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (y : Y) :
    (stalkProdIso f hf F y).hom = stalkProd f F y := rfl

/-- **Germ/projection equation of the isomorphism.** -/
@[reassoc]
lemma germ_stalkProdIso_π (hf : IsFiniteClosed f) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (y : Y)
    (U : Opens Y) (hy : y ∈ U) (x : Fib f y) :
    (f _* F.presheaf).germ U y hy ≫ (stalkProdIso f hf F y).hom ≫ Pi.π _ x =
      F.presheaf.germ ((Opens.map f).obj U) x.1 (fib_mem f y hy x) :=
  germ_stalkProd_π f F y U hy x

/-- **Naturality in the sheaf.** -/
@[reassoc]
lemma stalkProd_naturality {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (α : F ⟶ G) (y : Y) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map
        ((TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).map α.hom) ≫ stalkProd f G y =
      stalkProd f F y ≫ Limits.Pi.map (fun x : Fib f y =>
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x.1).map α.hom) := by
  refine TopCat.Presheaf.stalk_hom_ext (f _* F.presheaf) fun U hy => Pi.hom_ext _ _ fun x => ?_
  have h1 := TopCat.Presheaf.stalkFunctor_map_germ_assoc U y hy
    ((TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).map α.hom) (stalkProd f G y ≫ Pi.π _ x)
  have h2 := germ_stalkProd_π f G y U hy x
  have h3 := germ_stalkProd_π_assoc f F y U hy x
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x.1).map α.hom)
  have h4 := TopCat.Presheaf.stalkFunctor_map_germ ((Opens.map f).obj U) x.1 (fib_mem f y hy x)
    α.hom
  have h5 := Limits.Pi.map_π (fun x : Fib f y =>
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x.1).map α.hom) x
  exact (assoc4 _ _ _ _).trans (h1.trans ((congrArg (_ ≫ ·) h2).trans (h4.symm.trans
    (h3.symm.trans ((congrArg (fun t => _ ≫ _ ≫ t) h5.symm).trans (assoc4 _ _ _ _).symm)))))

/-- **Empty fibres have zero stalks.** -/
theorem isZero_stalk_pushforward_of_isEmpty (hf : IsFiniteClosed f)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (y : Y) [IsEmpty (Fib f y)] :
    IsZero ((f _* F.presheaf).stalk y) := by
  refine IsZero.of_iso ?_ (stalkProdIso f hf F y)
  have : Subsingleton (ToType (∏ᶜ (fun x : Fib f y => F.presheaf.stalk x.1))) :=
    (Concrete.productEquiv (fun x : Fib f y => F.presheaf.stalk x.1)).subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

section exact

open ZeroObject

variable {Z : TopCat.{u}}

/-- Epimorphisms of abelian sheaves are epimorphisms on stalks. -/
lemma epi_stalk_of_epi {G G' : TopCat.Sheaf AddCommGrpCat.{u} Z} (g : G ⟶ G') [Epi g] (z : Z) :
    Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z).map g.hom) := by
  let S := ShortComplex.mk g (0 : G' ⟶ 0) (by simp)
  have hS : S.Exact := (S.exact_iff_epi rfl).2 ‹_›
  have h := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).1 hS z
  exact ((S.map (TopCat.Sheaf.forget AddCommGrpCat.{u} Z ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z)).exact_iff_epi
    (show (TopCat.Sheaf.forget AddCommGrpCat.{u} Z ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z).map (0 : G' ⟶ 0) = 0 from
        Functor.map_zero _ _ _)).1 h

/-- A morphism of abelian sheaves that is epi on every stalk is epi. -/
lemma epi_of_epi_stalk {G G' : TopCat.Sheaf AddCommGrpCat.{u} Z} (g : G ⟶ G')
    (h : ∀ z : Z, Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z).map g.hom)) : Epi g := by
  let S := ShortComplex.mk g (0 : G' ⟶ 0) (by simp)
  refine (S.exact_iff_epi rfl).1 ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).2 fun z => ?_)
  exact ((S.map (TopCat.Sheaf.forget AddCommGrpCat.{u} Z ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z)).exact_iff_epi
    (show (TopCat.Sheaf.forget AddCommGrpCat.{u} Z ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z).map (0 : G' ⟶ 0) = 0 from
        Functor.map_zero _ _ _)).2 (h z)

/-- The stalk of `f_* g` through the stalk-product isomorphisms. -/
lemma stalk_pushforward_map_eq (hf : IsFiniteClosed f) {G G' : TopCat.Sheaf AddCommGrpCat.{u} X}
    (g : G ⟶ G') (y : Y) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map
        ((TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).map g.hom) =
      (stalkProdIso f hf G y).hom ≫ Limits.Pi.map (fun x : Fib f y =>
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x.1).map g.hom) ≫
          (stalkProdIso f hf G' y).inv := by
  exact ((Iso.eq_comp_inv _).2 (stalkProd_naturality f g y)).trans (Category.assoc _ _ _)

/-- **`f_*` preserves epimorphisms.** -/
theorem epi_pushforward_map (hf : IsFiniteClosed f) {G G' : TopCat.Sheaf AddCommGrpCat.{u} X}
    (g : G ⟶ G') [Epi g] : Epi ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map g) := by
  apply epi_of_epi_stalk
  intro y
  have := fun x : Fib f y => epi_stalk_of_epi g x.1
  have := StrictHenselization.epi_piMap_addCommGrp (fun x : Fib f y =>
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x.1).map g.hom)
  change Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map
    ((TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).map g.hom))
  rw [stalk_pushforward_map_eq f hf g y]
  exact epi_comp' (inferInstance : Epi (stalkProdIso f hf G y).hom)
    (epi_comp' this (inferInstance : Epi (stalkProdIso f hf G' y).inv))

theorem preservesEpimorphisms_pushforward (hf : IsFiniteClosed f) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).PreservesEpimorphisms :=
  ⟨fun g _ => epi_pushforward_map f hf g⟩

instance additive_pushforward : (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- **`f_*` is exact.** -/
theorem preservesHomology_pushforward (hf : IsFiniteClosed f) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).PreservesHomology := by
  have := preservesEpimorphisms_pushforward f hf
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- **`f_*` preserves short exact sequences.** -/
theorem shortExact_map_pushforward (hf : IsFiniteClosed f)
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)} (hS : S.ShortExact) :
    (S.map (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f)).ShortExact := by
  have := preservesHomology_pushforward f hf
  have := preservesEpimorphisms_pushforward f hf
  have := hS.mono_f
  have := hS.epi_g
  exact hS.map (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f)

end exact

end FiniteAnalytic

end StableAdams.EtaleHomotopyType
