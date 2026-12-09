module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.KanComplex
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Homotopy.Equiv
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Anodyne extensions are weak equivalences

For an anodyne extension `i : A ⟶ B` (`anodyneExtensions i`) and a Kan complex `Z`:

* every `A ⟶ Z` extends along `i` (`exists_ext`);
* two maps `B ⟶ Z` agreeing on `A` are simplicially homotopic (`exists_homotopy_of_eq`), by
  lifting against the anodyne inclusion `range i ∪ B × ∂Δ[1] ⟶ B × Δ[1]`.

Applied to the singular complexes `Sing T` (Kan complexes, `singularComplex_kanComplex`) through the
realization–singular adjunction, this exhibits a homotopy inverse of `|i|`, so `|i|` is a homotopy
equivalence and in particular a weak homotopy equivalence (`anodyneExtensions_le_weakEquivalences`).
-/

open CategoryTheory Limits MorphismProperty MonoidalCategory Simplicial Opposite HomotopicalAlgebra
open scoped Topology.Homotopy

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace KanQuillen

open SSet SSet.modelCategoryQuillen

variable {A B Z : SSet.{u}} {i : A ⟶ B}

lemma hasLiftingProperty_terminal (hi : anodyneExtensions i) [KanComplex Z] :
    HasLiftingProperty i (terminal.from Z) :=
  hi _ (mem_fibrations (terminal.from Z))

/-- Maps into a Kan complex extend along anodyne extensions. -/
lemma exists_ext (hi : anodyneExtensions i) [KanComplex Z] (g : A ⟶ Z) :
    ∃ G : B ⟶ Z, i ≫ G = g := by
  have := hasLiftingProperty_terminal (Z := Z) hi
  have sq : CommSq g i (terminal.from Z) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

lemma anodyne_range_ι (hi : anodyneExtensions i) [Mono i] :
    anodyneExtensions (Subcomplex.range i).ι :=
  (anodyneExtensions.arrow_mk_iso_iff
    (Arrow.isoMk (f := Arrow.mk i) (g := Arrow.mk (Subcomplex.range i).ι)
      (asIso (Subcomplex.toRange i)) (Iso.refl B) (by simp))).1 hi

/-- The union `range i ∪ B × ∂Δ[1]` inside `B × Δ[1]`. -/
abbrev cylUnion (i : A ⟶ B) : (B ⊗ Δ[1]).Subcomplex :=
  (Subcomplex.range i).unionProd ∂Δ[1]

/-- On `range i ∪ B × ∂Δ[1]`, the map which is `G₁` where the second coordinate is the vertex `1`
and `G₀` elsewhere. -/
noncomputable def cylUnionDesc (G₀ G₁ : B ⟶ Z) (h : i ≫ G₀ = i ≫ G₁) :
    (cylUnion i : SSet.{u}) ⟶ Z where
  app n := TypeCat.ofHom fun z =>
    if (stdSimplex.objEquiv z.1.2).toOrderHom 0 = 1 then G₁.app n z.1.1 else G₀.app n z.1.1
  naturality n m θ := by
    ext z
    induction n using Opposite.rec with | op n => ?_
    induction m using Opposite.rec with | op m => ?_
    change (if (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map θ z.1.2)).toOrderHom 0 = 1 then
        G₁.app _ (B.map θ z.1.1) else G₀.app _ (B.map θ z.1.1)) =
      Z.map θ (if (stdSimplex.objEquiv z.1.2).toOrderHom 0 = 1 then G₁.app _ z.1.1
        else G₀.app _ z.1.1)
    have nat₀ := ConcreteCategory.congr_hom (G₀.naturality θ) z.1.1
    have nat₁ := ConcreteCategory.congr_hom (G₁.naturality θ) z.1.1
    have e : (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map θ z.1.2)).toOrderHom 0 =
        (stdSimplex.objEquiv z.1.2).toOrderHom (θ.unop.toOrderHom 0) := rfl
    rw [e]
    by_cases h1 : (stdSimplex.objEquiv z.1.2).toOrderHom 0 = 1
    · have h2 : (stdSimplex.objEquiv z.1.2).toOrderHom (θ.unop.toOrderHom 0) = 1 := by
        have := (stdSimplex.objEquiv z.1.2).toOrderHom.monotone (Fin.zero_le (θ.unop.toOrderHom 0))
        rw [h1] at this
        exact le_antisymm (Fin.le_last _) this
      rw [ite_eq_left h1, ite_eq_left h2]
      exact nat₁
    · rw [ite_eq_right h1]
      by_cases h2 : (stdSimplex.objEquiv z.1.2).toOrderHom (θ.unop.toOrderHom 0) = 1
      · rw [ite_eq_left h2]
        rcases (Subcomplex.mem_unionProd_iff _ _ z.1).1 z.2 with hb | hb
        · exact absurd ((boundary_one_const (d := n.len) z.1.2 hb _ _).symm.trans h2) h1
        · obtain ⟨a, ha⟩ := hb
          have hiθ := ConcreteCategory.congr_hom (i.naturality θ) a
          have key : G₁.app _ (B.map θ z.1.1) = G₀.app _ (B.map θ z.1.1) := by
            rw [← ha]
            rw [show B.map θ (i.app _ a) = i.app _ (A.map θ a) from hiθ.symm]
            exact (ConcreteCategory.congr_hom (NatTrans.congr_app h _) (A.map θ a)).symm
          rw [key]
          exact nat₀
      · rw [ite_eq_right h2]
        exact nat₀

lemma mem_cylUnion_ι (j : Fin 2) {n : SimplexCategoryᵒᵖ} (x : B.obj n) :
    (CartesianMonoidalCategory.lift (𝟙 B)
      (SSet.const (stdSimplex.obj₀Equiv.{u}.symm j))).app n x ∈ (cylUnion i).obj n := by
  exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (mem_cylBdry_ι (X := B) j x).2)

lemma cylUnionDesc_app (G₀ G₁ : B ⟶ Z) (h : i ≫ G₀ = i ≫ G₁) (n : SimplexCategoryᵒᵖ)
    (z : (cylUnion i : SSet.{u}).obj n) :
    (cylUnionDesc G₀ G₁ h).app n z =
      if (stdSimplex.objEquiv z.1.2).toOrderHom 0 = 1 then G₁.app n z.1.1 else G₀.app n z.1.1 :=
  rfl

/-- Two maps into a Kan complex that agree on the source of an anodyne extension are
simplicially homotopic. -/
lemma exists_homotopy_of_eq (hi : anodyneExtensions i) [Mono i] [KanComplex Z] (G₀ G₁ : B ⟶ Z)
    (h : i ≫ G₀ = i ≫ G₁) : ∃ H : B ⊗ Δ[1] ⟶ Z, ι₀ ≫ H = G₀ ∧ ι₁ ≫ H = G₁ := by
  have hU : anodyneExtensions (cylUnion i).ι :=
    anodyneExtensions_unionProd_ι' _ _ (anodyne_range_ι hi)
  have := hasLiftingProperty_terminal (Z := Z) hU
  have sq : CommSq (cylUnionDesc G₀ G₁ h) (cylUnion i).ι (terminal.from Z)
      (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  refine ⟨sq.lift, ?_, ?_⟩
  · ext n x
    have := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left n) ⟨_, mem_cylUnion_ι 0 x⟩
    exact this.trans ((cylUnionDesc_app G₀ G₁ h n ⟨_, mem_cylUnion_ι 0 x⟩).trans
      (ite_eq_right (fun h' => (by decide : ¬ ((0 : Fin 2) = 1)) h')))
  · ext n x
    have := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left n) ⟨_, mem_cylUnion_ι 1 x⟩
    exact this.trans ((cylUnionDesc_app G₀ G₁ h n ⟨_, mem_cylUnion_ι 1 x⟩).trans (ite_eq_left rfl))

/-! ### Realization -/

/-- **The realization of an anodyne extension is a homotopy equivalence.** -/
noncomputable def realHomotopyEquiv (hi : anodyneExtensions i) :
    ContinuousMap.HomotopyEquiv |A| |B| := by
  have : Mono i := anodyneExtensions_le_monomorphisms _ hi
  let adj := sSetTopAdj.{u}
  let G := (exists_ext (Z := TopCat.toSSet.obj (SSet.toTop.obj A)) hi
    (adj.homEquiv _ _ (𝟙 _))).choose
  have hG : i ≫ G = adj.homEquiv _ _ (𝟙 _) :=
    (exists_ext (Z := TopCat.toSSet.obj (SSet.toTop.obj A)) hi (adj.homEquiv _ _ (𝟙 _))).choose_spec
  let r : SSet.toTop.obj B ⟶ SSet.toTop.obj A := (adj.homEquiv _ _).symm G
  have hr : SSet.toTop.map i ≫ r = 𝟙 _ := by
    rw [← adj.homEquiv_naturality_left_symm, hG, Equiv.symm_apply_apply]
  have hcomp : i ≫ adj.homEquiv _ _ (r ≫ SSet.toTop.map i) = i ≫ adj.homEquiv _ _ (𝟙 _) := by
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left, ← Category.assoc, hr,
      Category.id_comp, Category.comp_id]
  let H := (exists_homotopy_of_eq hi _ _ hcomp).choose
  have hH := (exists_homotopy_of_eq hi _ _ hcomp).choose_spec
  let K : C(|B ⊗ Δ[1]|, |B|) := ((adj.homEquiv _ _).symm H).hom
  have hK : ∀ (j : B ⟶ B ⊗ Δ[1]) (φ : SSet.toTop.obj B ⟶ SSet.toTop.obj B),
      j ≫ H = adj.homEquiv _ _ φ → ∀ x, K (SSet.toTop.map j x) = φ x := by
    intro j φ hj x
    have := adj.homEquiv_naturality_left_symm j H
    rw [hj, Equiv.symm_apply_apply] at this
    exact (ConcreteCategory.congr_hom this x).symm
  exact {
    toFun := (SSet.toTop.map i).hom
    invFun := r.hom
    left_inv := by
      have : r.hom.comp (SSet.toTop.map i).hom = ContinuousMap.id _ := by
        rw [← TopCat.hom_comp, hr, TopCat.hom_id]
      rw [this]
    right_inv := by
      exact homotopic_of_cyl K (hK _ _ hH.1) (fun x => by
        rw [hK _ _ hH.2 x]; rfl) }

/-- **Anodyne extensions are weak equivalences.** -/
theorem anodyneExtensions_le_weakEquivalences :
    anodyneExtensions.{u} ≤ SSetW.weakEquivalences :=
  fun _ _ _ hi => IsWeakHomotopyEquivalence.of_homotopyEquiv (realHomotopyEquiv hi)

end KanQuillen

end StableAdams.GammaSpaceHomotopyTheory
