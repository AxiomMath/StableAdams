module

public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.RealizedStructureMap
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Finite
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplicial homotopies realize to homotopies; trivial fibrations are weak equivalences

* `homotopic_of_homotopy`: a map `H : X ⊗ Δ[1] ⟶ Y` with `ι₀ ≫ H = f` and `ι₁ ≫ H = g` realizes to a
  homotopy `|f| ≃ |g|` (using `|X ⊗ Δ[1]| ≃ₜ |X| × |Δ[1]|`).
* `isWeakEquivalence_of_rlp_I`: a map with the right lifting property against all boundary
  inclusions (a trivial fibration) has a section `s` and a fibrewise homotopy `s ∘ p ≃ 1`, hence its
  realization is a weak homotopy equivalence.
-/

open CategoryTheory Limits MorphismProperty MonoidalCategory Simplicial Opposite
open scoped Topology.Homotopy

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace KanQuillen

open SSet SSet.modelCategoryQuillen RealizationPiZero ProdSimplex

instance : PathConnectedSpace |(Δ[1] : SSet.{u})| := by
  have : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc (0 : ℝ) 1).isPathConnected
      ⟨0, by simp⟩)
  exact Spectrum.intervalHomeo.surjective.pathConnectedSpace Spectrum.intervalHomeo.continuous

lemma const_eq_comp {X Y : SSet.{u}} (y : Y _⦋0⦌) :
    (SSet.const y : X ⟶ Y) = PtSSet.toStdZero X ≫ SSet.const y := by
  ext K x
  change Y.map _ y = Y.map _ y
  rfl

/-- The realized constant map has a single value. -/
lemma toTop_const_apply {X Y : SSet.{u}} (y : Y _⦋0⦌) (a b : |X|) :
    SSet.toTop.map (SSet.const y : X ⟶ Y) a = SSet.toTop.map (SSet.const y : X ⟶ Y) b := by
  rw [const_eq_comp, Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  congr 1
  exact Subsingleton.elim (h := (stdSimplexHomeo 0).symm.injective.subsingleton) _ _

section Homotopy

variable {X Y : SSet.{u}}

/-- The realized end vertex `|Δ[1]|`. -/
noncomputable def endPt (i : Fin 2) : |(Δ[1] : SSet.{u})| :=
  SSet.toTop.map (SSet.const (stdSimplex.obj₀Equiv.{u}.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    (stdSimplexHomeo 0 default)

lemma productHomeo_toTop_lift (i : Fin 2) (x : |X|) :
    productHomeoOfCompact X Δ[1] (SSet.toTop.map
      (CartesianMonoidalCategory.lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm i))) x) =
      (x, endPt i) := by
  change coordEquiv _ _ _ = _
  rw [coordEquiv_apply]
  unfold coord
  refine Prod.ext ?_ ?_
  · change (SSet.toTop.map _ ≫ SSet.toTop.map _) x = x
    rw [← Functor.map_comp, CartesianMonoidalCategory.lift_fst, CategoryTheory.Functor.map_id]
    rfl
  · change (SSet.toTop.map _ ≫ SSet.toTop.map _) x = _
    rw [← Functor.map_comp, CartesianMonoidalCategory.lift_snd]
    change _ = endPt i
    rw [const_eq_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    unfold endPt
    congr 1
    exact Subsingleton.elim (h := (stdSimplexHomeo 0).symm.injective.subsingleton) _ _

/-- A continuous map out of `|X ⊗ Δ[1]|` restricting to `f` and `g` on the two ends is a
homotopy `f ≃ g`. -/
theorem homotopic_of_cyl {T : Type*} [TopologicalSpace T] {f g : C(|X|, T)}
    (K : C(|X ⊗ Δ[1]|, T)) (h₀ : ∀ x, K (SSet.toTop.map ι₀ x) = f x)
    (h₁ : ∀ x, K (SSet.toTop.map ι₁ x) = g x) : f.Homotopic g := by
  let γ : Path (endPt.{u} 0) (endPt 1) := (PathConnectedSpace.joined _ _).somePath
  refine ⟨{
    toFun := fun p => K ((productHomeoOfCompact X Δ[1]).symm (p.2, γ p.1))
    continuous_toFun := K.continuous.comp
      ((productHomeoOfCompact X Δ[1]).symm.continuous.comp
        (continuous_snd.prodMk (γ.continuous.comp continuous_fst)))
    map_zero_left := fun x => ?_
    map_one_left := fun x => ?_ }⟩
  · change K ((productHomeoOfCompact X Δ[1]).symm (x, γ 0)) = f x
    rw [γ.source, ← productHomeo_toTop_lift, Homeomorph.symm_apply_apply]
    exact h₀ x
  · change K ((productHomeoOfCompact X Δ[1]).symm (x, γ 1)) = g x
    rw [γ.target, ← productHomeo_toTop_lift, Homeomorph.symm_apply_apply]
    exact h₁ x

/-- **A simplicial homotopy realizes to a homotopy.** -/
theorem homotopic_of_homotopy {f g : X ⟶ Y} (H : X ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ H = f)
    (h₁ : ι₁ ≫ H = g) : ((SSet.toTop.map f).hom).Homotopic (SSet.toTop.map g).hom :=
  homotopic_of_cyl (SSet.toTop.map H).hom
    (fun x => by rw [← h₀, Functor.map_comp, ConcreteCategory.comp_apply])
    (fun x => by rw [← h₁, Functor.map_comp, ConcreteCategory.comp_apply])

end Homotopy

/-! ### The endpoint cylinder `X × ∂Δ[1]` -/

section Cylinder

variable {X Y : SSet.{u}}

/-- `X × ∂Δ[1]` as a subcomplex of `X × Δ[1]`. -/
abbrev cylBdry (X : SSet.{u}) : (X ⊗ Δ[1]).Subcomplex := (⊤ : X.Subcomplex).prod ∂Δ[1]

lemma boundary_one_const {d : ℕ} (s : (Δ[1] : SSet.{u}) _⦋d⦌) (hs : s ∈ (∂Δ[1]).obj _)
    (a b : Fin (d + 1)) : s a = s b := by
  obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range s).1 hs
  have key : ∀ c, s c ≠ j := fun c hc => hj ⟨c, hc⟩
  have := key a
  have := key b
  omega

/-- The map `X × ∂Δ[1] → Y` which is `f` at `0` and `g` at `1`. -/
noncomputable def cylBdryDesc (f g : X ⟶ Y) : (cylBdry X : SSet.{u}) ⟶ Y where
  app n := TypeCat.ofHom fun z =>
    if (stdSimplex.objEquiv z.1.2).toOrderHom 0 = 0 then f.app n z.1.1 else g.app n z.1.1
  naturality n m θ := by
    ext z
    induction n using Opposite.rec with | op n => ?_
    induction m using Opposite.rec with | op m => ?_
    have hconst := boundary_one_const (d := n.len) z.1.2 z.2.2
    have e : (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map θ z.1.2)).toOrderHom 0 =
        (stdSimplex.objEquiv z.1.2).toOrderHom 0 :=
      hconst _ _
    change (if (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map θ z.1.2)).toOrderHom 0 = 0 then
        f.app _ (X.map θ z.1.1) else g.app _ (X.map θ z.1.1)) =
      Y.map θ (if (stdSimplex.objEquiv z.1.2).toOrderHom 0 = 0 then f.app _ z.1.1
        else g.app _ z.1.1)
    rw [e]
    split_ifs
    · exact (ConcreteCategory.congr_hom (f.naturality θ) z.1.1)
    · exact (ConcreteCategory.congr_hom (g.naturality θ) z.1.1)

lemma cylBdryDesc_app (f g : X ⟶ Y) (n : SimplexCategoryᵒᵖ) (z : (cylBdry X : SSet.{u}).obj n) :
    (cylBdryDesc f g).app n z =
      if (stdSimplex.objEquiv z.1.2).toOrderHom 0 = 0 then f.app n z.1.1 else g.app n z.1.1 :=
  rfl

lemma mem_cylBdry_ι (i : Fin 2) {n : SimplexCategoryᵒᵖ} (x : X.obj n) :
    (CartesianMonoidalCategory.lift (𝟙 X)
      (SSet.const (stdSimplex.obj₀Equiv.{u}.symm i))).app n x ∈ (cylBdry X).obj n := by
  induction n using Opposite.rec with | op n => ?_
  refine ⟨trivial, (mem_boundary_iff_notMem_range (d := n.len) _).2 ⟨1 - i, ?_⟩⟩
  rintro ⟨c, hc⟩
  have : (1 - i) = i := hc.symm.trans rfl
  omega

lemma cylBdryDesc_ι (f g : X ⟶ Y) (H : X ⊗ Δ[1] ⟶ Y) (hH : (cylBdry X).ι ≫ H = cylBdryDesc f g) :
    ι₀ ≫ H = f ∧ ι₁ ≫ H = g := by
  refine ⟨?_, ?_⟩
  · ext n x
    have := ConcreteCategory.congr_hom (NatTrans.congr_app hH n) ⟨_, mem_cylBdry_ι 0 x⟩
    exact this.trans ((cylBdryDesc_app f g n ⟨_, mem_cylBdry_ι 0 x⟩).trans (ite_eq_left rfl))
  · ext n x
    have := ConcreteCategory.congr_hom (NatTrans.congr_app hH n) ⟨_, mem_cylBdry_ι 1 x⟩
    exact this.trans ((cylBdryDesc_app f g n ⟨_, mem_cylBdry_ι 1 x⟩).trans
      (ite_eq_right (fun h => (by decide : ¬ ((1 : Fin 2) = 0)) h)))

end Cylinder

/-! ### Trivial fibrations -/

/-- **Trivial fibrations are weak equivalences.** -/
theorem isWeakEquivalence_of_rlp_I {X Y : SSet.{u}} (p : X ⟶ Y) (hp : I.rlp p) :
    SSetW.IsWeakEquivalence p := by
  have hp' : (monomorphisms SSet.{u}).rlp p := by rw [rlp_monomorphisms]; exact hp
  have sq₁ : CommSq ((Subcomplex.isInitialBot (X := Y)).to X) (⊥ : Y.Subcomplex).ι p (𝟙 Y) :=
    ⟨(Subcomplex.isInitialBot (X := Y)).hom_ext _ _⟩
  have := hp' _ (monomorphisms.infer_property (⊥ : Y.Subcomplex).ι)
  let s := sq₁.lift
  have hs : s ≫ p = 𝟙 Y := sq₁.fac_right
  have sq₂ : CommSq (cylBdryDesc (p ≫ s) (𝟙 X)) (cylBdry X).ι p
      (CartesianMonoidalCategory.fst X Δ[1] ≫ p) := ⟨by
    ext n ⟨⟨x, a⟩, ha⟩
    change p.app n (if _ then (p ≫ s).app n x else x) = p.app n x
    split_ifs
    · change (s ≫ p).app n (p.app n x) = p.app n x
      rw [hs]
      rfl
    · rfl⟩
  have := hp' _ (monomorphisms.infer_property (cylBdry X).ι)
  obtain ⟨h₀, h₁⟩ := cylBdryDesc_ι (p ≫ s) (𝟙 X) sq₂.lift sq₂.fac_left
  have hom := homotopic_of_homotopy sq₂.lift h₀ h₁
  unfold SSetW.IsWeakEquivalence
  refine IsWeakHomotopyEquivalence.of_comp_of_comp (g := (SSet.toTop.map s).hom) ?_ ?_
  · rw [← TopCat.hom_comp, ← Functor.map_comp]
    rw [CategoryTheory.Functor.map_id, TopCat.hom_id] at hom
    exact IsWeakHomotopyEquivalence.of_homotopic hom.symm IsWeakHomotopyEquivalence.id
  · rw [← TopCat.hom_comp, ← Functor.map_comp, hs, CategoryTheory.Functor.map_id, TopCat.hom_id]
    exact IsWeakHomotopyEquivalence.id

/-- `I.rlp ≤ W`. -/
theorem rlp_I_le_weakEquivalences : I.{u}.rlp ≤ SSetW.weakEquivalences :=
  fun _ _ p hp => isWeakEquivalence_of_rlp_I p hp

end KanQuillen

end StableAdams.GammaSpaceHomotopyTheory
