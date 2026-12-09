module

public import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.FiberCriterion
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Surjections of simplicial modules are Kan fibrations (Moore)

* `kerS f`: the kernel simplicial module of `f : A ⟶ B`, with `kerι f : kerS f ⟶ A`;
* `horn_isCompatible_of_mono`: compatibility of a horn family is reflected along a monomorphism;
* **`fibration_of_surjective`**: if every `f_n : A_n → B_n` is surjective, the underlying map of
  simplicial sets is a Kan fibration. (Fill the horn in `A`; correct the error on the missing face
  by lifting it to `A` and subtracting a filler, taken in the Kan complex `ker f`, of its horn
  faces.)
* `holim_isWeak_iff_fibre_of_surjective`: the fibre criterion `holim_isWeak_iff_fibre` for
  objectwise surjective maps of diagrams.
-/

noncomputable section

universe u w v₁ u₁

open CategoryTheory Opposite Simplicial AlgebraicTopology HomotopicalAlgebra SSet
  SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.SimplicialModel HoLim

section kernel

variable {R : Type u} [Ring R] {A B : SimplicialObject (ModuleCat.{w} R)} (f : A ⟶ B)

lemma app_map_apply {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (a : A.obj m) :
    (f.app m').hom ((A.map θ).hom a) = (B.map θ).hom ((f.app m).hom a) := by
  change (A.map θ ≫ f.app m').hom a = (f.app m ≫ B.map θ).hom a
  rw [f.naturality]

/-- **The kernel simplicial module.** -/
def kerS : SimplicialObject (ModuleCat.{w} R) where
  obj m := ModuleCat.of R (LinearMap.ker (f.app m).hom)
  map θ := ModuleCat.ofHom ((A.map θ).hom.restrict fun a ha => by
    rw [LinearMap.mem_ker] at ha ⊢
    rw [app_map_apply, ha, map_zero])
  map_id m := by
    ext x : 2
    apply Subtype.ext
    change (A.map (𝟙 m)).hom x.1 = x.1
    rw [A.map_id]; rfl
  map_comp θ θ' := by
    ext x : 2
    apply Subtype.ext
    change (A.map (θ ≫ θ')).hom x.1 = (A.map θ').hom ((A.map θ).hom x.1)
    rw [A.map_comp]; rfl

/-- The inclusion of the kernel. -/
def kerι : kerS f ⟶ A where
  app m := ModuleCat.ofHom (LinearMap.ker (f.app m).hom).subtype

lemma kerι_apply {m : SimplexCategoryᵒᵖ} (x : (kerS f).obj m) :
    ((kerι f).app m).hom x = x.1 := rfl

instance mono_umap_kerι : Mono (Umap (kerι f)) := by
  have : ∀ m, Mono ((Umap (kerι f)).app m) := fun m =>
    (mono_iff_injective _).2 Subtype.val_injective
  exact NatTrans.mono_of_mono_app _

end kernel

/-- Compatibility of a horn family is reflected along a monomorphism. -/
lemma horn_isCompatible_of_mono {X Y : SSet.{w}} {n : ℕ} {i : Fin (n + 2)}
    {g : ∀ (j : Fin (n + 2)) (_ : j ≠ i), Δ[n] ⟶ X} {f : ∀ (j : Fin (n + 2)) (_ : j ≠ i), Δ[n] ⟶ Y}
    (m : X ⟶ Y) [Mono m] (hgf : ∀ j hj, g j hj ≫ m = f j hj) (hf : horn.IsCompatible f) :
    horn.IsCompatible g := by
  obtain _ | n := n
  · trivial
  · intro j k hj hk hjk
    apply (cancel_mono m).1
    rw [Category.assoc, Category.assoc, hgf, hgf]
    exact hf j k hj hk hjk

variable {R : Type u} [Ring R]

/-- **Moore: an objectwise surjective map of simplicial modules is a Kan fibration.** -/
theorem fibration_of_surjective {A B : SimplicialObject (ModuleCat.{w} R)} (f : A ⟶ B)
    (hf : ∀ m, Function.Surjective (f.app m).hom) : Fibration (Umap f) := by
  rw [fibration_iff]
  intro X Y ι hι
  simp only [J, MorphismProperty.iSup_iff] at hι
  obtain ⟨n, ⟨k⟩⟩ := hι
  refine ⟨fun {t b} sq => ?_⟩
  obtain ⟨φ, hφ⟩ := (horn.IsCompatible.of_hom t).exists_lift_of_kanComplex
  let y : A _⦋n + 1⦌ := yonedaEquiv φ
  let bb : B _⦋n + 1⦌ := yonedaEquiv b
  -- the faces of `y` are the horn data
  have h1 : ∀ j (hj : j ≠ k), (A.δ j).hom y = yonedaEquiv (horn.ι k j hj ≫ t) := fun j hj => by
    rw [← hφ j hj]
    exact (stdSimplex.yonedaEquiv_δ_comp φ j).symm
  have h2 : ∀ j (hj : j ≠ k),
      (f.app _).hom (yonedaEquiv (horn.ι k j hj ≫ t)) = (B.δ j).hom bb := fun j hj => by
    have := congrArg yonedaEquiv (horn.ι k j hj ≫= sq.w)
    rw [← Category.assoc, ← Category.assoc, horn.ι_ι, stdSimplex.yonedaEquiv_δ_comp,
      SSet.yonedaEquiv_comp] at this
    exact this
  -- lift the error
  obtain ⟨a, ha⟩ := hf _ (bb - (f.app _).hom y)
  have hak : ∀ j, j ≠ k → (f.app _).hom ((A.δ j).hom a) = 0 := fun j hj => by
    rw [← app_δ_apply, ha, map_sub, app_δ_apply, h1 j hj, h2 j hj, sub_self]
  -- fill the horn of faces of `a` inside the kernel
  let gK : ∀ (j : Fin (n + 2)) (_ : j ≠ k), Δ[n] ⟶ U (kerS f) := fun j hj =>
    yonedaEquiv.symm (⟨(A.δ j).hom a, hak j hj⟩ : LinearMap.ker (f.app _).hom)
  let aY : Δ[n + 1] ⟶ U A := yonedaEquiv.symm a
  have hgK : horn.IsCompatible gK := by
    refine horn_isCompatible_of_mono (Umap (kerι f)) (f := fun j _ => stdSimplex.δ j ≫ aY)
      (fun j hj => ?_) ?_
    · rw [stdSimplex.δ_comp_yonedaEquiv_symm]
      apply yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      simp only [gK]
      erw [Equiv.apply_symm_apply]
      rfl
    · have := horn.IsCompatible.of_hom (Λ[n + 1, k].ι ≫ aY)
      simpa only [horn.ι_ι_assoc] using this
  obtain ⟨ψ, hψ⟩ := hgK.exists_lift_of_kanComplex
  let y' : A _⦋n + 1⦌ := (yonedaEquiv ψ).1
  have hy'f : (f.app _).hom y' = 0 := (yonedaEquiv ψ).2
  have hy'δ : ∀ j (hj : j ≠ k), (A.δ j).hom y' = (A.δ j).hom a := fun j hj => by
    have := congrArg SSet.yonedaEquiv (hψ j hj)
    rw [stdSimplex.yonedaEquiv_δ_comp] at this
    simp only [gK] at this
    erw [Equiv.apply_symm_apply] at this
    exact congrArg Subtype.val this
  let z : A _⦋n + 1⦌ := y + a - y'
  refine ⟨⟨{ l := yonedaEquiv.symm z, fac_left := ?_, fac_right := ?_ }⟩⟩
  · refine horn.hom_ext' fun j hj => ?_
    rw [← Category.assoc, horn.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm]
    conv_rhs => rw [← yonedaEquiv.symm_apply_apply (horn.ι k j hj ≫ t)]
    congr 1
    change (A.δ j).hom z = _
    simp only [z, map_add, map_sub, hy'δ j hj, h1 j hj]
    abel
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change (f.app _).hom z = bb
    simp only [z, map_add, map_sub, ha, hy'f]
    abel

variable {J : Type u₁} [Category.{v₁} J] {F G : J ⥤ SimplicialObject (ModuleCat.{w} R)}

/-- **The fibre criterion for objectwise surjective maps of diagrams.** -/
theorem holim_isWeak_iff_fibre_of_surjective (α : F ⟶ G)
    (hα : ∀ j m, Function.Surjective ((α.app j).app m).hom) :
    SSetW.IsWeakEquivalence ((holim J).map (Functor.whiskerRight α
        ((Functor.whiskeringRight _ _ _).obj (forget (ModuleCat.{w} R))))) ↔
      FibreAcyclic ((holimM R J).map α) ∧ H0Surj ((holimM R J).map α) :=
  holim_isWeak_iff_fibre α fun j => fibration_of_surjective (α.app j) (hα j)

end HolimTot

end StableAdams.EtaleHomotopyType
