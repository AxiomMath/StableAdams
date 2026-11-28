module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.FiberProjection.CompactlyGenerated
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.FiberCriterion
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.SingularNerve
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The strict vertex fibres of the singular projection off a fibre factor

For the `KBar` projection `B(F × X₀, G, Y) → B(X₀, G, Y)` and an object `o = (x₀, y₀)` of the base:

* `ofLevel₂_constString`, `kfibIncl_val`: constant strings have trivial labels, and the actual fibre insertion over the
  constant string is `v ↦` the constant string at `((v, x₀), y₀)`;
* `vfibIn o`: the simplicial map `Sing(k F) → diag Sing B(F × X₀, G, Y)`, `σ ↦ (t ↦ const string at ((σ t, x₀), y₀))`;
  `vfibIn_proj`: it lies over the vertex `o` (`singBase o`);
* **`vfibLift o`**, **`isIso_vfibLift`**: `Sing(k F)` is isomorphic to the strict fibre over the vertex `o` of the
  singular nerve map of the projection, in every degree.
-/

open CategoryTheory Limits Simplicial StableAdams.SectionedFibrationClassification.KBar StableAdams.GammaSpaceHomotopyTheory.KanQuillen

universe u

noncomputable section

namespace StableAdams.SectionedFibrationClassification.CBar.KB

variable {F X₀ G Y : Type u} [TopologicalSpace F] [TopologicalSpace X₀] [TopologicalSpace G] [Monoid G]
  [TopologicalSpace Y] {αF : KRightAction F G} {α₀ : KRightAction X₀ G} {α : KRightAction (F × X₀) G}
  {β : KLeftAction G Y} (hα : ∀ p g, α.act p g = (αF.act p.1 g, α₀.act p.2 g)) (o : X₀ × Y)

theorem ofLevel₂_constString {T : Type u} [TopologicalSpace T] (γ : KRightAction T G) (n : ℕ) (c : T × Y) :
    γ.ofLevel₂ β ((γ.twoSidedCat β).constString (show KSpace (T × Y) from c) n) = (c.1, fun _ => 1, c.2) := rfl

/-- The base constant string at `o`. -/
abbrev baseStr (n : ℕ) : (α₀.twoSidedCat β).Level n :=
  (α₀.twoSidedCat β).constString (show KSpace (X₀ × Y) from o) n

theorem kfibIncl_val (n : ℕ) (v : KSpace F) :
    (kfibIncl hα n (baseStr (α₀ := α₀) (β := β) o n) v).1 =
      (α.twoSidedCat β).constString (show KSpace ((F × X₀) × Y) from (((show F from v), o.1), o.2)) n := by
  change α.toLevel₂ β (((show F from v), o.1), fun _ => 1, o.2) = _
  exact α.toLevel₂_ofLevel₂ β
    ((α.twoSidedCat β).constString (show KSpace ((F × X₀) × Y) from (((show F from v), o.1), o.2)) n)

/-- The constant strings at `((v, x₀), y₀)`, continuously in `v`. -/
def fibInFun (n : ℕ) : C(KSpace F, (α.twoSidedCat β).Level n) where
  toFun v := (α.twoSidedCat β).constString (show KSpace ((F × X₀) × Y) from (((show F from v), o.1), o.2)) n
  continuous_toFun := (continuous_subtype_val.comp (kfibIncl hα n (baseStr (α₀ := α₀) (β := β) o n)).continuous).congr
    (fun v => kfibIncl_val hα o n v)

include hα o in
/-- **The vertex-fibre insertion** `Sing(k F) → diag Sing B(F × X₀, G, Y)`. -/
def vfibIn : TopCat.toSSet.obj (TopCat.of (KSpace F)) ⟶ (α.twoSidedCat β).singNerve where
  app Δ := ↾fun σ => (TopCat.toSSetObjEquiv ((α.twoSidedCat β).internalNerve.obj Δ) Δ).symm
    ((fibInFun hα o Δ.unop.len).comp (TopCat.toSSetObjEquiv (TopCat.of (KSpace F)) Δ σ))
  naturality Δ Δ' θ := by
    ext σ
    apply (TopCat.toSSetObjEquiv ((α.twoSidedCat β).internalNerve.obj Δ') Δ').injective
    ext t
    rfl

/-- The base vertex at `o`. -/
abbrev vtx : (α₀.twoSidedCat β).singNerve _⦋0⦌ := (α₀.twoSidedCat β).singBase (show KSpace (X₀ × Y) from o) _

include hα in
theorem vfibIn_proj : vfibIn (β := β) hα o ≫ (kExtraProj (β := β) hα).functor.singNerveMap = SSet.const (vtx (α₀ := α₀) (β := β) o) := by
  ext Δ σ
  apply (TopCat.toSSetObjEquiv ((α₀.twoSidedCat β).internalNerve.obj Δ) Δ).injective
  ext t
  exact KArrowFunctor.levelMap_constString _ _ _

include hα in
/-- **The vertex-fibre insertion into the strict fibre.** -/
def vfibLift : TopCat.toSSet.obj (TopCat.of (KSpace F)) ⟶
    (fibre (kExtraProj (β := β) hα).functor.singNerveMap (vtx (α₀ := α₀) (β := β) o) : SSet.{u}) :=
  liftFibre _ (vfibIn (β := β) hα o) (vfibIn_proj (β := β) hα o)

include hα in
theorem vfibLift_bijective (Δ : SimplexCategoryᵒᵖ) : Function.Bijective ((vfibLift (β := β) hα o).app Δ) := by
  constructor
  · intro σ σ' h
    have h1 : (vfibIn (β := β) hα o).app Δ σ = (vfibIn (β := β) hα o).app Δ σ' := congrArg Subtype.val h
    apply (TopCat.toSSetObjEquiv (TopCat.of (KSpace F)) Δ).injective
    ext t
    have h2 := congrArg (fun s => (TopCat.toSSetObjEquiv ((α.twoSidedCat β).internalNerve.obj Δ) Δ s) t) h1
    have h3 := congrArg (fun E => (α.ofLevel₂ β E).1.1) h2
    exact h3
  · rintro ⟨τ, hτ⟩
    rw [mem_fibre_iff] at hτ
    let c := TopCat.toSSetObjEquiv ((α.twoSidedCat β).internalNerve.obj Δ) Δ τ
    have hc : ∀ t, kprojLevel (β := β) hα Δ.unop.len (c t) = baseStr (α₀ := α₀) (β := β) o Δ.unop.len := by
      intro t
      have := congrArg (fun s => (TopCat.toSSetObjEquiv ((α₀.twoSidedCat β).internalNerve.obj Δ) Δ s) t) hτ
      exact this
    let e : C(Convexity.StdSimplex ℝ (Fin (Δ.unop.len + 1)), KSpace F) :=
      (kfibProj hα Δ.unop.len (baseStr (α₀ := α₀) (β := β) o Δ.unop.len)).comp
        ⟨fun t => ⟨c t, hc t⟩, (c.continuous.subtype_mk _)⟩
    refine ⟨(TopCat.toSSetObjEquiv (TopCat.of (KSpace F)) Δ).symm e, Subtype.ext ?_⟩
    change (vfibIn (β := β) hα o).app Δ ((TopCat.toSSetObjEquiv (TopCat.of (KSpace F)) Δ).symm e) = τ
    apply (TopCat.toSSetObjEquiv ((α.twoSidedCat β).internalNerve.obj Δ) Δ).injective
    ext t
    change fibInFun hα o Δ.unop.len (TopCat.toSSetObjEquiv (TopCat.of (KSpace F)) Δ
      ((TopCat.toSSetObjEquiv (TopCat.of (KSpace F)) Δ).symm e) t) = c t
    rw [Equiv.apply_symm_apply]
    change fibInFun hα o Δ.unop.len (kfibProj hα Δ.unop.len _ ⟨c t, hc t⟩) = c t
    exact (kfibIncl_val hα o Δ.unop.len _).symm.trans
      (congrArg Subtype.val (kfibIncl_kfibProj hα Δ.unop.len _ ⟨c t, hc t⟩))

include hα in
/-- **The strict vertex fibre of the singular projection is `Sing(k F)`.** -/
theorem isIso_vfibLift : IsIso (vfibLift (β := β) hα o) := by
  have : ∀ Δ, IsIso ((vfibLift (β := β) hα o).app Δ) := fun Δ => (isIso_iff_bijective _).2 (vfibLift_bijective (β := β) hα o Δ)
  exact NatIso.isIso_of_isIso_app _

end StableAdams.SectionedFibrationClassification.CBar.KB
