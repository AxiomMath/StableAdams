module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CoefficientBundle
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `B(E, H, X) ≅ B(E ×ₖ X, H, *)` and the coefficient augmentation

For the diagonal action `(e, x) · h = (e h, h⁻¹ x)` the two-sided bar `B(E, H, X)` is isomorphic,
as a simplicial CGWH space, to the one-sided bar `B(E ×ₖ X, H, *)`: the internal functor
`barFwd` sends the object `(e, x)` to `((e, x), *)` and the arrow `(e, h, x) : (e, h x) → (e h, x)`
to `((e, h x), h, *)`; `barBwd` sends `((e, y), h, *)` to `(e, h, h⁻¹ y)`. Both preserve the vertex
strings, so the simplex `(e, h₁, …, hₙ, x)` goes to the string with vertices
`(e h₁ ⋯ hᵢ, h_{i+1} ⋯ hₙ x)`.

`barHomeo` is the resulting homeomorphism of ordinary coends `|B(E, H, X)| ≃ₜ |B(E ×ₖ X, H, *)|`.
-/

open CategoryTheory Opposite Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest
open scoped Simplicial

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.DerivedBar

open StableAdams.ArithmeticFractureSquare.Bar

/-! ### Mutually inverse internal functors give inverse realizations -/

section General

variable {A B : ContArrowCat.{u}}

theorem levelMap_levelMap_eq (Φ : ContArrowFunctor A B) (Ψ : ContArrowFunctor B A)
    (hob : ∀ o, Ψ.obMap (Φ.obMap o) = o) (hmor : ∀ m, Ψ.morMap (Φ.morMap m) = m) (n : ℕ)
    (F : A.Level n) : Ψ.levelMap n (Φ.levelMap n F) = F :=
  A.coords_injective n (Prod.ext (funext fun _ => hob _) (funext fun _ => hmor _))

/-- Mutually inverse internal functors give a homeomorphism of ordinary realizations. -/
def realHomeoOfInverse (Φ : ContArrowFunctor A B) (Ψ : ContArrowFunctor B A)
    (hob : ∀ o, Ψ.obMap (Φ.obMap o) = o) (hmor : ∀ m, Ψ.morMap (Φ.morMap m) = m)
    (hob' : ∀ o, Φ.obMap (Ψ.obMap o) = o) (hmor' : ∀ m, Φ.morMap (Ψ.morMap m) = m) :
    StableAdams.SimplicialSpaceRealization.Q A.internalNerve ≃ₜ StableAdams.SimplicialSpaceRealization.Q B.internalNerve where
  toFun := StableAdams.SimplicialSpaceRealization.map Φ.nerveMap
  invFun := StableAdams.SimplicialSpaceRealization.map Ψ.nerveMap
  left_inv x := by
    obtain ⟨n, z, t, rfl⟩ := StableAdams.SimplicialSpaceRealization.mk_surjective x
    exact congrArg (fun w : A.Level n.len => StableAdams.SimplicialSpaceRealization.mk (Z := A.internalNerve) n w t)
      (levelMap_levelMap_eq Φ Ψ hob hmor n.len z)
  right_inv x := by
    obtain ⟨n, z, t, rfl⟩ := StableAdams.SimplicialSpaceRealization.mk_surjective x
    exact congrArg (fun w : B.Level n.len => StableAdams.SimplicialSpaceRealization.mk (Z := B.internalNerve) n w t)
      (levelMap_levelMap_eq Ψ Φ hob' hmor' n.len z)
  continuous_toFun := (StableAdams.SimplicialSpaceRealization.map _).continuous
  continuous_invFun := (StableAdams.SimplicialSpaceRealization.map _).continuous

end General

variable {E B H X : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace H] [Group H]
  [TopologicalSpace X] [ContinuousInv H] (P : PrincipalBundle E B H) (β : ContLeftAction H X)

/-- The one-sided bar `B(E ×ₖ X, H, *)` of the diagonal action. -/
abbrev diagBarCat : ContArrowCat.{u} := (diagAct P β).twoSidedCat (trivLeft H)

/-- `B(E, H, X)` as a category. -/
abbrev coefBarCat : ContArrowCat.{u} := P.α.twoSidedCat β

/-- **`B(E, H, X)`**, the two-sided bar as a simplicial CGWH space. -/
abbrev coefBar : SimplexCategoryᵒᵖ ⥤ TopCat.{u} := (coefBarCat P β).internalNerve

/-! ### Coordinates on `k`-spaces -/

/-- The identity `KSpace Y → Y`. -/
def kv {Y : Type u} (y : KSpace Y) : Y := y

/-- The identity `Y → KSpace Y`. -/
def kk {Y : Type u} (y : Y) : KSpace Y := y

theorem continuous_kv {Y : Type u} [TopologicalSpace Y] : Continuous (kv : KSpace Y → Y) :=
  continuous_kspace_val

theorem continuous_kk {T Y : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    [TopologicalSpace Y] {f : T → Y} (hf : Continuous f) : Continuous fun t => kk (f t) :=
  (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T Y _).1 hf

/-! ### The forward functor -/

/-- `(e, x) ↦ ((e, x), *)`. -/
def fwdOb (o : KSpace (E × X)) : KSpace (KSpace (E × X) × PUnit.{u + 1}) := kk (o, PUnit.unit)

/-- `(e, h, x) ↦ ((e, h x), h, *)`. -/
def fwdMor (m : KSpace (E × (H × X))) : KSpace (KSpace (E × X) × (H × PUnit.{u + 1})) :=
  kk (kk ((kv m).1, β.act (kv m).2.1 (kv m).2.2), (kv m).2.1, PUnit.unit)

theorem continuous_fwdOb : Continuous (fwdOb (E := E) (X := X)) :=
  continuous_kk (continuous_id.prodMk continuous_const)

theorem continuous_mor_act :
    Continuous fun m : KSpace (E × (H × X)) => β.act (kv m).2.1 (kv m).2.2 :=
  β.continuous_act.comp (continuous_kk ((continuous_fst.comp (continuous_snd.comp continuous_kv)).prodMk
    (continuous_snd.comp (continuous_snd.comp continuous_kv))))

theorem continuous_fwdMor : Continuous (fwdMor (E := E) β) :=
  continuous_kk ((continuous_kk ((continuous_fst.comp continuous_kv).prodMk (continuous_mor_act β))).prodMk
    ((continuous_fst.comp (continuous_snd.comp continuous_kv)).prodMk continuous_const))

/-- `B(E, H, X) → B(E ×ₖ X, H, *)`: `(e, x) ↦ ((e, x), *)`, `(e, h, x) ↦ ((e, h x), h, *)`. -/
def barFwd : ContArrowFunctor (coefBarCat P β) (diagBarCat P β) where
  obMap := fwdOb
  morMap := fwdMor β
  continuous_obMap := continuous_fwdOb
  continuous_morMap := continuous_fwdMor β
  src_morMap m := rfl
  tgt_morMap m := by
    change kk (kk (P.α.act (kv m).1 (kv m).2.1,
      β.act (kv m).2.1⁻¹ (β.act (kv m).2.1 (kv m).2.2)), PUnit.unit) =
        kk (kk (P.α.act (kv m).1 (kv m).2.1, (kv m).2.2), PUnit.unit)
    rw [← β.mul_act, inv_mul_cancel, β.one_act]
  morMap_ident o := by
    change kk (kk ((kv o).1, β.act 1 (kv o).2), (1 : H), PUnit.unit) =
      kk (kk ((kv o).1, (kv o).2), (1 : H), PUnit.unit)
    rw [β.one_act]
  morMap_comp f g h := by
    have h2 : (kv f).2.2 = β.act (kv g).2.1 (kv g).2.2 := congrArg (fun o : E × X => o.2) h
    change kk (kk ((kv f).1, β.act ((kv f).2.1 * (kv g).2.1) (kv g).2.2),
        (kv f).2.1 * (kv g).2.1, PUnit.unit) =
      kk (kk ((kv f).1, β.act (kv f).2.1 (kv f).2.2), (kv f).2.1 * (kv g).2.1, PUnit.unit)
    rw [h2, β.mul_act]

/-! ### The backward functor -/

/-- `((e, y), *) ↦ (e, y)`. -/
def bwdOb (o : KSpace (KSpace (E × X) × PUnit.{u + 1})) : KSpace (E × X) := (kv o).1

/-- `((e, y), h, *) ↦ (e, h, h⁻¹ y)`. -/
def bwdMor (m : KSpace (KSpace (E × X) × (H × PUnit.{u + 1}))) : KSpace (E × (H × X)) :=
  kk ((kv (kv m).1).1, (kv m).2.1, β.act (kv m).2.1⁻¹ (kv (kv m).1).2)

theorem continuous_bwdMor : Continuous (bwdMor (E := E) β) := by
  have hp : Continuous fun m : KSpace (KSpace (E × X) × (H × PUnit.{u + 1})) => kv (kv m).1 :=
    continuous_kv.comp (continuous_fst.comp continuous_kv)
  have hh : Continuous fun m : KSpace (KSpace (E × X) × (H × PUnit.{u + 1})) => (kv m).2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_kv)
  exact continuous_kk ((continuous_fst.comp hp).prodMk (hh.prodMk
    (β.continuous_act.comp (continuous_kk (hh.inv.prodMk (continuous_snd.comp hp))))))

/-- `B(E ×ₖ X, H, *) → B(E, H, X)`: `((e, y), *) ↦ (e, y)`, `((e, y), h, *) ↦ (e, h, h⁻¹ y)`. -/
def barBwd : ContArrowFunctor (diagBarCat P β) (coefBarCat P β) where
  obMap := bwdOb
  morMap := bwdMor β
  continuous_obMap := continuous_fst.comp continuous_kv
  continuous_morMap := continuous_bwdMor β
  src_morMap m := by
    change kk ((kv (kv m).1).1, β.act (kv m).2.1 (β.act (kv m).2.1⁻¹ (kv (kv m).1).2)) =
      kk ((kv (kv m).1).1, (kv (kv m).1).2)
    rw [← β.mul_act, mul_inv_cancel, β.one_act]
  tgt_morMap m := rfl
  morMap_ident o := by
    change kk ((kv (kv o).1).1, (1 : H), β.act (1 : H)⁻¹ (kv (kv o).1).2) =
      kk ((kv (kv o).1).1, (1 : H), (kv (kv o).1).2)
    rw [inv_one, β.one_act]
  morMap_comp f g h := by
    have h1 : β.act (kv f).2.1⁻¹ (kv (kv f).1).2 = (kv (kv g).1).2 :=
      congrArg (fun o : KSpace (KSpace (E × X) × PUnit.{u + 1}) => (kv (kv o).1).2) h
    change kk ((kv (kv f).1).1, (kv f).2.1 * (kv g).2.1,
        β.act ((kv f).2.1 * (kv g).2.1)⁻¹ (kv (kv f).1).2) =
      kk ((kv (kv f).1).1, (kv f).2.1 * (kv g).2.1, β.act (kv g).2.1⁻¹ (kv (kv g).1).2)
    rw [← h1, ← β.mul_act, mul_inv_rev]

theorem barBwd_barFwd_ob (o : (coefBarCat P β).Ob) : (barBwd P β).obMap ((barFwd P β).obMap o) = o :=
  rfl

theorem barBwd_barFwd_mor (m : (coefBarCat P β).Mor) :
    (barBwd P β).morMap ((barFwd P β).morMap m) = m := by
  change kk ((kv m).1, (kv m).2.1, β.act (kv m).2.1⁻¹ (β.act (kv m).2.1 (kv m).2.2)) = m
  rw [← β.mul_act, inv_mul_cancel, β.one_act]
  rfl

theorem barFwd_barBwd_ob (o : (diagBarCat P β).Ob) : (barFwd P β).obMap ((barBwd P β).obMap o) = o :=
  rfl

theorem barFwd_barBwd_mor (m : (diagBarCat P β).Mor) :
    (barFwd P β).morMap ((barBwd P β).morMap m) = m := by
  change kk (kk ((kv (kv m).1).1, β.act (kv m).2.1 (β.act (kv m).2.1⁻¹ (kv (kv m).1).2)),
    (kv m).2.1, PUnit.unit) = m
  rw [← β.mul_act, mul_inv_cancel, β.one_act]
  rfl

/-- **`|B(E, H, X)| ≃ₜ |B(E ×ₖ X, H, *)|`** (ordinary coends). -/
def barHomeo : StableAdams.SimplicialSpaceRealization.Q (coefBar P β) ≃ₜ StableAdams.SimplicialSpaceRealization.Q (bar (diagAct P β)) :=
  realHomeoOfInverse (barFwd P β) (barBwd P β) (barBwd_barFwd_ob P β) (barBwd_barFwd_mor P β)
    (barFwd_barBwd_ob P β) (barFwd_barBwd_mor P β)

end StableAdams.ArithmeticFractureSquare.DerivedBar
