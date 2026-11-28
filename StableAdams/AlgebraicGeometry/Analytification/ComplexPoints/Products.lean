module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.TensorProduct
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.AffineScheme
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Points of fiber products over `ℂ`
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TensorProduct

namespace StableAdams.AlgebraicPermutativeCategories

variable {X Y : Scheme.{0}} (s : X ⟶ SpecC) (t : Y ⟶ SpecC)

/-- The structure map of `X ×_ℂ Y`. -/
noncomputable abbrev prodStr : pullback s t ⟶ SpecC := pullback.fst s t ≫ s

/-- The point map `P(X ×_ℂ Y) ⟶ P(X) × P(Y)`. -/
noncomputable def prodPt (x : Pt (prodStr s t)) : Pt s × Pt t :=
  (Pt.map _ (pullback.fst s t) rfl x, Pt.map _ (pullback.snd s t) pullback.condition.symm x)

/-- Its inverse, by the pullback universal property. -/
noncomputable def prodPtInv (p : Pt s × Pt t) : Pt (prodStr s t) :=
  ⟨pullback.lift p.1.1 p.2.1 (p.1.2.trans p.2.2.symm), by
    rw [prodStr, pullback.lift_fst_assoc, p.1.2]⟩

lemma prodPt_prodPtInv (p : Pt s × Pt t) : prodPt s t (prodPtInv s t p) = p := by
  ext
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _

lemma prodPtInv_prodPt (x : Pt (prodStr s t)) : prodPtInv s t (prodPt s t x) = x := by
  apply Subtype.ext
  apply pullback.hom_ext
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _

lemma continuous_prodPt : Continuous (prodPt s t) :=
  (continuous_Pt_map _ s _ rfl).prodMk (continuous_Pt_map _ t _ _)

section affine

variable {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)

/-- The comparison `Spec(Γ(U) ⊗ Γ(V)) ⟶ X ×_ℂ Y`. -/
noncomputable def tensorChartMap :
    letI := secAlg s U; letI := secAlg t V
    Spec (.of (Γ(X, U) ⊗[ℂ] Γ(Y, V))) ⟶ pullback s t :=
  letI := secAlg s U; letI := secAlg t V
  (pullbackSpecIso ℂ Γ(X, U) Γ(Y, V)).inv ≫
    pullback.map _ _ s t hU.fromSpec hV.fromSpec (𝟙 _)
      (by rw [Category.comp_id, ← SpecMap_coef s hU]; rfl)
      (by rw [Category.comp_id, ← SpecMap_coef t hV]; rfl)

lemma tensorChartMap_fst :
    letI := secAlg s U; letI := secAlg t V
    tensorChartMap s t hU hV ≫ pullback.fst s t =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ hU.fromSpec := by
  letI := secAlg s U; letI := secAlg t V
  rw [tensorChartMap, Category.assoc, pullback.lift_fst, ← Category.assoc,
    pullbackSpecIso_inv_fst]

lemma tensorChartMap_snd :
    letI := secAlg s U; letI := secAlg t V
    tensorChartMap s t hU hV ≫ pullback.snd s t =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom)) ≫ hV.fromSpec := by
  letI := secAlg s U; letI := secAlg t V
  rw [tensorChartMap, Category.assoc, pullback.lift_snd, ← Category.assoc,
    pullbackSpecIso_inv_snd]
  rfl

lemma tensorChartMap_over :
    letI := secAlg s U; letI := secAlg t V
    tensorChartMap s t hU hV ≫ prodStr s t = specStr (Γ(X, U) ⊗[ℂ] Γ(Y, V)) := by
  letI := secAlg s U; letI := secAlg t V
  rw [prodStr, ← Category.assoc, tensorChartMap_fst, Category.assoc, ← SpecMap_coef s hU,
    ← Spec.map_comp]
  congr 1

lemma prodPtInv_chart (φ : ChartPt s U) (φ' : ChartPt t V) :
    letI := secAlg s U; letI := secAlg t V
    prodPtInv s t (chart s hU φ, chart t hV φ') =
      Pt.map _ (tensorChartMap s t hU hV) (tensorChartMap_over s t hU hV)
        (affPtEquiv _ ((AffPt.tensorHomeomorph Γ(X, U) Γ(Y, V)).symm (φ, φ'))) := by
  letI := secAlg s U; letI := secAlg t V
  apply Subtype.ext
  apply pullback.hom_ext
  · rw [show (prodPtInv s t (chart s hU φ, chart t hV φ')).1 ≫ pullback.fst s t =
        (chart s hU φ).1 from pullback.lift_fst _ _ _]
    change _ = (Spec.map (CommRingCat.ofHom _) ≫ tensorChartMap s t hU hV) ≫ pullback.fst s t
    rw [Category.assoc, tensorChartMap_fst, ← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (ChartPt.toRingHom s φ)) ≫ hU.fromSpec = _
    congr 2
    ext a
    show φ a = Algebra.TensorProduct.lift φ φ' (fun _ _ => Commute.all _ _) (a ⊗ₜ 1)
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  · rw [show (prodPtInv s t (chart s hU φ, chart t hV φ')).1 ≫ pullback.snd s t =
        (chart t hV φ').1 from pullback.lift_snd _ _ _]
    change _ = (Spec.map (CommRingCat.ofHom _) ≫ tensorChartMap s t hU hV) ≫ pullback.snd s t
    rw [Category.assoc, tensorChartMap_snd, ← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (ChartPt.toRingHom t φ')) ≫ hV.fromSpec = _
    congr 2
    ext a
    show φ' a = Algebra.TensorProduct.lift φ φ' (fun _ _ => Commute.all _ _) (1 ⊗ₜ a)
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

end affine

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {X Y : Scheme.{0}} (s : X ⟶ SpecC) (t : Y ⟶ SpecC)

lemma continuous_prodPtInv : Continuous (prodPtInv s t) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, b⟩
  obtain ⟨U, hU, φ, rfl⟩ := exists_chart s a
  obtain ⟨V, hV, φ', rfl⟩ := exists_chart t b
  have hemb := (isOpenEmbedding_chart s hU).prodMap (isOpenEmbedding_chart t hV)
  change ContinuousAt (prodPtInv s t) (Prod.map (chart s hU) (chart t hV) (φ, φ'))
  rw [← hemb.continuousAt_iff]
  letI := secAlg s U; letI := secAlg t V
  have : prodPtInv s t ∘ Prod.map (chart s hU) (chart t hV) =
      Pt.map _ (tensorChartMap s t hU hV) (tensorChartMap_over s t hU hV) ∘
        (affPtHomeomorph (Γ(X, U) ⊗[ℂ] Γ(Y, V))) ∘ (AffPt.tensorHomeomorph Γ(X, U) Γ(Y, V)).symm := by
    funext p
    simp only [Function.comp, Prod.map, affPtHomeomorph_apply]
    exact prodPtInv_chart s t hU hV p.1 p.2
  rw [this]
  exact ((continuous_Pt_map _ _ _ _).comp ((affPtHomeomorph _).continuous.comp
    (AffPt.tensorHomeomorph _ _).symm.continuous)).continuousAt

/-- The canonical point
bijection `P(X ×_ℂ Y) ≃ₜ P(X) × P(Y)`, given by the two projections. -/
noncomputable def prodPtHomeomorph : Pt (prodStr s t) ≃ₜ Pt s × Pt t where
  toFun := prodPt s t
  invFun := prodPtInv s t
  left_inv := prodPtInv_prodPt s t
  right_inv := prodPt_prodPtInv s t
  continuous_toFun := continuous_prodPt s t
  continuous_invFun := continuous_prodPtInv s t

end StableAdams.AlgebraicPermutativeCategories
