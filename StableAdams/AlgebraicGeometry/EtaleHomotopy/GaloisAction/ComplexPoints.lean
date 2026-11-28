module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.TautologicalMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.Galois.Basic
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Galois behaviour of the tautological map from complex points

Let `X = X_ℤ × Spec K` be a base change from `ℤ`, with structure map the second projection.
A field automorphism `ρ` acts on the `K`-points of `X` by `s ↦ Spec(ρ⁻¹) ≫ s ≫ (1 × Spec ρ)`
(the twist by `ρ⁻¹` on the coefficient side keeps it a section). On the discrete simplicial
scheme `X(K)_K` it acts by sending the summand of `s` to the summand of `ρ · s` through
`Spec ρ`. The tautological map `X(K)_K ⟶ X` intertwines the two actions with the action of
`ρ` on `X`:

`discAct ρ ≫ taut = taut ≫ galAct ρ`.

This is the scheme-level square behind the relation `ρ ∘ η = η ∘ ρ⁻¹` of the comparison from
complex points; the completed statement needs the Bousfield–Kan, homotopy-limit and
mapping-space interfaces.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

open StableAdams.AlgebraicPermutativeCategories

variable {K : Type u} [Field K] (XZ : SimplicialObject Scheme.{u})

/-- The structure map of the base change `X_ℤ × Spec K` to `Spec K`. -/
noncomputable def baseChangeStr :
    baseChange K XZ ⟶ (SimplicialObject.const Scheme.{u}).obj (Spec (.of K)) where
  app n := prod.snd
  naturality {n m} α := by
    change prod.map (XZ.map α) (𝟙 _) ≫ prod.snd = prod.snd ≫ 𝟙 _
    simp

lemma galSpec_inv_comp (ρ : Gal K) : galSpec ρ⁻¹ ≫ galSpec ρ = 𝟙 _ := by
  rw [← galSpec_mul, inv_mul_cancel, galSpec_one]

lemma galSpec_comp_inv (ρ : Gal K) : galSpec ρ ≫ galSpec ρ⁻¹ = 𝟙 _ := by
  rw [← galSpec_mul, mul_inv_cancel, galSpec_one]

lemma section_twist (ρ : Gal K) {Y : Scheme.{u}} (s : Spec (.of K) ⟶ Y ⨯ Spec (.of K))
    (hs : s ≫ prod.snd = 𝟙 _) :
    (galSpec ρ⁻¹ ≫ s ≫ prod.map (𝟙 Y) (galSpec ρ)) ≫ prod.snd = 𝟙 _ := by
  rw [Category.assoc, Category.assoc, prod.map_snd, ← Category.assoc s, hs, Category.id_comp,
    galSpec_inv_comp]

/-- The action of a field automorphism on a `K`-point of the base change. -/
noncomputable def pointAct (ρ : Gal K) {n : SimplexCategoryᵒᵖ}
    (s : (complexPoints K (baseChange K XZ) (baseChangeStr XZ)).obj n) :
    (complexPoints K (baseChange K XZ) (baseChangeStr XZ)).obj n :=
  ⟨galSpec ρ⁻¹ ≫ s.1 ≫ (galAct XZ ρ).app n, by
    obtain ⟨s, hs⟩ := s
    exact section_twist ρ s hs⟩

lemma pointAct_val (ρ : Gal K) {n : SimplexCategoryᵒᵖ}
    (s : (complexPoints K (baseChange K XZ) (baseChangeStr XZ)).obj n) :
    (pointAct XZ ρ s).1 = galSpec ρ⁻¹ ≫ s.1 ≫ (galAct XZ ρ).app n :=
  rfl

lemma pointAct_map (ρ : Gal K) {n m : SimplexCategoryᵒᵖ} (α : n ⟶ m)
    (s : (complexPoints K (baseChange K XZ) (baseChangeStr XZ)).obj n) :
    pointAct XZ ρ ((complexPoints K (baseChange K XZ) (baseChangeStr XZ)).map α s) =
      (complexPoints K (baseChange K XZ) (baseChangeStr XZ)).map α (pointAct XZ ρ s) := by
  obtain ⟨s, hs⟩ := s
  apply Subtype.ext
  change galSpec ρ⁻¹ ≫ (s ≫ (baseChange K XZ).map α) ≫ (galAct XZ ρ).app m =
    (galSpec ρ⁻¹ ≫ s ≫ (galAct XZ ρ).app n) ≫ (baseChange K XZ).map α
  simp only [Category.assoc]
  rw [(galAct XZ ρ).naturality]

/-- The action of a field automorphism on the simplicial set of `K`-points is simplicial. -/
noncomputable def pointActSSet (ρ : Gal K) :
    complexPoints K (baseChange K XZ) (baseChangeStr XZ) ⟶
      complexPoints K (baseChange K XZ) (baseChangeStr XZ) where
  app n := TypeCat.ofHom (pointAct XZ ρ)
  naturality {n m} α := by
    ext s
    exact pointAct_map XZ ρ α s

/-- The action of a field automorphism on the discrete simplicial scheme of `K`-points: the
summand of `s` goes to the summand of `ρ · s` through `Spec ρ`. -/
noncomputable def discAct (ρ : Gal K) :
    discreteSimplicial K (complexPoints K (baseChange K XZ) (baseChangeStr XZ)) ⟶
      discreteSimplicial K (complexPoints K (baseChange K XZ) (baseChangeStr XZ)) where
  app n := Sigma.desc fun s => galSpec ρ ≫ Sigma.ι (fun _ => Spec (.of K)) (pointAct XZ ρ s)
  naturality {n m} α := by
    refine Sigma.hom_ext _ _ fun s => ?_
    let Q := complexPoints K (baseChange K XZ) (baseChangeStr XZ)
    change Sigma.ι (fun _ : Q.obj n => Spec (.of K)) s ≫ (discreteFunctor K).map (Q.map α) ≫
        Sigma.desc (fun s : Q.obj m => galSpec ρ ≫
          Sigma.ι (fun _ : Q.obj m => Spec (.of K)) (pointAct XZ ρ s)) =
      Sigma.ι (fun _ : Q.obj n => Spec (.of K)) s ≫
        Sigma.desc (fun s : Q.obj n => galSpec ρ ≫
          Sigma.ι (fun _ : Q.obj n => Spec (.of K)) (pointAct XZ ρ s)) ≫
        (discreteFunctor K).map (Q.map α)
    rw [ι_discreteFunctor_map_assoc, Sigma.ι_desc, Sigma.ι_desc_assoc, Category.assoc,
      ι_discreteFunctor_map]
    congr 2
    exact pointAct_map XZ ρ α s

/-- **The tautological map intertwines the Galois actions.** -/
theorem discAct_comp_taut (ρ : Gal K) :
    discAct XZ ρ ≫ taut (baseChange K XZ) (baseChangeStr XZ) =
      taut (baseChange K XZ) (baseChangeStr XZ) ≫ galAct XZ ρ := by
  ext n : 2
  refine Sigma.hom_ext _ _ fun s => ?_
  let Q := complexPoints K (baseChange K XZ) (baseChangeStr XZ)
  rw [NatTrans.comp_app, NatTrans.comp_app]
  change Sigma.ι (fun _ : Q.obj n => Spec (.of K)) s ≫
      Sigma.desc (fun s : Q.obj n => galSpec ρ ≫
        Sigma.ι (fun _ : Q.obj n => Spec (.of K)) (pointAct XZ ρ s)) ≫
      (taut (baseChange K XZ) (baseChangeStr XZ)).app n =
    Sigma.ι (fun _ : Q.obj n => Spec (.of K)) s ≫
      (taut (baseChange K XZ) (baseChangeStr XZ)).app n ≫ (galAct XZ ρ).app n
  rw [Sigma.ι_desc_assoc, Category.assoc, ι_taut, ι_taut_assoc, pointAct_val,
    ← Category.assoc, galSpec_comp_inv, Category.id_comp]

end StableAdams.EtaleHomotopyType
