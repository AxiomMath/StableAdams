module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.DiscreteSimplicialScheme
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCech.Functoriality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Complex points and the tautological map from the discrete simplicial scheme

For a simplicial scheme `X` with structure map `π : X ⟶ Spec k`, the simplicial set `X(k)` of
`k`-points (sections of `X_n ⟶ Spec k`), the tautological map `X(k)_k ⟶ X` from the discrete
simplicial scheme `n ↦ ∐_{X(k)_n} Spec k`, and the induced natural map of `RC(X)`-diagrams

`EGal ⊗ X(k) ⟶ X_ret`,

through `(X(k)_k)_ret ∘ taut^* ≅ EGal ⊗ X(k)`. This is the uncompleted part of the comparison
`η : X(ℂ)^∧_p ⟶ Ét_p(X)`; the Bousfield–Kan completion, homotopy limit and product pairing that
complete it are external interfaces.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory

namespace StableAdams.EtaleHomotopyType

open StableAdams.AlgebraicPermutativeCategories

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω]

instance (T : Type u) : IsLocallyNoetherian (discreteScheme k T) := by
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType)
  have : LocallyOfFiniteType (Sigma.desc fun _ : T => 𝟙 (Spec (.of k))) :=
    IsZariskiLocalAtSource.sigmaDesc (P := @LocallyOfFiniteType) fun _ => inferInstance
  exact SimplicialRigidCover.isLocallyNoetherian_of_locallyOfFiniteType_field k _ (Sigma.desc fun _ => 𝟙 _)

instance (X : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    IsLocallyNoetherian ((discreteSimplicial k X).obj n) :=
  inferInstanceAs (IsLocallyNoetherian (discreteScheme k (X.obj n)))

variable [IsAlgClosed k]

omit [IsAlgClosed k] in
variable (k) in
/-- The simplicial set `X(k)` of `k`-points of a simplicial scheme over `Spec k`: its
`n`-simplices are the sections of `X_n ⟶ Spec k`. -/
noncomputable def complexPoints (X : SimplicialObject Scheme.{u})
    (π : X ⟶ (SimplicialObject.const Scheme.{u}).obj (Spec (.of k))) : SSet.{u} where
  obj n := {s : Spec (.of k) ⟶ X.obj n // s ≫ π.app n = 𝟙 _}
  map α := TypeCat.ofHom fun s => ⟨s.1 ≫ X.map α, by
    rw [Category.assoc, π.naturality]
    erw [Category.comp_id]
    exact s.2⟩
  map_id n := by
    ext s
    change s.1 ≫ X.map (𝟙 n) = s.1
    rw [X.map_id, Category.comp_id]
  map_comp α β := by
    ext s
    change s.1 ≫ X.map (α ≫ β) = (s.1 ≫ X.map α) ≫ X.map β
    rw [X.map_comp, Category.assoc]

omit [IsAlgClosed k] in
/-- The tautological map `X(k)_k ⟶ X` from the discrete simplicial scheme on the `k`-points:
on the summand of a section `s : Spec k ⟶ X_n` it is `s`. -/
noncomputable def taut (X : SimplicialObject Scheme.{u})
    (π : X ⟶ (SimplicialObject.const Scheme.{u}).obj (Spec (.of k))) :
    discreteSimplicial k (complexPoints k X π) ⟶ X where
  app n := Sigma.desc fun s => s.1
  naturality {n m} α := by
    refine Sigma.hom_ext _ _ fun s => ?_
    change Sigma.ι _ s ≫ (discreteFunctor k).map ((complexPoints k X π).map α) ≫
        Sigma.desc (fun s : (complexPoints k X π).obj m => s.1) =
      Sigma.ι _ s ≫ Sigma.desc (fun s : (complexPoints k X π).obj n => s.1) ≫ X.map α
    rw [ι_discreteFunctor_map_assoc, Sigma.ι_desc, Sigma.ι_desc_assoc]
    rfl

omit [IsAlgClosed k] in
@[reassoc (attr := simp)]
lemma ι_taut (X : SimplicialObject Scheme.{u})
    (π : X ⟶ (SimplicialObject.const Scheme.{u}).obj (Spec (.of k)))
    (n : SimplexCategoryᵒᵖ) (s : (complexPoints k X π).obj n) :
    Sigma.ι (fun _ : (complexPoints k X π).obj n => Spec (.of k)) s ≫ (taut X π).app n = s.1 :=
  Sigma.ι_desc _ _

end StableAdams.EtaleHomotopyType
