module

public import Mathlib.AlgebraicTopology.MooreComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Elements of the normalized Moore complex of a simplicial module

For a simplicial `R`-module `G`, the normalized Moore complex `N G` of Mathlib
(`AlgebraicTopology.normalizedMooreComplex`) has `N_k G = ⋂_{i ≥ 1} ker d_i` as a subobject of
`G_k` and differential induced by `d_0`. We describe its elements through the subobject arrow
`mooreIncl G k : N_k G → G_k`: it is injective, its image in positive degree is exactly the set of
simplices whose faces `d_i`, `i ≥ 1`, vanish, it is surjective in degree `0`, it intertwines the
differential with `d_0`, and it is natural in `G`.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology

universe u v

namespace StableAdams.ArithmeticFractureSquare.SimplicialModel

variable {R : Type u} [Ring R]

section

variable (G : SimplicialObject (ModuleCat.{v} R))

/-- The normalized Moore complex `N G` of a simplicial module. -/
noncomputable abbrev moore : ChainComplex (ModuleCat.{v} R) ℕ :=
  (normalizedMooreComplex (ModuleCat.{v} R)).obj G

/-- The inclusion `N_k G → G_k`. -/
noncomputable def mooreIncl (k : ℕ) : (moore G).X k →ₗ[R] G _⦋k⦌ :=
  (NormalizedMooreComplex.objX G k).arrow.hom

lemma mooreIncl_injective (k : ℕ) : Function.Injective (mooreIncl G k) :=
  (ModuleCat.mono_iff_injective (NormalizedMooreComplex.objX G k).arrow).1 inferInstance

lemma mooreIncl_zero_surjective : Function.Surjective (mooreIncl G 0) := by
  have : IsIso (NormalizedMooreComplex.objX G 0).arrow := by
    rw [NormalizedMooreComplex.objX_zero]; infer_instance
  exact (ConcreteCategory.bijective_of_isIso (NormalizedMooreComplex.objX G 0).arrow).2

lemma mooreIncl_face (k : ℕ) (z : (moore G).X (k + 1)) (i : Fin (k + 1)) :
    (G.δ i.succ).hom (mooreIncl G (k + 1) z) = 0 := by
  have h : (NormalizedMooreComplex.objX G (k + 1)).arrow ≫ G.δ i.succ = 0 := by
    rw [NormalizedMooreComplex.objX_add_one,
      ← Subobject.factorThru_arrow _ _
        (Subobject.finset_inf_arrow_factors Finset.univ _ i (by simp)),
      Category.assoc, kernelSubobject_arrow_comp, comp_zero]
  exact congrArg (fun φ => φ.hom z) h

lemma exists_incl (k : ℕ) (y : G _⦋k + 1⦌) (hy : ∀ i : Fin (k + 1), (G.δ i.succ).hom y = 0) :
    ∃ z, mooreIncl G (k + 1) z = y := by
  let S : Submodule R (G _⦋k + 1⦌) := ⨅ i : Fin (k + 1), LinearMap.ker (G.δ i.succ).hom
  let f : ModuleCat.of R S ⟶ G _⦋k + 1⦌ := ModuleCat.ofHom S.subtype
  have hf : (NormalizedMooreComplex.objX G (k + 1)).Factors f := by
    rw [NormalizedMooreComplex.objX_add_one]
    refine (Subobject.finset_inf_factors f).2 fun i _ => kernelSubobject_factors _ _ ?_
    ext ⟨s, hs⟩
    exact (Submodule.mem_iInf _).1 hs i
  refine ⟨((NormalizedMooreComplex.objX G (k + 1)).factorThru f hf).hom
    ⟨y, (Submodule.mem_iInf _).2 fun i => hy i⟩, ?_⟩
  exact congrArg (fun φ => φ.hom (⟨y, (Submodule.mem_iInf _).2 fun i => hy i⟩ : S))
    (Subobject.factorThru_arrow _ f hf)

lemma mooreIncl_d (k : ℕ) (z : (moore G).X (k + 1)) :
    mooreIncl G k (((moore G).d (k + 1) k).hom z) = (G.δ 0).hom (mooreIncl G (k + 1) z) := by
  have h : NormalizedMooreComplex.objD G k ≫ (NormalizedMooreComplex.objX G k).arrow =
      (NormalizedMooreComplex.objX G (k + 1)).arrow ≫ G.δ 0 := by
    rcases k with _ | k
    · simp [NormalizedMooreComplex.objD]
    · simp [NormalizedMooreComplex.objD]
  have h' := congrArg (fun φ => φ.hom z) h
  rw [normalizedMooreComplex_objD]
  exact h'

end

lemma mooreIncl_naturality {G H : SimplicialObject (ModuleCat.{v} R)} (f : G ⟶ H) (k : ℕ)
    (z : (moore G).X k) :
    mooreIncl H k ((((normalizedMooreComplex (ModuleCat.{v} R)).map f).f k).hom z) =
      (f.app (op ⦋k⦌)).hom (mooreIncl G k z) := by
  have h : ((normalizedMooreComplex (ModuleCat.{v} R)).map f).f k ≫
      (NormalizedMooreComplex.objX H k).arrow =
      (NormalizedMooreComplex.objX G k).arrow ≫ f.app (op ⦋k⦌) := by
    simp only [normalizedMooreComplex_map, NormalizedMooreComplex.map_f]
    exact Subobject.factorThru_arrow _ _ _
  exact congrArg (fun φ => φ.hom z) h

end StableAdams.ArithmeticFractureSquare.SimplicialModel
