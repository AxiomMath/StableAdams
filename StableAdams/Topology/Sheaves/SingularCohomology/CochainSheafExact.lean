module

public import StableAdams.Topology.Sheaves.SingularCohomology.CochainSheaf
import StableAdams.Topology.Sheaves.SingularCohomology.LocalExactness
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Exactness of the singular cochain sheaves in positive degrees

* **`exact_of_locally_exact`**: a short complex `F₁ ⟶ F₂ ⟶ F₃` of abelian sheaves on a space is exact as soon as
  every section of `F₂` killed by the second map is, near every point, the image of a section of `F₁`
  (checked on stalks, Mathlib `exact_iff_stalkFunctor_map_exact`, with `exists_germ_eq`/`germ_eq`);
* **`qSheaf_exact_succ`**: on a hereditarily paracompact normal space whose points have arbitrarily small open
  neighbourhoods with vanishing `ConstCoh` in degree `n + 1`, the singular cochain sheaves
  `Qⁿ ⟶ Q^{n+1} ⟶ Q^{n+2}` are exact (`qD_locally_exact`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TopCat.Presheaf StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable {X : TopCat.{u}}

/-- **Local exactness implies exactness**, for abelian sheaves on a space. -/
theorem exact_of_locally_exact (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X))
    (hloc : ∀ (U : Opens X) (s : S.X₂.obj.obj (op U)), S.g.hom.app (op U) s = 0 → ∀ x ∈ U,
      ∃ (W : Opens X) (h : W ≤ U), x ∈ W ∧ ∃ t : S.X₁.obj.obj (op W),
        S.f.hom.app (op W) t = S.X₂.obj.map (homOfLE h).op s) : S.Exact := by
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  intro x
  rw [ShortComplex.ab_exact_iff]
  intro y hy
  obtain ⟨U, hxU, s, rfl⟩ := exists_germ_eq S.X₂.obj y
  change (stalkFunctor AddCommGrpCat x).map S.g.hom (TopCat.Presheaf.germ S.X₂.obj U x hxU s) = 0 at hy
  rw [stalkFunctor_map_germ_apply] at hy
  have hy' : TopCat.Presheaf.germ S.X₃.obj U x hxU (S.g.hom.app (op U) s) = TopCat.Presheaf.germ S.X₃.obj U x hxU 0 := by
    rw [hy]; exact (map_zero _).symm
  obtain ⟨V, hxV, iV, iV', e⟩ := TopCat.Presheaf.germ_eq S.X₃.obj x hxU hxU _ _ hy'
  rw [map_zero] at e
  have hgV : S.g.hom.app (op V) (S.X₂.obj.map iV.op s) = 0 := by
    have := congrArg (fun f => f s) (congrArg ConcreteCategory.hom (S.g.hom.naturality iV.op))
    simp only [ConcreteCategory.comp_apply] at this
    rw [this, e]
  obtain ⟨W, hWV, hxW, t, ht⟩ := hloc V _ hgV x hxV
  refine ⟨TopCat.Presheaf.germ S.X₁.obj W x hxW t, ?_⟩
  change (stalkFunctor AddCommGrpCat x).map S.f.hom (TopCat.Presheaf.germ S.X₁.obj W x hxW t) = TopCat.Presheaf.germ S.X₂.obj U x hxU s
  rw [stalkFunctor_map_germ_apply, ht, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]

variable (k : Type u) [Field k]

/-- **The singular cochain sheaves are exact in positive degrees.** -/
theorem qSheaf_exact_succ (hX : OpensParaNormal X) (n : ℕ)
    (hloc : ∀ (x : X) (O : Opens X), x ∈ O → ∃ N : Opens X, x ∈ N ∧ N ≤ O ∧
      ∀ c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of N)) (n + 1), c = 0) :
    (ShortComplex.mk (qSheafD k hX n) (qSheafD k hX (n + 1)) (qSheafD_comp k hX n)).Exact := by
  refine exact_of_locally_exact _ fun U s hs x hx => ?_
  obtain ⟨W, h, hxW, b, hb⟩ := qD_locally_exact k n s hs hx (hloc x)
  exact ⟨W, h, hxW, b, hb⟩

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
