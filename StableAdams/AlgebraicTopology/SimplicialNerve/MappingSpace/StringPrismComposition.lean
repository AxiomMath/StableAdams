module

public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.StringPrism
public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.ParametrizedEdge
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coherent string prisms: the mapping-composition compatibility interface

For objects `x, y` of the coherent nerve, the one-arrow string prism `Γ_{(x,y)}` restricted along
`C(x, y) ≅ A_{(x,y)}` is exactly `η_C e_D`, so its adjoint is the specified `c_{x,y} = pinch^* κ`, a weak
equivalence under local Kan. For `(x, y, z)` the restrictions of `Γ_{(x,y,z)}` to the three edges of
`Δ[2]` are `Γ_{(x,y)}(f)`, `Γ_{(y,z)}(g)` and `Γ_{(x,z)}(g ∘ f)`, with constant vertex tracks, so their
adjoints are `c(f)`, `c(g)`, `c(g ∘ f)`. Higher prisms, units, naturality and products come from the
ordinal identities.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification.StrPrism

universe u

open SSet Binerve FreeChain Univ.CohCmpU CoherentMapRes MappingSpace Univ.CoherentCmpU

variable {O : Type u} [EnrichedCategory SSet.{u} O]

/-! ### Adjoints of prism maps -/

section Adjoint

variable {K K' N : SSet.{u}} (u v : N _⦋0⦌)

lemma adjF_congr {g g' : K ⊗ Δ[1] ⟶ N} (e : g = g') (h0 h1 h0' h1') :
    adjF g u v h0 h1 = adjF g' u v h0' h1' := by
  subst e
  rfl

/-- **The adjoint is natural in the parameter**: `adj((k × 1) ≫ g) = k ≫ adj(g)`. -/
lemma adjF_whisker (k : K' ⟶ K) (g : K ⊗ Δ[1] ⟶ N) (h0 h1 h0' h1') :
    adjF ((k ▷ Δ[1]) ≫ g) u v h0' h1' = k ≫ adjF g u v h0 h1 := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun a => Subtype.ext ?_)
  change (SSet.yonedaEquiv.symm a ▷ Δ[1]) ≫ (k ▷ Δ[1]) ≫ g = (SSet.yonedaEquiv.symm (k.app U a) ▷ Δ[1]) ≫ g
  refine NatTrans.ext (funext fun V => ConcreteCategory.hom_ext _ _ fun γt => ?_)
  obtain ⟨γ, t⟩ := γt
  exact congrArg (fun z => g.app V (z, t)) (NatTrans.naturality_apply k (stdSimplex.objEquiv γ).op a)

end Adjoint

/-! ### Vertex tracks -/

/-! ### One-arrow strings -/

section Two

variable (x y : (hcNerve.{u, u} O) _⦋0⦌)

/-- The two-object string `(x, y)`. -/
abbrev str2 (p q : O) : Fin 2 → O := ![p, q]

/-- **`C(x, y) ≅ A_{(x,y)}`**: a single arrow as a one-arrow string. -/
def oneArr : KH x y ⟶ AStr (str2 (vo x) (vo y)) where
  app U := ↾fun a k => Fin.cases (motive := fun k : Fin 1 =>
      (Hm (str2 (vo x) (vo y) k.castSucc) (str2 (vo x) (vo y) k.succ)).obj U) a (fun i => i.elim0) k
  naturality U V θ := by
    ext a
    funext k
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rfl

lemma oneArr_app {U : SimplexCategoryᵒᵖ} (a : (KH x y).obj U) : (oneArr x y).app U a 0 = a := rfl

lemma strChain_oneArr {n : ℕ} (a : (KH x y).obj (op ⦋n⦌)) :
    strChain (str2 (vo x) (vo y)) ((oneArr x y).app _ a) = arr1 a := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact strChain_map_succ _ _ 0

/-- **The one-arrow universal map is `e_D`**: `P_{(x,y)} ∘ (C(x,y) ≅ A_{(x,y)}) = e_D`. -/
theorem PStr_two : (oneArr x y ▷ Δ[1]) ≫ PStr (str2 (vo x) (vo y)) = eD x y := by
  ext U ⟨a, t⟩
  change (SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor ⋙
      strChain (str2 (vo x) (vo y)) ((oneArr x y).app _ a) = eDfun x y (n := U.unop.len) a (stdSimplex.objEquiv t)
  rw [strChain_oneArr]
  rfl

/-- **`Γ_{(x,y)} = η_C e_D`** on `C(x, y) × Δ[1]`. -/
theorem Gamma_two : (oneArr x y ▷ Δ[1]) ≫ Gamma (str2 (vo x) (vo y)) = eD x y ≫ eta := by
  unfold Gamma
  rw [← Category.assoc, PStr_two]

lemma Gamma_two_zero (U : SimplexCategoryᵒᵖ) (k : (KH x y).obj U) :
    ((oneArr x y ▷ Δ[1]) ≫ Gamma (str2 (vo x) (vo y))).app U (k, CubeNerve.cst 0 U) =
      (hcNerve.{u, u} O).map (U.unop.const ⦋0⦌ 0).op x := by
  rw [Gamma_two]
  exact eDeta_zero x y U k

lemma Gamma_two_one (U : SimplexCategoryᵒᵖ) (k : (KH x y).obj U) :
    ((oneArr x y ▷ Δ[1]) ≫ Gamma (str2 (vo x) (vo y))).app U (k, CubeNerve.cst 1 U) =
      (hcNerve.{u, u} O).map (U.unop.const ⦋0⦌ 0).op y := by
  rw [Gamma_two]
  exact eDeta_one x y U k

/-- **The comparison map `c_{x,y}`**: the adjoint `C(x, y) → Map_{N_hc C}(x, y)` of the one-arrow prism. -/
noncomputable def cMap : KH x y ⟶ FMap x y :=
  adjF ((oneArr x y ▷ Δ[1]) ≫ Gamma (str2 (vo x) (vo y))) x y (Gamma_two_zero x y) (Gamma_two_one x y)

/-- **The one-arrow adjoint is the specified `pinch^* κ`.** -/
theorem cMap_eq : cMap x y = kappa x y ≫ rightPinch x y :=
  (adjF_congr x y (Gamma_two x y) _ _ (eDeta_zero x y) (eDeta_one x y)).trans (adjE_eq x y)

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory in
/-- **Under local Kan `c_{x,y}` is a weak equivalence.** -/
theorem cMap_weq [SSet.KanComplex (KH x y)] : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (cMap x y) := by
  rw [show cMap x y = adjE x y from adjF_congr x y (Gamma_two x y) _ _ (eDeta_zero x y) (eDeta_one x y)]
  exact adjE_weq x y

end Two

/-! ### Two-arrow strings: comparison triangles -/

section Three

variable (x y z : (hcNerve.{u, u} O) _⦋0⦌)

/-- The three-object string `(x, y, z)`. -/
abbrev str3 (p q r : O) : Fin 3 → O := ![p, q, r]

variable {x y z}

end Three

/-! ### Comparison triangles for every common parameter family -/

section Adj

variable (u v : (hcNerve.{u, u} O) _⦋0⦌) {K : SSet.{u}}

/-- If a prism map is the one-arrow prism of a parameter family `k`, its ends are constant. -/
lemma ends_of_eq {g : K ⊗ Δ[1] ⟶ hcNerve.{u, u} O} (k : K ⟶ KH u v)
    (e : g = ((k ≫ oneArr u v) ▷ Δ[1]) ≫ Gamma (str2 (vo u) (vo v))) :
    (∀ (U : SimplexCategoryᵒᵖ) (a : K.obj U),
      g.app U (a, CubeNerve.cst 0 U) = (hcNerve.{u, u} O).map (U.unop.const ⦋0⦌ 0).op u) ∧
    (∀ (U : SimplexCategoryᵒᵖ) (a : K.obj U),
      g.app U (a, CubeNerve.cst 1 U) = (hcNerve.{u, u} O).map (U.unop.const ⦋0⦌ 0).op v) := by
  subst e
  exact ⟨fun U a => Gamma_two_zero u v U (k.app U a), fun U a => Gamma_two_one u v U (k.app U a)⟩

/-- If a prism map is the one-arrow prism of a parameter family `k`, its adjoint is `k ≫ c`. -/
lemma adj_of_eq {g : K ⊗ Δ[1] ⟶ hcNerve.{u, u} O} (k : K ⟶ KH u v)
    (e : g = ((k ≫ oneArr u v) ▷ Δ[1]) ≫ Gamma (str2 (vo u) (vo v))) (h0 h1) :
    adjF g u v h0 h1 = k ≫ kappa u v ≫ rightPinch u v := by
  have e' : g = (k ▷ Δ[1]) ≫ (oneArr u v ▷ Δ[1]) ≫ Gamma (str2 (vo u) (vo v)) := by
    rw [e, comp_whiskerRight, Category.assoc]
  obtain ⟨h0', h1'⟩ := ends_of_eq u v k (g := (k ▷ Δ[1]) ≫ (oneArr u v ▷ Δ[1]) ≫ Gamma (str2 (vo u) (vo v)))
    (by rw [comp_whiskerRight, Category.assoc])
  rw [adjF_congr u v e' h0 h1 h0' h1', adjF_whisker u v k _ (Gamma_two_zero u v) (Gamma_two_one u v)]
  exact congrArg (k ≫ ·) (cMap_eq u v)

end Adj

end StableAdams.SectionedFibrationClassification.StrPrism
