module

public import Mathlib.Topology.Covering.Quotient
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.Topology.Connected.LocallyPathConnected
public import StableAdams.AlgebraicTopology.SimplicialSet.FreeCovering
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.StdSimplexSetModel

@[expose] public section

/-!
# Singular simplices of a finite quotient covering

If `f : E → X` is a quotient covering map for an action of a group `G` on `E`
(`IsQuotientCoveringMap f G`), then on singular simplicial sets `Sing E → Sing X` is a free
simplicial `G`-covering: every singular simplex of `X` lifts (topological simplices are simply
connected and locally path connected), two lifts differ by a unique element of `G`, and `G` acts
freely. With the covering transfer, for finite `G`,
`H_n(X; ℚ) ≅ H_n(E; ℚ)^G` in singular homology.
-/

noncomputable section

open CategoryTheory Opposite

namespace StableAdams.ConnectiveComplexKTheory

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {G : Type} [Group G]
  [MulAction G E] {f : E → X} (hf : IsQuotientCoveringMap f G)

/-- The domain of singular `Δ`-simplices. -/
abbrev SimpDom' (Δ : SimplexCategoryᵒᵖ) := stdSimplex ℝ (Fin (Δ.unop.len + 1))

instance (Δ : SimplexCategoryᵒᵖ) : ContractibleSpace (SimpDom' Δ) :=
  (convex_stdSimplex ℝ _).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩

instance (Δ : SimplexCategoryᵒᵖ) : SimplyConnectedSpace (SimpDom' Δ) :=
  SimplyConnectedSpace.ofContractible _

instance (Δ : SimplexCategoryᵒᵖ) : LocallyPathConnectedSpace (SimpDom' Δ) :=
  (convex_stdSimplex ℝ _).locallyPathConnectedSpace

/-- The basepoint vertex of a topological simplex. -/
def simpVertex (Δ : SimplexCategoryᵒᵖ) : SimpDom' Δ := ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩

include hf

/-- The translation by `g` as a continuous map. -/
def smulTop (g : G) : TopCat.of E ⟶ TopCat.of E :=
  TopCat.ofHom ⟨(g • ·), hf.toContinuousConstSMul.continuous_const_smul g⟩

/-- The projection as a continuous map. -/
def projTop : TopCat.of E ⟶ TopCat.of X := TopCat.ofHom ⟨f, hf.toIsQuotientMap.continuous⟩

/-- The singular simplicial `G`-set of `E`. -/
def singAction : SimplicialObject (Action (Type) G) where
  obj Δ :=
    { V := (TopCat.toSSet.obj (TopCat.of E)).obj Δ
      ρ :=
        { toFun := fun g => .of ((TopCat.toSSet.map (smulTop hf g)).app Δ)
          map_one' := by
            have : smulTop hf (1 : G) = 𝟙 _ := by ext x; exact one_smul G x
            rw [this, CategoryTheory.Functor.map_id]; rfl
          map_mul' := fun g h => by
            have : smulTop hf (g * h) = smulTop hf h ≫ smulTop hf g := by
              ext x; exact mul_smul g h x
            rw [this, CategoryTheory.Functor.map_comp]; rfl } }
  map {Δ Δ'} φ :=
    { hom := (TopCat.toSSet.obj (TopCat.of E)).map φ
      comm := fun g => ((TopCat.toSSet.map (smulTop hf g)).naturality φ).symm }
  map_id Δ := by apply Action.Hom.ext; exact (TopCat.toSSet.obj (TopCat.of E)).map_id Δ
  map_comp φ ψ := by apply Action.Hom.ext; exact (TopCat.toSSet.obj (TopCat.of E)).map_comp φ ψ

/-- The singular map of the covering. -/
def singProj : singAction hf ⋙ Action.forget (Type) G ⟶ TopCat.toSSet.obj (TopCat.of X) where
  app Δ := (TopCat.toSSet.map (projTop hf)).app Δ
  naturality _ _ φ := (TopCat.toSSet.map (projTop hf)).naturality φ

theorem singProj_eval {Δ : SimplexCategoryᵒᵖ} (a : (TopCat.toSSet.obj (TopCat.of E)).obj Δ) :
    TopCat.toSSetObjEquiv (TopCat.of X) Δ ((singProj hf).app Δ a) =
      (projTop hf).hom.comp (TopCat.toSSetObjEquiv (TopCat.of E) Δ a) := rfl

theorem singAction_eval (g : G) {Δ : SimplexCategoryᵒᵖ}
    (a : (TopCat.toSSet.obj (TopCat.of E)).obj Δ) :
    TopCat.toSSetObjEquiv (TopCat.of E) Δ (((singAction hf).obj Δ).ρ g a) =
      (smulTop hf g).hom.comp (TopCat.toSSetObjEquiv (TopCat.of E) Δ a) := rfl

theorem sing_surj (Δ : SimplexCategoryᵒᵖ) : Function.Surjective ((singProj hf).app Δ) := by
  intro y
  set σ := TopCat.toSSetObjEquivSet (TopCat.of X) Δ y
  obtain ⟨e₀, he₀⟩ := hf.toIsQuotientMap.surjective (σ (simpVertex Δ))
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hf.isCoveringMap.existsUnique_continuousMap_lifts σ (simpVertex Δ) e₀ he₀
  refine ⟨(TopCat.toSSetObjEquivSet (TopCat.of E) Δ).symm F, ?_⟩
  apply (TopCat.toSSetObjEquivSet (TopCat.of X) Δ).injective
  refine (TopCat.toSSetObjEquivSet_toSSet_map (projTop hf) _).trans ?_
  rw [Equiv.apply_symm_apply]
  ext t
  exact congrFun hF t

theorem sing_inv (Δ : SimplexCategoryᵒᵖ) (g : G) (a : (TopCat.toSSet.obj (TopCat.of E)).obj Δ) :
    (singProj hf).app Δ (((singAction hf).obj Δ).ρ g a) = (singProj hf).app Δ a := by
  apply (TopCat.toSSetObjEquiv (TopCat.of X) Δ).injective
  ext t
  exact hf.map_smul g

theorem sing_free (Δ : SimplexCategoryᵒᵖ) (g : G) (a : (TopCat.toSSet.obj (TopCat.of E)).obj Δ)
    (h : ((singAction hf).obj Δ).ρ g a = a) : g = 1 := by
  have h' := congrArg (fun b => TopCat.toSSetObjEquivSet (TopCat.of E) Δ b (simpVertex Δ)) h
  have := hf.isCancelSMul
  refine IsCancelSMul.right_cancel g 1 (TopCat.toSSetObjEquivSet (TopCat.of E) Δ a (simpVertex Δ)) ?_
  rw [one_smul]
  exact h'

theorem sing_orbit (Δ : SimplexCategoryᵒᵖ) (a b : (TopCat.toSSet.obj (TopCat.of E)).obj Δ)
    (h : (singProj hf).app Δ a = (singProj hf).app Δ b) :
    ∃ g : G, ((singAction hf).obj Δ).ρ g a = b := by
  set A := TopCat.toSSetObjEquivSet (TopCat.of E) Δ a
  set B := TopCat.toSSetObjEquivSet (TopCat.of E) Δ b
  have hAB : (projTop hf).hom.comp A = (projTop hf).hom.comp B :=
    congrArg (TopCat.toSSetObjEquivSet (TopCat.of X) Δ) h
  have h0 : f (B (simpVertex Δ)) = f (A (simpVertex Δ)) :=
    (congrArg (fun φ : C(SimpDom' Δ, X) => φ (simpVertex Δ)) hAB).symm
  obtain ⟨g, hg⟩ := hf.apply_eq_iff_mem_orbit.mp h0
  refine ⟨g, ?_⟩
  apply (TopCat.toSSetObjEquivSet (TopCat.of E) Δ).injective
  change (smulTop hf g).hom.comp A = B
  obtain ⟨F, -, huniq⟩ := hf.isCoveringMap.existsUnique_continuousMap_lifts
    ((projTop hf).hom.comp B) (simpVertex Δ) (B (simpVertex Δ)) rfl
  have e1 := huniq ((smulTop hf g).hom.comp A) ⟨hg, by
    funext t; change f (g • A t) = f (B t); rw [hf.map_smul]
    exact congrArg (fun φ : C(SimpDom' Δ, X) => φ t) hAB⟩
  have e2 := huniq B ⟨rfl, rfl⟩
  exact e1.trans e2.symm

/-- **The singular simplicial covering** of a quotient covering map. -/
def singCovering : StableAdams.FreeSimplicialCovering.SimplicialCovering G where
  S := singAction hf
  T := TopCat.toSSet.obj (TopCat.of X)
  q := singProj hf
  surj := sing_surj hf
  orbit := sing_orbit hf
  inv n g a := sing_inv hf n g a
  free n g a := sing_free hf n g a

end StableAdams.ConnectiveComplexKTheory
