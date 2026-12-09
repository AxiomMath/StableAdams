module

public import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.SingularBarComparison
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Topological semidirect products with a discrete factor and their singular bars

For a topological group `T`, a discrete group `K` and `φ : K →* MulAut T` by continuous automorphisms,
`TSemi φ = T ⋊ K` topologized as `T × K` is a topological group; `K` acts on the singular bar of `T`
(`semiSingAct`, through `autBar`). On a singular simplex of the bar of `T ⋊ K` the `K`-labels are constant
(`rts_const`, the simplex is connected) and the twisted torus part `twS` is continuous.
-/

open CategoryTheory Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.Bar

noncomputable section

set_option linter.unusedSectionVars false

set_option maxHeartbeats 4000000

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {T K : Type} [TopologicalSpace T] [Group T] [IsTopologicalGroup T] [Group K] [TopologicalSpace K]
  [DiscreteTopology K] (φ : K →* MulAut T)

/-- The semidirect product `T ⋊ K` topologized as `T × K` (`K` discrete). -/
abbrev TSemi : Type := T ⋊[φ] K

instance : Group (TSemi φ) := inferInstanceAs (Group (T ⋊[φ] K))

/-- The coordinates of the semidirect product. -/
def tsCoord (x : TSemi φ) : T × K := ((x : T ⋊[φ] K).left, (x : T ⋊[φ] K).right)

instance : TopologicalSpace (TSemi φ) := TopologicalSpace.induced (tsCoord φ) inferInstance

lemma continuous_tsCoord : Continuous (tsCoord φ) := continuous_induced_dom

lemma continuous_ts_left : Continuous fun x : TSemi φ => (x : T ⋊[φ] K).left :=
  continuous_fst.comp (continuous_tsCoord φ)

lemma continuous_ts_right : Continuous fun x : TSemi φ => (x : T ⋊[φ] K).right :=
  continuous_snd.comp (continuous_tsCoord φ)

lemma continuous_ts_iff {Y : Type} [TopologicalSpace Y] (f : Y → TSemi φ) :
    Continuous f ↔ (Continuous fun y => (f y : T ⋊[φ] K).left) ∧ Continuous fun y => (f y : T ⋊[φ] K).right := by
  refine ⟨fun h => ⟨(continuous_ts_left φ).comp h, (continuous_ts_right φ).comp h⟩, fun h => ?_⟩
  exact continuous_induced_rng.2 (h.1.prodMk h.2)

variable [hc : Fact (∀ k, Continuous (φ k))]

omit [IsTopologicalGroup T] in
lemma continuous_aut_apply : Continuous fun p : K × T => φ p.1 p.2 :=
  continuous_prod_of_discrete_left.2 fun k => hc.out k

instance : IsTopologicalGroup (TSemi φ) where
  continuous_mul := by
    refine (continuous_ts_iff φ _).2 ⟨?_, ?_⟩
    · change Continuous fun p : TSemi φ × TSemi φ =>
        (p.1 : T ⋊[φ] K).left * φ (p.1 : T ⋊[φ] K).right (p.2 : T ⋊[φ] K).left
      exact ((continuous_ts_left φ).comp continuous_fst).mul ((continuous_aut_apply φ).comp
        (((continuous_ts_right φ).comp continuous_fst).prodMk ((continuous_ts_left φ).comp continuous_snd)))
    · change Continuous fun p : TSemi φ × TSemi φ => (p.1 : T ⋊[φ] K).right * (p.2 : T ⋊[φ] K).right
      exact ((continuous_ts_right φ).comp continuous_fst).mul ((continuous_ts_right φ).comp continuous_snd)
  continuous_inv := by
    refine (continuous_ts_iff φ _).2 ⟨?_, ?_⟩
    · change Continuous fun x : TSemi φ => φ (x : T ⋊[φ] K).right⁻¹ (x : T ⋊[φ] K).left⁻¹
      exact (continuous_aut_apply φ).comp (((continuous_ts_right φ).inv).prodMk (continuous_ts_left φ).inv)
    · change Continuous fun x : TSemi φ => (x : T ⋊[φ] K).right⁻¹
      exact (continuous_ts_right φ).inv

/-- The automorphism `φ σ⁻¹` of the bar nerve space of `T`. -/
def autBar (σ : K) : topDiag (trivTopAct T) ⟶ topDiag (trivTopAct T) :=
  (trivTopCoord (φ σ⁻¹).toMonoidHom (hc.out σ⁻¹)).topDiagHom

lemma autBar_one : autBar φ 1 = 𝟙 _ :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun p => by
    apply Prod.ext
    · rfl
    funext k
    change φ 1⁻¹ (p.2 k) = p.2 k
    simp)

lemma autBar_mul (σ τ : K) : autBar φ (σ * τ) = autBar φ σ ≫ autBar φ τ :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun p => by
    apply Prod.ext
    · rfl
    funext k
    change φ (σ * τ)⁻¹ (p.2 k) = φ τ⁻¹ (φ σ⁻¹ (p.2 k))
    simp [mul_inv_rev, MulAut.mul_apply])

lemma diagSingMap_natural_apply {Y Y' : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} (f : Y ⟶ Y') {s t : SimplexCategoryᵒᵖ}
    (α : s ⟶ t) (x : (diagSing Y).obj s) :
    (diagSing Y').map α ((diagSingMap f).app s x) = (diagSingMap f).app t ((diagSing Y).map α x) :=
  (ConcreteCategory.congr_hom ((diagSingMap f).naturality α) x).symm

/-- **`K` acting on the singular bar of `T` through `φ`.** -/
def semiSingAct : SimpActData (diagSing (topDiag (trivTopAct T))) K where
  act n :=
    { act := fun x σ => (diagSingMap (autBar φ σ)).app n x
      act_one := fun x => by rw [autBar_one]; rfl
      act_mul := fun x σ τ => by rw [autBar_mul]; rfl }
  equivariant α x σ := diagSingMap_natural_apply (autBar φ σ) α x

/-! ### The twisted identification on singular simplices -/

/-- Singular simplices of the bar nerve space as continuous maps. -/
abbrev simpl {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] (n : SimplexCategoryᵒᵖ)
    (x : (diagSing (topDiag (trivTopAct G))).obj n) :
    C(stdSimplex ℝ (Fin (n.unop.len + 1)), PUnit.{1} × (Fin n.unop.len → G)) :=
  TopCat.toSSetObjEquivSet _ n x

/-- The permutation part of a singular simplex of the semidirect bar (constant on the simplex). -/
def rtsS (n : SimplexCategoryᵒᵖ) (x : (diagSing (topDiag (trivTopAct (TSemi φ)))).obj n) : Fin n.unop.len → K :=
  fun k => ((simpl n x (stdSimplex.vertex 0)).2 k : T ⋊[φ] K).right

lemma rts_const (n : SimplexCategoryᵒᵖ) (x : (diagSing (topDiag (trivTopAct (TSemi φ)))).obj n)
    (t : stdSimplex ℝ (Fin (n.unop.len + 1))) (k : Fin n.unop.len) :
    ((simpl n x t).2 k : T ⋊[φ] K).right = rtsS φ n x k := by
  have := isPreconnected_stdSimplex n.unop.len
  have hc' : Continuous fun t : stdSimplex ℝ (Fin (n.unop.len + 1)) => ((simpl n x t).2 k : T ⋊[φ] K).right :=
    (continuous_ts_right φ).comp ((continuous_apply k).comp (continuous_snd.comp (simpl n x).continuous))
  exact PreconnectedSpace.constant inferInstance hc'

/-- The twisted torus part of a singular simplex of the semidirect bar. -/
def twS (n : SimplexCategoryᵒᵖ) (x : (diagSing (topDiag (trivTopAct (TSemi φ)))).obj n) :
    C(stdSimplex ℝ (Fin (n.unop.len + 1)), PUnit.{1} × (Fin n.unop.len → T)) :=
  ⟨fun t => (PUnit.unit, fun k => φ (prefixProd (rtsS φ n x) k.castSucc) ((simpl n x t).2 k : T ⋊[φ] K).left),
    continuous_const.prodMk (continuous_pi fun k => (hc.out _).comp ((continuous_ts_left φ).comp
      ((continuous_apply k).comp (continuous_snd.comp (simpl n x).continuous))))⟩

end StableAdams.ArithmeticFractureSquare.PointNerve
