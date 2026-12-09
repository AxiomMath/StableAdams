module

public import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.CircleShift
public import StableAdams.Topology.Homotopy.Connectivity.SimplyConnectedRealization
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.RealizedStructureMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized levels `|∇B(n)|`, `n ≥ 2`, of a reduced Γ-space are simply connected

Write `V = nablaBis B (m + 1)`, the bisimplicial object with diagonal `∇B(m + 2)`
(`nablaBis_diag_map`). Its row `V_{0,*}` and, since `S^{m+1}_0` is the point, its column `V_{*,0}`
are the point. For an edge `e ∈ V_{1,1}` the `2`-simplex `σ = s₀ʰ s₁ᵛ e` has
`d₁ σ = e`, while `d₀ σ = s₀ᵛ d₀ᵛ e` and `d₂ σ = s₀ʰ d₁ʰ e` factor through the point, so they are
the base point (`edgesFilled_nablaLevel`). The vertex set is the point. Hence
`π₁(|∇B(m + 2)|) = 0` at every vertex (`subsingleton_pi1_nablaLevel`).
-/

noncomputable section

open CategoryTheory Opposite Simplicial

universe u

namespace StableAdams.ConnectiveComplexKTheory.GammaConnectivity

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.FinPt

variable (B : GammaSpace.{u})

theorem pointed_map_of_subsingleton {X Y : Pointed.{u}} [Subsingleton X] (f : X ⟶ Y) (x : X) :
    f.toFun x = Y.point := by
  rw [Subsingleton.elim x X.point]
  exact f.map_point

/-- The column `V_{*,0}` of `nablaBis B (m + 1)` is the point. -/
theorem nablaBis_col_zero_subsingleton (m : ℕ) (a : SimplexCategoryᵒᵖ) :
    Subsingleton (((nablaBis B (m + 1)).obj a).obj (op ⦋0⦌)) := by
  rw [nablaBis_obj_obj]
  have h : smashObj (circle.obj a) ((sphere (m + 1)).obj (op ⦋0⦌)) = FinPt.of 0 :=
    FinPt.eq_of_n_eq_zero (by
      change a.unop.len * (0 * _) = 0
      rw [Nat.zero_mul, Nat.mul_zero])
  rw [h]
  exact B.property _

/-- The vertices of `∇B(n + 1)` form the point. -/
theorem nablaLevel_zero_subsingleton (n : ℕ) :
    Subsingleton ((B.nablaLevel (n + 1)).obj (op ⦋0⦌)) := by
  change Subsingleton ((B.obj.obj ((sphere (n + 1)).obj (op ⦋0⦌))).obj (op ⦋0⦌))
  have h : (sphere (n + 1)).obj (op ⦋0⦌) = FinPt.of 0 :=
    FinPt.eq_of_n_eq_zero (by change 0 * _ = 0; exact Nat.zero_mul _)
  rw [h]
  exact B.property _

instance (n : ℕ) : Subsingleton ((PtSSet.toSSet.obj (B.nablaLevel (n + 1))) _⦋0⦌) :=
  nablaLevel_zero_subsingleton B n

theorem diag_face (n : ℕ) {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) (x : (B.nablaLevel (n + 1)).obj K) :
    ((B.nablaLevel (n + 1)).map θ).toFun x =
      (((nablaBis B n).obj L).map θ).toFun ((((nablaBis B n).map θ).app K).toFun x) := by
  rw [← nablaBis_diag_map]
  rfl

theorem bis_h_comp (n : ℕ) {a b c : SimplexCategoryᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (K : SimplexCategoryᵒᵖ)
    (x : ((nablaBis B n).obj a).obj K) :
    (((nablaBis B n).map g).app K).toFun ((((nablaBis B n).map f).app K).toFun x) =
      (((nablaBis B n).map (f ≫ g)).app K).toFun x := by
  rw [Functor.map_comp]
  rfl

theorem bis_v_comp (n : ℕ) (a : SimplexCategoryᵒᵖ) {K L M : SimplexCategoryᵒᵖ} (f : K ⟶ L) (g : L ⟶ M)
    (x : ((nablaBis B n).obj a).obj K) :
    (((nablaBis B n).obj a).map g).toFun ((((nablaBis B n).obj a).map f).toFun x) =
      (((nablaBis B n).obj a).map (f ≫ g)).toFun x := by
  rw [Functor.map_comp]
  rfl

theorem bis_h_id (n : ℕ) (a K : SimplexCategoryᵒᵖ) (x : ((nablaBis B n).obj a).obj K) :
    (((nablaBis B n).map (𝟙 a)).app K).toFun x = x := by
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem bis_v_id (n : ℕ) (a K : SimplexCategoryᵒᵖ) (x : ((nablaBis B n).obj a).obj K) :
    (((nablaBis B n).obj a).map (𝟙 K)).toFun x = x := by
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem face_one_aux (m : ℕ) (x : ((nablaBis B (m + 1)).obj (op ⦋1⦌)).obj (op ⦋1⦌)) :
    (((nablaBis B (m + 1)).obj (op ⦋1⦌)).map (SimplexCategory.δ (1 : Fin 3)).op).toFun
      ((((nablaBis B (m + 1)).map ((SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2)).op)).app
        (op ⦋2⦌)).toFun ((((nablaBis B (m + 1)).obj (op ⦋1⦌)).map (SimplexCategory.σ (1 : Fin 2)).op).toFun x)) =
      x := by
  rw [show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ by decide, op_id, bis_h_id,
    bis_v_comp, ← op_comp,
    show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ by decide, op_id, bis_v_id]

theorem face_zero_aux (m : ℕ) (x : ((nablaBis B (m + 1)).obj (op ⦋1⦌)).obj (op ⦋1⦌)) :
    (((nablaBis B (m + 1)).obj (op ⦋1⦌)).map (SimplexCategory.δ (0 : Fin 3)).op).toFun
      ((((nablaBis B (m + 1)).map ((SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2)).op)).app
        (op ⦋2⦌)).toFun ((((nablaBis B (m + 1)).obj (op ⦋1⦌)).map (SimplexCategory.σ (1 : Fin 2)).op).toFun x)) =
      (((nablaBis B (m + 1)).obj (op ⦋1⦌)).obj (op ⦋1⦌)).point := by
  rw [show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ by decide, op_id, bis_h_id,
    bis_v_comp, ← op_comp, show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
      SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) by decide, op_comp, ← bis_v_comp]
  have := nablaBis_col_zero_subsingleton B m (op ⦋1⦌)
  exact pointed_map_of_subsingleton (((nablaBis B (m + 1)).obj (op ⦋1⦌)).map (SimplexCategory.σ (0 : Fin 1)).op) _

theorem face_two_aux (m : ℕ) (x : ((nablaBis B (m + 1)).obj (op ⦋1⦌)).obj (op ⦋2⦌)) :
    (((nablaBis B (m + 1)).obj (op ⦋1⦌)).map (SimplexCategory.δ (2 : Fin 3)).op).toFun
      ((((nablaBis B (m + 1)).map ((SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2)).op)).app
        (op ⦋2⦌)).toFun x) =
      (((nablaBis B (m + 1)).obj (op ⦋1⦌)).obj (op ⦋1⦌)).point := by
  rw [show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
      SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) by decide, op_comp, ← bis_h_comp]
  have h0 := nablaBis_zero_subsingleton B (m + 1) (op ⦋2⦌)
  rw [pointed_map_of_subsingleton (((nablaBis B (m + 1)).map (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋2⦌)) _]
  exact (((nablaBis B (m + 1)).obj (op ⦋1⦌)).map (SimplexCategory.δ (2 : Fin 3)).op).map_point

/-- **Every edge of `∇B(m + 2)` is filled.** -/
theorem edgesFilled_nablaLevel (m : ℕ) : EdgesFilled (PtSSet.toSSet.obj (B.nablaLevel (m + 2))) := by
  intro e
  let V := nablaBis B (m + 1)
  let e' : ((V.obj (op ⦋1⦌)).obj (op ⦋2⦌) : Type u) :=
    ((V.obj (op ⦋1⦌)).map (SimplexCategory.σ (1 : Fin 2)).op).toFun e
  let s : (B.nablaLevel (m + 2)).obj (op ⦋2⦌) :=
    ((V.map (SimplexCategory.σ (0 : Fin 2)).op).app (op ⦋2⦌)).toFun e'
  have hface : ∀ θ : ⦋1⦌ ⟶ ⦋2⦌, (PtSSet.toSSet.obj (B.nablaLevel (m + 2))).map θ.op s =
      ((V.obj (op ⦋1⦌)).map θ.op).toFun
        (((V.map ((θ ≫ SimplexCategory.σ (0 : Fin 2)).op)).app (op ⦋2⦌)).toFun e') := fun θ => by
    change ((B.nablaLevel (m + 1 + 1)).map θ.op).toFun s = _
    rw [diag_face]
    congr 1
    exact bis_h_comp B (m + 1) _ _ _ e'
  have hbase : ∀ θ : ⦋1⦌ ⟶ ⦋0⦌, ∀ a, (PtSSet.toSSet.obj (B.nablaLevel (m + 2))).map θ.op a =
      ((B.nablaLevel (m + 2)).obj (op ⦋1⦌)).point := fun θ a => by
    have := nablaLevel_zero_subsingleton B (m + 1)
    change ((B.nablaLevel (m + 2)).map θ.op).toFun a = _
    exact pointed_map_of_subsingleton _ a
  refine ⟨s, ?_, ⟨((B.nablaLevel (m + 2)).obj (op ⦋0⦌)).point, ?_⟩,
    ⟨((B.nablaLevel (m + 2)).obj (op ⦋0⦌)).point, ?_⟩⟩
  · rw [hface]
    exact face_one_aux B m e
  · rw [hface]
    exact (face_zero_aux B m e).trans (hbase (SimplexCategory.σ (0 : Fin 1)) _).symm
  · rw [hface]
    exact (face_two_aux B m e').trans (hbase (SimplexCategory.σ (0 : Fin 1)) _).symm

/-! ### Base points and the low homotopy groups -/

open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero in
/-- The base point of `|X|` is the realization of the base vertex. -/
theorem realBase_eq_simplex (X : PtSSet.{u}) (t₀ : stdSimplex ℝ (Fin 1)) :
    PtSSet.realBase X = simplex (K := PtSSet.toSSet.obj X) ((X.obj (op ⦋0⦌)).point : (PtSSet.toSSet.obj X) _⦋0⦌) t₀ := by
  let α : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  have h1 : stdSimplexHomeo 0 default = simplex α t₀ := by
    rw [simplex_stdSimplex]
    exact congrArg _ (Subsingleton.elim _ _)
  unfold PtSSet.realBase
  rw [h1, simplex_naturality]
  rfl

/-- **`π₁(|∇B(m + 2)|) = 0`** at the base point. -/
theorem subsingleton_pi1_nablaLevel (m : ℕ) :
    Subsingleton (HomotopyGroup (Fin 1) (SSet.toTop.obj (PtSSet.toSSet.obj (B.nablaLevel (m + 2))))
      (PtSSet.realBase (B.nablaLevel (m + 2)))) := by
  rw [realBase_eq_simplex _ default]
  exact subsingleton_pi1_of_filled _ default (edgesFilled_nablaLevel B m)

/-- **`|∇B(n + 1)|` is path connected.** -/
theorem pathConnectedSpace_nablaLevel (n : ℕ) :
    PathConnectedSpace (SSet.toTop.obj (PtSSet.toSSet.obj (B.nablaLevel (n + 1)))) := by
  have hv : ∀ p : SSet.toTop.obj (PtSSet.toSSet.obj (B.nablaLevel (n + 1))),
      Joined p (RealizationPiZero.vertex ((B.nablaLevel (n + 1)).obj (op ⦋0⦌)).point) := fun p => by
    obtain ⟨x, hx⟩ := RealizationPiZero.exists_joined_vertex p
    have := nablaLevel_zero_subsingleton B n
    rwa [Subsingleton.elim x ((B.nablaLevel (n + 1)).obj (op ⦋0⦌)).point] at hx
  refine ⟨⟨RealizationPiZero.vertex ((B.nablaLevel (n + 1)).obj (op ⦋0⦌)).point⟩, fun p q => ?_⟩
  exact (hv p).trans (hv q).symm

/-- **`π₀(|∇B(n + 1)|) = 0`.** -/
theorem subsingleton_pi0_nablaLevel (n : ℕ) (x : SSet.toTop.obj (PtSSet.toSSet.obj (B.nablaLevel (n + 1)))) :
    Subsingleton (HomotopyGroup (Fin 0) (SSet.toTop.obj (PtSSet.toSSet.obj (B.nablaLevel (n + 1)))) x) := by
  have := pathConnectedSpace_nablaLevel B n
  exact (HomotopyGroup.pi0EquivZerothHomotopy).injective.subsingleton

end StableAdams.ConnectiveComplexKTheory.GammaConnectivity
