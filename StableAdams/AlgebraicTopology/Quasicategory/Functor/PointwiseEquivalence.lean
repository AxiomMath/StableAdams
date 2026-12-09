module

public import StableAdams.AlgebraicTopology.Quasicategory.Functor.PathEvaluation
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.StdSimplex
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.PathFactorizationProperties
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.TrivialPathFactorization
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pointwise equivalences in functor powers

For a quasicategory `E` and any simplicial set `K`, an edge `α : K × Δ[1] → E` of `E^K` is an
equivalence iff each evaluation `α_k` is. Converse: `α` is a family `a : K → EqArr(E)`; since
`e₀ : EqArr(E) → E` lifts against monos, there is a `J`-homotopy `H` over `E` from the constant identity
family to `a`; in `E^K`, the square `Δ[1] × Δ[1] → E^K`, `(s, t) ↦ H(−, s)(t)`, has degenerate bottom and
left edges, top edge the image of the edge of `J` (an equivalence) and right edge `α`; edge
two-out-of-three on its two triangles makes `α` an equivalence. Consequently `(E^K)^≃` is the simplicial
subset of families whose vertical edges over every vertex of `K` are equivalences; it is Kan.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MorphismProperty

namespace StableAdams.SectionedFibrationClassification

universe u

namespace PW

open SSet FunComplex QCat EqArrPow

variable {K E : SSet.{u}} [E.Quasicategory]

/-- The family of arrows `K → E^{Δ[1]}` of an edge `α` of `E^K`. -/
noncomputable def aP (α : K ⊗ Δ[1] ⟶ E) : K ⟶ pathObj E := curryM ((β_ (Δ[1] : SSet.{u}) K).hom ≫ α)

omit [E.Quasicategory] in
lemma vertex_aP (α : K ⊗ Δ[1] ⟶ E) (v : K _⦋0⦌) :
    vertexEdgeSimplex ((aP α).app _ v) = (evalAt v).app _ α := by
  change SSet.yonedaEquiv (edgeSec ≫ ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm v) ≫ (β_ _ _).hom ≫ α) =
    SSet.yonedaEquiv (lift (RelNerve.toPt _ ≫ SSet.yonedaEquiv.symm v) (𝟙 _) ≫ α)
  congr 1

lemma aP_mem (α : K ⊗ Δ[1] ⟶ E) (h : ∀ v : K _⦋0⦌, IsEquivEdge (SSet.Edge.mk' ((evalAt v).app _ α)))
    {U : SimplexCategoryᵒᵖ} (x : K.obj U) : (aP α).app U x ∈ (EqArr (X := E)).obj U := by
  intro k
  change IsEquivEdge (SSet.Edge.mk' (vertexEdgeSimplex ((pathObj E).map _ ((aP α).app U x))))
  rw [← NatTrans.naturality_apply, vertex_aP]
  exact h _

/-- The family as a map into `EqArr(E)`. -/
noncomputable def aQ (α : K ⊗ Δ[1] ⟶ E) (h : ∀ v : K _⦋0⦌, IsEquivEdge (SSet.Edge.mk' ((evalAt v).app _ α))) :
    K ⟶ (EqArr (X := E) : SSet.{u}) :=
  Subcomplex.lift (aP α) (by rintro U _ ⟨x, rfl⟩; exact aP_mem α h x)

/-- The constant-path section `E → EqArr(E)`. -/
noncomputable def cst : E ⟶ (EqArr (X := E) : SSet.{u}) :=
  Subcomplex.lift (curryM (snd (Δ[1] : SSet.{u}) E)) (by
    rintro U _ ⟨x, rfl⟩
    have : (curryM (snd (Δ[1] : SSet.{u}) E)).app U x = constPath x :=
      congrArg (fun F => F x) (congrFun (constPath_curry (E := E)) U)
    rw [this]
    exact constPath_mem x)

lemma cst_ι : cst (E := E) ≫ (EqArr (X := E)).ι = curryM (snd (Δ[1] : SSet.{u}) E) := rfl

lemma cst_eval (i : Fin 2) : cst (E := E) ≫ eqArrEval i = 𝟙 E := by
  ext U x
  change (eval E i).app U ((curryM (snd (Δ[1] : SSet.{u}) E)).app U x) = x
  rw [show (curryM (snd (Δ[1] : SSet.{u}) E)).app U x = constPath x from
    congrArg (fun F => F x) (congrFun (constPath_curry (E := E)) U)]
  exact eval_constPath i x

/-- The two triangles of `Δ[1] × Δ[1]`. -/
noncomputable def T₁ : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (SSet.stdSimplex.map τ011) (SSet.stdSimplex.map τ001)
noncomputable def T₂ : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (SSet.stdSimplex.map τ001) (SSet.stdSimplex.map τ011)

/-- The endpoint vertex maps `Δ[n] → Δ[1]`. -/
abbrev cv (n : ℕ) (i : Fin 2) : (Δ[n] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm i : (Δ[1] : SSet.{u}) _⦋0⦌)

lemma map_eq_of_vertices {f g : (Δ[1] : SSet.{u}) ⟶ Δ[1]}
    (h : ∀ j : Fin 2, (stdSimplex.objEquiv (f.app (op ⦋0⦌) (stdSimplex.const 1 j (op ⦋0⦌)))).toOrderHom 0 =
      (stdSimplex.objEquiv (g.app (op ⦋0⦌) (stdSimplex.const 1 j (op ⦋0⦌)))).toOrderHom 0) : f = g := by
  apply FFB.ext_vertices
  intro x
  have hx : x = stdSimplex.const 1 ((stdSimplex.objEquiv x).toOrderHom 0) _ := FFB.vertex_ext rfl
  rw [hx]
  exact FFB.vertex_ext (h _)

lemma T₁_δ₂ : SSet.stdSimplex.δ 2 ≫ T₁.{u} = lift (𝟙 _) (cv 1 0) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, T₁, lift_fst, lift_fst]
    apply map_eq_of_vertices; intro j; fin_cases j <;> rfl
  · rw [Category.assoc, T₁, lift_snd, lift_snd]
    apply map_eq_of_vertices; intro j; fin_cases j <;> rfl

lemma T₁_δ₀ : SSet.stdSimplex.δ 0 ≫ T₁.{u} = lift (cv 1 1) (𝟙 _) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, T₁, lift_fst, lift_fst]
    apply map_eq_of_vertices; intro j; fin_cases j <;> rfl
  · rw [Category.assoc, T₁, lift_snd, lift_snd]
    apply map_eq_of_vertices; intro j; fin_cases j <;> rfl

lemma T₁_δ₁ : SSet.stdSimplex.δ 1 ≫ T₁.{u} = lift (𝟙 _) (𝟙 _) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, T₁, lift_fst, lift_fst]
    apply map_eq_of_vertices; intro j; fin_cases j <;> rfl
  · rw [Category.assoc, T₁, lift_snd, lift_snd]
    apply map_eq_of_vertices; intro j; fin_cases j <;> rfl

lemma T₂_δ₂ : SSet.stdSimplex.δ 2 ≫ T₂.{u} = lift (cv 1 0) (𝟙 _) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, T₂, lift_fst, lift_fst]
    apply map_eq_of_vertices; intro j; fin_cases j <;> rfl
  · rw [Category.assoc, T₂, lift_snd, lift_snd]
    apply map_eq_of_vertices; intro j; fin_cases j <;> rfl

lemma T₂_δ₀ : SSet.stdSimplex.δ 0 ≫ T₂.{u} = lift (𝟙 _) (cv 1 1) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, T₂, lift_fst, lift_fst]
    apply map_eq_of_vertices; intro j; fin_cases j <;> rfl
  · rw [Category.assoc, T₂, lift_snd, lift_snd]
    apply map_eq_of_vertices; intro j; fin_cases j <;> rfl

lemma T₂_δ₁ : SSet.stdSimplex.δ 1 ≫ T₂.{u} = lift (𝟙 _) (𝟙 _) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, T₂, lift_fst, lift_fst]
    apply map_eq_of_vertices; intro j; fin_cases j <;> rfl
  · rw [Category.assoc, T₂, lift_snd, lift_snd]
    apply map_eq_of_vertices; intro j; fin_cases j <;> rfl

lemma face_yoneda {X : SSet.{u}} (i : Fin 3) (g : (Δ[2] : SSet.{u}) ⟶ X) :
    X.δ i (SSet.yonedaEquiv g) = SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ g) :=
  SSet.yonedaEquiv_naturality (SimplexCategory.δ i) g

/-- **Converse of the pointwise criterion.** -/
theorem isEquivEdge_of_pointwise (α : K ⊗ Δ[1] ⟶ E)
    (h : ∀ v : K _⦋0⦌, IsEquivEdge (SSet.Edge.mk' ((evalAt v).app _ α))) :
    IsEquivEdge (SSet.Edge.mk' (X := Fun K E) α) := by
  let a := aQ α h
  let f₀ := a ≫ eqArrEval (X := E) 0
  obtain ⟨H, hH⟩ := PfProps.jHomotopy_lift (eqArrEval (X := E) 0) (eval_rlp_monomorphisms E 0) (f₀ ≫ cst) a
    (by rw [Category.assoc, cst_eval, Category.comp_id])
  let Q : K ⊗ Δ[1] ⟶ pathObj E := (K ◁ Core.ΔJ) ≫ H.H ≫ (EqArr (X := E)).ι
  let G : K ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ E := (α_ K Δ[1] Δ[1]).inv ≫ (Q ▷ Δ[1]) ≫ evM E
  let S := curryM G
  have Gε : ∀ ε₁ ε₂ : (Δ[1] : SSet.{u}) ⟶ Δ[1], (K ◁ lift ε₁ ε₂) ≫ G =
      lift (lift (fst _ _) (snd _ _ ≫ ε₁) ≫ Q) (snd _ _ ≫ ε₂) ≫ evM E := by
    intro ε₁ ε₂
    change (K ◁ lift ε₁ ε₂) ≫ (α_ K Δ[1] Δ[1]).inv ≫ (Q ▷ Δ[1]) ≫ evM E = _
    rw [← Category.assoc, ← Category.assoc]
    congr 1
  have hJv : ∀ i : Fin 2, lift (𝟙 K) (SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm i : (Δ[1] : SSet.{u}) _⦋0⦌)) ≫ (K ◁ Core.ΔJ) = lift (𝟙 K) (SSet.const (jVertex i)) := by
    intro i
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerLeft_fst, lift_fst, lift_fst]
    · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, lift_snd, lift_snd, PfProps.ΔJ_vertex]
  have hQ₀ : lift (𝟙 K) (SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌)) ≫ Q = f₀ ≫ curryM (snd (Δ[1] : SSet.{u}) E) := by
    change lift (𝟙 K) (SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌)) ≫ (K ◁ Core.ΔJ) ≫ H.H ≫ (EqArr (X := E)).ι = _
    rw [← Category.assoc, hJv, ← Category.assoc, H.h₀, Category.assoc, cst_ι]
  have hQ₁ : lift (𝟙 K) (SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌)) ≫ Q = aP α := by
    change lift (𝟙 K) (SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌)) ≫ (K ◁ Core.ΔJ) ≫ H.H ≫ (EqArr (X := E)).ι = _
    rw [← Category.assoc, hJv, ← Category.assoc, H.h₁]
    rfl
  have hlc : ∀ i : Fin 2, lift (fst K (Δ[1] : SSet.{u})) (snd _ _ ≫ cv 1 i) = fst _ _ ≫ lift (𝟙 K) (SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm i : (Δ[1] : SSet.{u}) _⦋0⦌)) := by
    intro i
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [lift_snd, Category.assoc, lift_snd, comp_const, comp_const]
  -- the four edges
  have eR : (K ◁ lift (cv 1 1) (𝟙 _)) ≫ G = α := by
    rw [Gε, hlc, Category.assoc, hQ₁, Category.comp_id, aP, evM_curryM, ← Category.assoc,
      show lift (snd K (Δ[1] : SSet.{u})) (fst _ _) ≫ (β_ (Δ[1] : SSet.{u}) K).hom = 𝟙 _ from by
        apply CartesianMonoidalCategory.hom_ext <;> simp, Category.id_comp]
  have eL : (K ◁ lift (cv 1 0) (𝟙 _)) ≫ G = fst _ _ ≫ f₀ := by
    rw [Gε, hlc, Category.assoc, hQ₀, Category.comp_id, ← Category.assoc, evM_curryM, lift_snd]
  have eB : (K ◁ lift (𝟙 _) (cv 1 0)) ≫ G = fst _ _ ≫ f₀ := by
    rw [Gε, Category.comp_id, comp_const, show lift (fst K (Δ[1] : SSet.{u})) (snd _ _) = 𝟙 _ from by
      apply CartesianMonoidalCategory.hom_ext <;> simp, Category.id_comp, evM_const]
    change (K ◁ Core.ΔJ) ≫ H.H ≫ eqArrEval 0 = _
    rw [hH, ← Category.assoc, whiskerLeft_fst, Category.assoc, Category.assoc, cst_eval, Category.comp_id]
  have eT : (K ◁ lift (𝟙 _) (cv 1 1)) ≫ G = (K ◁ Core.ΔJ) ≫ H.H ≫ eqArrEval 1 := by
    rw [Gε, Category.comp_id, comp_const, show lift (fst K (Δ[1] : SSet.{u})) (snd _ _) = 𝟙 _ from by
      apply CartesianMonoidalCategory.hom_ext <;> simp, Category.id_comp, evM_const]
    rfl
  -- equivalences of the edges
  have hE : ∀ ε : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1], SSet.yonedaEquiv (ε ≫ S) = (K ◁ ε) ≫ G :=
    fun ε => curryM_edge G ε
  have iL : IsEquivEdge (SSet.Edge.mk' (X := Fun K E) ((K ◁ lift (cv 1 0) (𝟙 _)) ≫ G)) := by
    rw [eL]; exact degen_edge_fun f₀
  have iB : IsEquivEdge (SSet.Edge.mk' (X := Fun K E) ((K ◁ lift (𝟙 _) (cv 1 0)) ≫ G)) := by
    rw [eB]; exact degen_edge_fun f₀
  have iT : IsEquivEdge (SSet.Edge.mk' (X := Fun K E) ((K ◁ lift (𝟙 _) (cv 1 1)) ≫ G)) := by
    rw [eT, ← curryM_edge]
    exact (isEquivEdge_congr ((SSet.Edge.mk' (SSet.yonedaEquiv Core.ΔJ.{u})).map (curryM (H.H ≫ eqArrEval 1)))
      (SSet.Edge.mk' (SSet.yonedaEquiv (Core.ΔJ.{u} ≫ curryM (H.H ≫ eqArrEval 1))))
      (by exact (SSet.yonedaEquiv_comp Core.ΔJ.{u} (curryM (H.H ≫ eqArrEval 1))).symm)).1
      (isEquivEdge_map _ isEquivEdge_ΔJ)
  -- the two triangles
  let s₁ := SSet.yonedaEquiv (T₁.{u} ≫ S)
  let s₂ := SSet.yonedaEquiv (T₂.{u} ≫ S)
  have f₁₂ : (Fun K E).δ 2 s₁ = (K ◁ lift (𝟙 _) (cv 1 0)) ≫ G := by
    rw [face_yoneda, ← Category.assoc, T₁_δ₂, hE]
  have f₁₀ : (Fun K E).δ 0 s₁ = (K ◁ lift (cv 1 1) (𝟙 _)) ≫ G := by
    rw [face_yoneda, ← Category.assoc, T₁_δ₀, hE]
  have f₁₁ : (Fun K E).δ 1 s₁ = (K ◁ lift (𝟙 _) (𝟙 _)) ≫ G := by
    rw [face_yoneda, ← Category.assoc, T₁_δ₁, hE]
  have f₂₂ : (Fun K E).δ 2 s₂ = (K ◁ lift (cv 1 0) (𝟙 _)) ≫ G := by
    rw [face_yoneda, ← Category.assoc, T₂_δ₂, hE]
  have f₂₀ : (Fun K E).δ 0 s₂ = (K ◁ lift (𝟙 _) (cv 1 1)) ≫ G := by
    rw [face_yoneda, ← Category.assoc, T₂_δ₀, hE]
  have f₂₁ : (Fun K E).δ 1 s₂ = (K ◁ lift (𝟙 _) (𝟙 _)) ≫ G := by
    rw [face_yoneda, ← Category.assoc, T₂_δ₁, hE]
  have iD : IsEquivEdge (SSet.Edge.mk' (X := Fun K E) ((K ◁ lift (𝟙 _) (𝟙 _)) ≫ G)) := by
    have := (Core.edges_two_of_three s₂).1 (by rw [f₂₂]; exact iL) (by rw [f₂₀]; exact iT)
    rwa [f₂₁] at this
  have := (Core.edges_two_of_three s₁).2.1 (by rw [f₁₂]; exact iB) (by rw [f₁₁]; exact iD)
  rw [f₁₀, eR] at this
  exact this

/-- **Pointwise equivalences in functor powers.** -/
theorem isEquivEdge_fun_iff (α : (Fun K E) _⦋1⦌) :
    IsEquivEdge (SSet.Edge.mk' α) ↔ ∀ v : K _⦋0⦌, IsEquivEdge (SSet.Edge.mk' ((evalAt v).app _ α)) :=
  ⟨fun hα v => (isEquivEdge_congr ((SSet.Edge.mk' α).map (evalAt v)) (SSet.Edge.mk' ((evalAt v).app _ α)) rfl).1
      (isEquivEdge_map _ hα),
    isEquivEdge_of_pointwise α⟩

end PW

end StableAdams.SectionedFibrationClassification
