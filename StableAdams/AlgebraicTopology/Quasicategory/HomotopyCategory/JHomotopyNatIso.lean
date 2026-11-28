module

public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.UnitEndomorphisms.SegalCoordinateTransport
public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.HomotopyCategory
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.LeftFibrationPrism
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `J`-homotopies give natural isomorphisms on `h₂`

For quasicategories `K, L` and an actual `J`-homotopy `A : K × J → L` from `a` to `b`
(`StableAdams.SectionedFibrationClassification.JHomotopy`), restricting along the edges `0 → 1` and `1 → 0` of `J = N𝒥` gives the
families `K × Δ[1] → L` of `family_square`, and the triangles `0 → 1 → 0`, `1 → 0 → 1` of `J`
show that their vertical edges are mutually inverse. Hence

* **`jIso A : hMap a ≅ hMap b`**, with components the classes of the actual edges `A(s₀ x, 0 → 1)`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.PicardFundamentalGroup

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat

/-! ### Simplices of `J` -/

/-- The object `i` of `𝒥`. -/
abbrev jo (i : Fin 2) : 𝒥.{u} := Codiscrete.mk (ULift.up i)

lemma J_ext {n : ℕ} (F G : J.{u} _⦋n⦌) (h : ∀ i, F.obj i = G.obj i) : F = G :=
  ComposableArrows.ext h (fun _ _ => rfl)

/-- The edge `i → j` of `J`. -/
def jE (i j : Fin 2) : J.{u} _⦋1⦌ := ComposableArrows.mk₁ (X₀ := jo i) (X₁ := jo j) ⟨⟩

/-- The triangle `i → j → k` of `J`. -/
def jT (i j k : Fin 2) : J.{u} _⦋2⦌ :=
  ComposableArrows.mk₂ (X₀ := jo i) (X₁ := jo j) (X₂ := jo k) ⟨⟩ ⟨⟩

lemma jE_δ1 (i j : Fin 2) : J.{u}.δ 1 (jE i j) = jVertex i :=
  J_ext _ _ fun k => by fin_cases k; rfl

lemma jE_δ0 (i j : Fin 2) : J.{u}.δ 0 (jE i j) = jVertex j :=
  J_ext _ _ fun k => by fin_cases k; rfl

lemma jE_σ (i : Fin 2) : J.{u}.σ 0 (jVertex i) = jE i i :=
  J_ext _ _ fun k => by fin_cases k <;> rfl

lemma jT_δ0 (i j k : Fin 2) : J.{u}.δ 0 (jT i j k) = jE j k :=
  J_ext _ _ fun l => by fin_cases l <;> rfl

lemma jT_δ1 (i j k : Fin 2) : J.{u}.δ 1 (jT i j k) = jE i k :=
  J_ext _ _ fun l => by fin_cases l <;> rfl

lemma jT_δ2 (i j k : Fin 2) : J.{u}.δ 2 (jT i j k) = jE i j :=
  J_ext _ _ fun l => by fin_cases l <;> rfl

/-! ### Degenerate simplices of `K` -/

lemma face_σ0_one' {S : SSet.{u}} (v : S _⦋0⦌) : S.δ 1 (S.σ 0 v) = v := by
  change S.map _ (S.map _ v) = v
  rw [mm, show SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 _ by
    ext j : 3; fin_cases j; rfl, op_id, Functor.map_id_apply]

/-- The totally degenerate `2`-simplex on a vertex. -/
abbrev deg2 {S : SSet.{u}} (v : S _⦋0⦌) : S _⦋2⦌ := S.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op v

lemma deg2_face {S : SSet.{u}} (v : S _⦋0⦌) (k : Fin 3) : S.δ k (deg2 v) = S.σ 0 v := by
  change S.map _ (S.map _ v) = S.map _ v
  rw [mm]
  exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => S.map φ.op v) (by ext j : 3; exact Subsingleton.elim _ _)

/-! ### The natural isomorphism of a `J`-homotopy -/

section JIso

variable {K L : SSet.{u}} [K.Quasicategory] [L.Quasicategory] {a b : K ⟶ L} (A : JHomotopy a b)

lemma ye_ι₁ {X : SSet.{u}} (j : X _⦋1⦌) : (SSet.yonedaEquiv.symm j).app _ ι₁ = j :=
  Equiv.apply_symm_apply SSet.yonedaEquiv j

omit [K.Quasicategory] in
lemma yeJ_vtx (j : J.{u} _⦋1⦌) (t : Fin 2) :
    SSet.const (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ t))) ≫
      (SSet.yonedaEquiv.symm j : (Δ[1] : SSet.{u}) ⟶ J) =
      (SSet.const (J.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ t).op j) : K ⟶ J) := by
  rw [SSet.const_comp]
  congr 1

/-- A pair simplex of `K × J`. -/
abbrev prJ {n : ℕ} (x : K _⦋n⦌) (j : J.{u} _⦋n⦌) : (K ⊗ J.{u} : SSet.{u}) _⦋n⦌ := (x, j)

omit [K.Quasicategory] [L.Quasicategory] in
lemma H_face {n : ℕ} (w : (K ⊗ J.{u} : SSet.{u}) _⦋n + 1⦌) (k : Fin (n + 2)) :
    L.δ k (A.H.app _ w) = A.H.app _ ((K ⊗ J.{u} : SSet.{u}).δ k w) :=
  (NatTrans.naturality_apply A.H (SimplexCategory.δ k).op w).symm

omit [K.Quasicategory] [L.Quasicategory] in
lemma H_degen {n : ℕ} (w : (K ⊗ J.{u} : SSet.{u}) _⦋n⦌) (k : Fin (n + 1)) :
    L.σ k (A.H.app _ w) = A.H.app _ ((K ⊗ J.{u} : SSet.{u}).σ k w) :=
  (NatTrans.naturality_apply A.H (SimplexCategory.σ k).op w).symm

omit [K.Quasicategory] in
lemma face_prJ {n : ℕ} (x : K _⦋n + 1⦌) (j : J.{u} _⦋n + 1⦌) (k : Fin (n + 2)) :
    (K ⊗ J.{u} : SSet.{u}).δ k (prJ x j) = prJ (K.δ k x) (J.δ k j) := rfl

omit [K.Quasicategory] in
lemma degen_prJ {n : ℕ} (x : K _⦋n⦌) (j : J.{u} _⦋n⦌) (k : Fin (n + 1)) :
    (K ⊗ J.{u} : SSet.{u}).σ k (prJ x j) = prJ (K.σ k x) (J.σ k j) := rfl

/-- The `Δ[1]`-family of `A` along the edge `i → j` of `J`. -/
def jFam (i j : Fin 2) : K ⊗ Δ[1] ⟶ L := (K ◁ (SSet.yonedaEquiv.symm (jE i j) : (Δ[1] : SSet.{u}) ⟶ J)) ≫ A.H

omit [K.Quasicategory] [L.Quasicategory] in
lemma jFam_end (i j : Fin 2) (t : Fin 2) :
    CoCart.vI K t ≫ jFam A i j =
      CartesianMonoidalCategory.lift (𝟙 K) (SSet.const (J.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ t).op (jE i j))) ≫ A.H := by
  unfold jFam
  rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, yeJ_vtx]

omit [K.Quasicategory] [L.Quasicategory] in
lemma jFam_zero (i j : Fin 2) :
    CoCart.vI K 0 ≫ jFam A i j = CartesianMonoidalCategory.lift (𝟙 K) (SSet.const (jVertex i)) ≫ A.H := by
  rw [jFam_end, c01δ1]
  exact congrArg (fun v => CartesianMonoidalCategory.lift (𝟙 K) (SSet.const v) ≫ A.H) (jE_δ1 i j)

omit [K.Quasicategory] [L.Quasicategory] in
lemma jFam_one (i j : Fin 2) :
    CoCart.vI K 1 ≫ jFam A i j = CartesianMonoidalCategory.lift (𝟙 K) (SSet.const (jVertex j)) ≫ A.H := by
  rw [jFam_end, c01δ0]
  exact congrArg (fun v => CartesianMonoidalCategory.lift (𝟙 K) (SSet.const v) ≫ A.H) (jE_δ0 i j)

omit [K.Quasicategory] [L.Quasicategory] in
lemma fwd_zero : CoCart.vI K 0 ≫ jFam A 0 1 = a := (jFam_zero A 0 1).trans A.h₀
omit [K.Quasicategory] [L.Quasicategory] in
lemma fwd_one : CoCart.vI K 1 ≫ jFam A 0 1 = b := (jFam_one A 0 1).trans A.h₁
omit [K.Quasicategory] [L.Quasicategory] in
lemma bwd_zero : CoCart.vI K 0 ≫ jFam A 1 0 = b := (jFam_zero A 1 0).trans A.h₁
omit [K.Quasicategory] [L.Quasicategory] in
lemma bwd_one : CoCart.vI K 1 ≫ jFam A 1 0 = a := (jFam_one A 1 0).trans A.h₀

omit [K.Quasicategory] [L.Quasicategory] in
lemma vEdge_jFam (i j : Fin 2) (x : K _⦋0⦌) :
    vEdge (jFam A i j) x = A.H.app _ (prJ (K.σ 0 x) (jE i j)) := by
  unfold vEdge jFam
  change A.H.app _ (prJ (K.σ 0 x) ((SSet.yonedaEquiv.symm (jE i j)).app _ ι₁)) = _
  rw [ye_ι₁]

/-- The forward edge `A(s₀ x, 0 → 1) : a x → b x`. -/
abbrev fwdE (x : K _⦋0⦌) : L.Edge (a.app _ x) (b.app _ x) :=
  vEdgeE (jFam A 0 1) a b (fwd_zero A) (fwd_one A) x

/-- The backward edge `A(s₀ x, 1 → 0) : b x → a x`. -/
abbrev bwdE (x : K _⦋0⦌) : L.Edge (b.app _ x) (a.app _ x) :=
  vEdgeE (jFam A 1 0) b a (bwd_zero A) (bwd_one A) x

omit [K.Quasicategory] [L.Quasicategory] in
lemma H_vtx (i j : Fin 2) (x : K _⦋0⦌) :
    A.H.app _ (prJ x (jVertex i)) = L.δ 1 (vEdge (jFam A i j) x) := by
  rw [vEdge_jFam, H_face, face_prJ, face_σ0_one', jE_δ1]

omit [K.Quasicategory] in
/-- The triangle `A(s₀s₀ x, i → j → i)` gives `cls(i → j) ≫ cls(j → i) = 𝟙`. -/
lemma jTri (i j : Fin 2) (x : K _⦋0⦌) {v w : L _⦋0⦌} (e : L.Edge v w) (e' : L.Edge w v)
    (he : e.edge = vEdge (jFam A i j) x) (he' : e'.edge = vEdge (jFam A j i) x) :
    cls e ≫ cls e' = 𝟙 _ := by
  have hv : v = A.H.app _ (prJ x (jVertex i)) := by
    rw [H_vtx A i j, ← he, e.src_eq]
  have t2 : L.δ 2 (A.H.app _ (prJ (deg2 x) (jT i j i))) = e.edge := by
    rw [he, vEdge_jFam, H_face, face_prJ, deg2_face, jT_δ2]
  have t0 : L.δ 0 (A.H.app _ (prJ (deg2 x) (jT i j i))) = e'.edge := by
    rw [he', vEdge_jFam, H_face, face_prJ, deg2_face, jT_δ0]
  have t1 : L.δ 1 (A.H.app _ (prJ (deg2 x) (jT i j i))) = (SSet.Edge.id v).edge := by
    rw [SSet.Edge.id_edge, hv, H_face, face_prJ, deg2_face, jT_δ1, ← jE_σ, H_degen, degen_prJ]
  have := (tri_iff e e' (SSet.Edge.id v)).1 ⟨SSet.Edge.CompStruct.mk _ t2 t0 t1⟩
  rwa [cls_id] at this

/-- **The natural isomorphism of a `J`-homotopy**, `hMap a ≅ hMap b`, with components the classes
of the actual edges `A(s₀ x, 0 → 1)`. -/
def jIso : hMap a ≅ hMap b :=
  NatIso.ofComponents
    (fun X => {
      hom := cls (fwdE A X.pt)
      inv := cls (bwdE A X.pt)
      hom_inv_id := jTri A 0 1 X.pt _ _ rfl rfl
      inv_hom_id := jTri A 1 0 X.pt _ _ rfl rfl })
    (fun {X Y} φ => by
      obtain ⟨f, rfl⟩ := cls_surjective (x := X.pt) (y := Y.pt) φ
      exact family_square (jFam A 0 1) a b (fwd_zero A) (fwd_one A) f)

lemma jIso_hom_app (x : K _⦋0⦌) :
    (jIso A).hom.app (Truncated.HomotopyCategory₂.mk x) = cls (fwdE A x) := rfl

end JIso

end StableAdams.PicardFundamentalGroup
