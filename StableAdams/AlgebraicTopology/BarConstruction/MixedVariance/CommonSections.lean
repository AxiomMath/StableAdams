module

public import StableAdams.AlgebraicTopology.BarConstruction.MixedVariance.NaturalZigzag
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Strict common sections of the mixed zigzag

For every selected
`(s, t)` the inclusions of the discrete set `K(s, t)` into the ends of the zigzag
(`x ↦` the vertex `(s, t, x)` of `N Z(K)`, resp. `x ↦` the constant chain at `(s, t)` with
coefficient `x` in `𝖻(Sᵒᵖ × T, K)`) are linked by strict commuting common-section diagrams:

* `constLift X g : K(s, t) ⟶ X` (constant simplicial set) from `g : K(s, t) → X₀`;
* sections `σᵢ D s t : K(s, t) ⟶ nᵢ(D)` (`i = 1, …, 11`) with `σ₁` and `σ₁₁` the two
  inclusions, and all ten triangles commute strictly (`mixed_common_sections`);
* the sections are natural in `(S, T, K)` (`mixed_sections_natural`), so for a simplicial family
  of bifunctors `K_q` with fixed `S, T` they assemble into maps of bisimplicial sets
  (`secNat`) whose diagonals give the simplicial coefficient `q ↦ K_q(s, t)` and commute strictly
  with the diagonal zigzag (`mixed_family_sections`); the compatibility homotopies
  are therefore constant (strict equalities).
-/

open CategoryTheory Opposite Simplicial

universe w

namespace StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.MixedData

open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv.Bar StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.MixedZ StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.MixedBar
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.TwoSided StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.TwoSided StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.TwoSided
  StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.TwoSidedBar StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.OpNerveU

/-! ### Maps out of constant simplicial sets -/

section Const

variable {A A' : Type w}

lemma toZero_comp {n n' : SimplexCategory} (θ : n' ⟶ n) :
    θ ≫ SimplexCategory.const n ⦋0⦌ 0 = SimplexCategory.const n' ⦋0⦌ 0 := by
  ext a
  exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)

/-- The map `A ⟶ X` from the constant simplicial set on `A` given by `g : A → X₀`. -/
def constLift (X : SSet.{w}) (g : A → X _⦋0⦌) : (Functor.const SimplexCategoryᵒᵖ).obj A ⟶ X where
  app n := TypeCat.ofHom fun a => X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (g a)
  naturality n n' θ := by
    ext a
    change X.map (SimplexCategory.const n'.unop ⦋0⦌ 0).op (g a) =
      X.map θ (X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (g a))
    rw [← Functor.map_comp_apply]
    exact congrArg (fun m => X.map m (g a)) (Quiver.Hom.unop_inj (toZero_comp θ.unop).symm)

lemma constLift_comp {X Y : SSet.{w}} (g : A → X _⦋0⦌) (z : X ⟶ Y) :
    constLift X g ≫ z = constLift Y (fun a => z.app _ (g a)) := by
  ext n a
  exact NatTrans.naturality_apply z (SimplexCategory.const n.unop ⦋0⦌ 0).op (g a)

lemma constLift_eq {X Y : SSet.{w}} {g : A → X _⦋0⦌} {g' : A → Y _⦋0⦌} (z : X ⟶ Y)
    (h : ∀ a, z.app _ (g a) = g' a) : constLift X g ≫ z = constLift Y g' := by
  rw [constLift_comp]
  congr 1
  funext a
  exact h a

lemma const_comp_constLift {X : SSet.{w}} (h : A ⟶ A') (g : A' → X _⦋0⦌) :
    (Functor.const SimplexCategoryᵒᵖ).map h ≫ constLift X g =
      constLift X (fun a => g (h a)) := rfl

end Const

/-! ### The vertices of the common section -/

section Vertices

variable (D : MData.{w}) (s : D.S) (t : D.T) (x : D.K.obj (op s, t))

/-- The `H`-object `(s, x)` of `H_t`. -/
abbrev hObj : (Hfun D.K).obj t := op (((Kfl D.K).obj t).elementsMk (op s) x)
/-- The `E`-object `(s, x)` of `E_t`. -/
abbrev eObj : (Ecov D.K).obj t := ((Kfl D.K).obj t).elementsMk (op s) x
/-- The point of `*`. -/
abbrev ptObj : pt.{w} := ⟨PUnit.unit⟩

/-- A distinguished `0`-simplex of `Δ[0]`. -/
abbrev v₀ : Δ[0] _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)

/-- In `N Z(K)`: the vertex `(s, t, x)`. -/
def g₁ : (n₁.obj D) _⦋0⦌ := ComposableArrows.mk₀ (⟨s, t, x⟩ : ZObj D.K)
/-- In `N 𝒬(*, T, H)`. -/
def g₂ : (n₂.obj D) _⦋0⦌ :=
  ComposableArrows.mk₀ (⟨t, ptObj, hObj D s t x⟩ : Obj (constF (W := D.T) pt.{w}) (Hfun D.K))
/-- In `diag E(*, H)`. -/
def g₃ : (n₃.obj D) _⦋0⦌ :=
  (⟨ComposableArrows.mk₀ t, ComposableArrows.mk₀ ptObj, ComposableArrows.mk₀ (hObj D s t x)⟩ :
    E (constF (W := D.T) pt.{w}) (Hfun D.K) 0 0)
/-- In `𝖻(T, N H)`. -/
def g₄ : (n₄.obj D) _⦋0⦌ :=
  (⟨ComposableArrows.mk₀ t, ComposableArrows.mk₀ (hObj D s t x)⟩ :
    Σ σ : ComposableArrows D.T 0, ComposableArrows ((Hfun D.K).obj (σ.obj 0)) 0)
/-- In `𝖻(T, J H)`. -/
def g₅ : (n₅.obj D) _⦋0⦌ :=
  (⟨ComposableArrows.mk₀ t, (sec (hObj D s t x)).app (op ⦋0⦌) v₀⟩ :
    Σ σ : ComposableArrows D.T 0, (SkeletalCoendPresentation.IndexBarU.B (nerve ((Hfun D.K).obj (σ.obj 0)))) _⦋0⦌)
/-- In `𝖻(T, J E)`. -/
def g₆ : (n₆.obj D) _⦋0⦌ :=
  (⟨ComposableArrows.mk₀ t, (sec (eObj D s t x)).app (op ⦋0⦌) v₀⟩ :
    Σ σ : ComposableArrows D.T 0, (SkeletalCoendPresentation.IndexBarU.B (nerve ((Ecov D.K).obj (σ.obj 0)))) _⦋0⦌)
/-- In `𝖻(T, N E)`. -/
def g₇ : (n₇.obj D) _⦋0⦌ :=
  (⟨ComposableArrows.mk₀ t, ComposableArrows.mk₀ (eObj D s t x)⟩ :
    Σ σ : ComposableArrows D.T 0, ComposableArrows ((Ecov D.K).obj (σ.obj 0)) 0)
/-- In `diag E(*, E)`. -/
def g₈ : (n₈.obj D) _⦋0⦌ :=
  (⟨ComposableArrows.mk₀ t, ComposableArrows.mk₀ ptObj, ComposableArrows.mk₀ (eObj D s t x)⟩ :
    E (constF (W := D.T) pt.{w}) (Ecov D.K) 0 0)
/-- In `N 𝒬(*, T, E)`. -/
def g₉ : (n₉.obj D) _⦋0⦌ :=
  ComposableArrows.mk₀ (⟨t, ptObj, eObj D s t x⟩ : Obj (constF (W := D.T) pt.{w}) (Ecov D.K))
/-- In `N ∫_{Sᵒᵖ × T} K`. -/
def g₁₀ : (n₁₀.obj D) _⦋0⦌ := ComposableArrows.mk₀ (D.K.elementsMk (op s, t) x)
/-- In `𝖻(Sᵒᵖ × T, K)`: the constant chain at `(s, t)` with coefficient `x`. -/
def g₁₁ : (n₁₁.obj D) _⦋0⦌ :=
  (⟨ComposableArrows.mk₀ (op s, t), x⟩ :
    Σ σ : ComposableArrows (D.Sᵒᵖ × D.T) 0, D.K.obj (σ.obj 0))

end Vertices

/-! ### The vertex triangles -/

section Triangles

variable (D : MData.{w}) (s : D.S) (t : D.T) (x : D.K.obj (op s, t))

lemma tri₁ : (z₁.app D).app _ (g₁ D s t x) = g₂ D s t x := ComposableArrows.ext₀ rfl

lemma tri₂ : (z₂.app D).app _ (g₃ D s t x) = g₂ D s t x :=
  ComposableArrows.ext₀ (obj_ext' rfl HEq.rfl
    (heq_of_eq (G_id_obj (G := Hfun D.K) t (hObj D s t x))))

lemma tri₃ : (z₃.app D).app _ (g₃ D s t x) = g₄ D s t x := rfl

lemma tri₄ : (z₄.app D).app _ (g₅ D s t x) = g₄ D s t x :=
  Sigma.ext rfl (heq_of_eq (ComposableArrows.ext₀ rfl))

lemma tri₅ : (z₅.app D).app _ (g₆ D s t x) = g₅ D s t x :=
  Sigma.ext rfl (heq_of_eq (congrArg (fun φ => φ.app (op ⦋0⦌) v₀)
    (sec_revMap (eObj D s t x))))

lemma tri₆ : (z₆.app D).app _ (g₆ D s t x) = g₇ D s t x :=
  Sigma.ext rfl (heq_of_eq (ComposableArrows.ext₀ rfl))

lemma tri₇ : (z₇.app D).app _ (g₈ D s t x) = g₇ D s t x := rfl

lemma tri₈ : (z₈.app D).app _ (g₈ D s t x) = g₉ D s t x :=
  ComposableArrows.ext₀ (obj_ext' rfl HEq.rfl
    (heq_of_eq (G_id_obj (G := Ecov D.K) t (eObj D s t x))))

lemma tri₉ : (z₉.app D).app _ (g₁₀ D s t x) = g₉ D s t x := ComposableArrows.ext₀ rfl

lemma tri₁₀ : (z₁₀.app D).app _ (g₁₀ D s t x) = g₁₁ D s t x :=
  Sigma.ext (ComposableArrows.ext₀ rfl) HEq.rfl

end Triangles

/-! ### Naturality of the vertices -/

section NatVertices

variable {D D' : MData.{w}} (f : D ⟶ D') (s : D.S) (t : D.T) (x : D.K.obj (op s, t))

/-- The image data `(u s, v t, φ x)`. -/
abbrev fs : D'.S := (f : MData.Hom D D').u.obj s
/-- The image data `(u s, v t, φ x)`. -/
abbrev ft : D'.T := (f : MData.Hom D D').v.obj t
/-- The image data `(u s, v t, φ x)`. -/
abbrev fx : D'.K.obj (op (fs f s), ft f t) := (f : MData.Hom D D').φ.app (op s, t) x

lemma nat₁ : (n₁.map f).app _ (g₁ D s t x) = g₁ D' (fs f s) (ft f t) (fx f s t x) :=
  ComposableArrows.ext₀ rfl
lemma nat₂ : (n₂.map f).app _ (g₂ D s t x) = g₂ D' (fs f s) (ft f t) (fx f s t x) :=
  ComposableArrows.ext₀ rfl
lemma nat₃ : (n₃.map f).app _ (g₃ D s t x) = g₃ D' (fs f s) (ft f t) (fx f s t x) :=
  Sigma.ext (ComposableArrows.ext₀ rfl)
    (heq_of_eq (Prod.ext (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)))
lemma nat₄ : (n₄.map f).app _ (g₄ D s t x) = g₄ D' (fs f s) (ft f t) (fx f s t x) :=
  Sigma.ext (ComposableArrows.ext₀ rfl) (heq_of_eq (ComposableArrows.ext₀ rfl))
lemma nat₅ : (n₅.map f).app _ (g₅ D s t x) = g₅ D' (fs f s) (ft f t) (fx f s t x) :=
  Sigma.ext (ComposableArrows.ext₀ rfl)
    (heq_of_eq (Sigma.ext rfl (heq_of_eq (ComposableArrows.ext₀ rfl))))
lemma nat₆ : (n₆.map f).app _ (g₆ D s t x) = g₆ D' (fs f s) (ft f t) (fx f s t x) :=
  Sigma.ext (ComposableArrows.ext₀ rfl)
    (heq_of_eq (Sigma.ext rfl (heq_of_eq (ComposableArrows.ext₀ rfl))))
lemma nat₇ : (n₇.map f).app _ (g₇ D s t x) = g₇ D' (fs f s) (ft f t) (fx f s t x) :=
  Sigma.ext (ComposableArrows.ext₀ rfl) (heq_of_eq (ComposableArrows.ext₀ rfl))
lemma nat₈ : (n₈.map f).app _ (g₈ D s t x) = g₈ D' (fs f s) (ft f t) (fx f s t x) :=
  Sigma.ext (ComposableArrows.ext₀ rfl)
    (heq_of_eq (Prod.ext (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)))
lemma nat₉ : (n₉.map f).app _ (g₉ D s t x) = g₉ D' (fs f s) (ft f t) (fx f s t x) :=
  ComposableArrows.ext₀ rfl
lemma nat₁₀ : (n₁₀.map f).app _ (g₁₀ D s t x) = g₁₀ D' (fs f s) (ft f t) (fx f s t x) :=
  ComposableArrows.ext₀ rfl
lemma nat₁₁ : (n₁₁.map f).app _ (g₁₁ D s t x) = g₁₁ D' (fs f s) (ft f t) (fx f s t x) :=
  Sigma.ext (ComposableArrows.ext₀ rfl) HEq.rfl

end NatVertices

/-! ### The common sections -/

section Sections

variable (D : MData.{w}) (s : D.S) (t : D.T)

/-- The discrete set `K(s, t)` as a constant simplicial set. -/
abbrev cst : SSet.{w} := (Functor.const SimplexCategoryᵒᵖ).obj (D.K.obj (op s, t))

/-- `K(s, t) ⟶ N Z(K)`, the inclusion `x ↦ (s, t, x)`. -/
def σ₁ : cst D s t ⟶ n₁.obj D := constLift _ (g₁ D s t)
/-- `K(s, t) ⟶ N 𝒬(*, T, H)`. -/
def σ₂ : cst D s t ⟶ n₂.obj D := constLift _ (g₂ D s t)
/-- `K(s, t) ⟶ diag E(*, H)`. -/
def σ₃ : cst D s t ⟶ n₃.obj D := constLift _ (g₃ D s t)
/-- `K(s, t) ⟶ 𝖻(T, N H)`. -/
def σ₄ : cst D s t ⟶ n₄.obj D := constLift _ (g₄ D s t)
/-- `K(s, t) ⟶ 𝖻(T, J H)`. -/
def σ₅ : cst D s t ⟶ n₅.obj D := constLift _ (g₅ D s t)
/-- `K(s, t) ⟶ 𝖻(T, J E)`. -/
def σ₆ : cst D s t ⟶ n₆.obj D := constLift _ (g₆ D s t)
/-- `K(s, t) ⟶ 𝖻(T, N E)`. -/
def σ₇ : cst D s t ⟶ n₇.obj D := constLift _ (g₇ D s t)
/-- `K(s, t) ⟶ diag E(*, E)`. -/
def σ₈ : cst D s t ⟶ n₈.obj D := constLift _ (g₈ D s t)
/-- `K(s, t) ⟶ N 𝒬(*, T, E)`. -/
def σ₉ : cst D s t ⟶ n₉.obj D := constLift _ (g₉ D s t)
/-- `K(s, t) ⟶ N ∫_{Sᵒᵖ × T} K`. -/
def σ₁₀ : cst D s t ⟶ n₁₀.obj D := constLift _ (g₁₀ D s t)
/-- `K(s, t) ⟶ 𝖻(Sᵒᵖ × T, K)`, the inclusion `x ↦` (constant chain at `(s, t)`, `x`). -/
def σ₁₁ : cst D s t ⟶ n₁₁.obj D := constLift _ (g₁₁ D s t)

/-- The end sections are the two coefficient inclusions: in degree `n`, `σ₁` sends `x` to the
constant `n`-chain at `(s, t, x)` and `σ₁₁` sends `x` to the constant chain at `(s, t)` with
coefficient `x`. -/
lemma σ₁_app (n : SimplexCategoryᵒᵖ) (x : D.K.obj (op s, t)) :
    (σ₁ D s t).app n x =
      (nerve (ZObj D.K)).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
        (ComposableArrows.mk₀ (⟨s, t, x⟩ : ZObj D.K)) := rfl

lemma σ₁₁_app (n : SimplexCategoryᵒᵖ) (x : D.K.obj (op s, t)) :
    (σ₁₁ D s t).app n x = (n₁₁.obj D).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
      (g₁₁ D s t x) := rfl

/-- **Strict commuting common-section diagrams**: for every selected `(s, t)`, the sections
`σ₁, …, σ₁₁` of the nodes of the zigzag commute strictly with all ten maps, linking the
inclusion of `K(s, t)` into `N Z(K)` with its inclusion into `𝖻(Sᵒᵖ × T, K)`. -/
theorem mixed_common_sections :
    σ₁ D s t ≫ z₁.app D = σ₂ D s t ∧ σ₃ D s t ≫ z₂.app D = σ₂ D s t ∧
    σ₃ D s t ≫ z₃.app D = σ₄ D s t ∧ σ₅ D s t ≫ z₄.app D = σ₄ D s t ∧
    σ₆ D s t ≫ z₅.app D = σ₅ D s t ∧ σ₆ D s t ≫ z₆.app D = σ₇ D s t ∧
    σ₈ D s t ≫ z₇.app D = σ₇ D s t ∧ σ₈ D s t ≫ z₈.app D = σ₉ D s t ∧
    σ₁₀ D s t ≫ z₉.app D = σ₉ D s t ∧ σ₁₀ D s t ≫ z₁₀.app D = σ₁₁ D s t :=
  ⟨constLift_eq _ (tri₁ D s t), constLift_eq _ (tri₂ D s t), constLift_eq _ (tri₃ D s t),
    constLift_eq _ (tri₄ D s t), constLift_eq _ (tri₅ D s t), constLift_eq _ (tri₆ D s t),
    constLift_eq _ (tri₇ D s t), constLift_eq _ (tri₈ D s t), constLift_eq _ (tri₉ D s t),
    constLift_eq _ (tri₁₀ D s t)⟩

end Sections

/-! ### Naturality of the sections -/

section SecNat

variable {D D' : MData.{w}} (f : D ⟶ D') (s : D.S) (t : D.T)

/-- `φ_{s,t} : K(s, t) ⟶ K'(u s, v t)` on constant simplicial sets. -/
abbrev cstMap : cst D s t ⟶ cst D' (fs f s) (ft f t) :=
  (Functor.const SimplexCategoryᵒᵖ).map ((f : MData.Hom D D').φ.app (op s, t))

/-- **The sections are natural in `(S, T, K)`.** -/
theorem mixed_sections_natural :
    σ₁ D s t ≫ n₁.map f = cstMap f s t ≫ σ₁ D' _ _ ∧
    σ₂ D s t ≫ n₂.map f = cstMap f s t ≫ σ₂ D' _ _ ∧
    σ₃ D s t ≫ n₃.map f = cstMap f s t ≫ σ₃ D' _ _ ∧
    σ₄ D s t ≫ n₄.map f = cstMap f s t ≫ σ₄ D' _ _ ∧
    σ₅ D s t ≫ n₅.map f = cstMap f s t ≫ σ₅ D' _ _ ∧
    σ₆ D s t ≫ n₆.map f = cstMap f s t ≫ σ₆ D' _ _ ∧
    σ₇ D s t ≫ n₇.map f = cstMap f s t ≫ σ₇ D' _ _ ∧
    σ₈ D s t ≫ n₈.map f = cstMap f s t ≫ σ₈ D' _ _ ∧
    σ₉ D s t ≫ n₉.map f = cstMap f s t ≫ σ₉ D' _ _ ∧
    σ₁₀ D s t ≫ n₁₀.map f = cstMap f s t ≫ σ₁₀ D' _ _ ∧
    σ₁₁ D s t ≫ n₁₁.map f = cstMap f s t ≫ σ₁₁ D' _ _ :=
  ⟨constLift_eq _ (nat₁ f s t), constLift_eq _ (nat₂ f s t), constLift_eq _ (nat₃ f s t),
    constLift_eq _ (nat₄ f s t), constLift_eq _ (nat₅ f s t), constLift_eq _ (nat₆ f s t),
    constLift_eq _ (nat₇ f s t), constLift_eq _ (nat₈ f s t), constLift_eq _ (nat₉ f s t),
    constLift_eq _ (nat₁₀ f s t), constLift_eq _ (nat₁₁ f s t)⟩

end SecNat

end StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.MixedData
