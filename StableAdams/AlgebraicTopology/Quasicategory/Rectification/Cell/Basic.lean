module

public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Simplices
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Counit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Free cells of comma rectification

For a simplex `σ = c : Δ[n] → N B` (a chain `c` in `B`) and a simplicial set `K → Δ[n]`, the free diagram cell
`F_{c(n)} K → L_B K` sends `(γ : c(n) → b, θ)` to `(θ, γ ∘ c(θ(m) → n))`. If every simplex of `Δ[n]` outside a
subcomplex `K` contains the vertex `n` (the boundary; a left horn `Λ^i[n]`, `i < n`), the square
```
F_{c(n)} K  →  L_B K
     ↓            ↓
F_{c(n)} Δ[n] → L_B Δ[n]
```
is a pushout of diagrams: the missing simplices of `L_B Δ[n]` are exactly the pairs `(θ, β)` with `θ ∉ K`, all with
`θ(m) = n`, freely labelled by `β : c(n) → b`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CommaRect

open SSet

variable {B : Type u} [SmallCategory B] {n : ℕ} (c : ComposableArrows B n)

/-- The simplex `σ : Δ[n] → N B` of the chain `c`. -/
noncomputable abbrev sg : (Δ[n] : SSet.{u}) ⟶ nerve B := SSet.yonedaEquiv.symm c

/-- The arrow `c(θ(m)) → c(n)`. -/
abbrev βx {m : ℕ} (θ : (Δ[n] : SSet.{u}) _⦋m⦌) :
    c.obj ((stdSimplex.objEquiv θ).toOrderHom (Fin.last m)) ⟶ c.obj (Fin.last n) :=
  c.map (homOfLE (Fin.le_last _))

/-- `F_b` on maps of simplicial sets. -/
def FbMap (b : B) {K K' : SSet.{u}} (j : K ⟶ K') : Fb b K ⟶ Fb b K' where
  app c' := (Functor.const SimplexCategoryᵒᵖ).obj (b ⟶ c') ◁ j
  naturality _ _ _ := rfl

lemma FbMap_app_apply (b : B) {K K' : SSet.{u}} (j : K ⟶ K') {c' : B} {m : ℕ} (q : ((Fb b K).obj c') _⦋m⦌) :
    ((FbMap b j).app c').app _ q = (q.1, j.app _ q.2) := rfl

lemma Fb_map_apply (b : B) (K : SSet.{u}) {c' c'' : B} (g : c' ⟶ c'') {m : ℕ} (q : ((Fb b K).obj c') _⦋m⦌) :
    ((Fb b K).map g).app _ q = (q.1 ≫ g, q.2) := rfl

lemma map_homOfLE_eq_eqToHom {m : ℕ} (x : ComposableArrows B m) {a b : Fin (m + 1)} (h : a = b) :
    x.map (homOfLE h.le) = eqToHom (congrArg x.obj h) := by
  subst h
  rw [eqToHom_refl, show homOfLE (le_refl a) = 𝟙 a from rfl, x.map_id]

lemma eqToHom_map_map {a a' b : Fin (n + 1)} (h : c.obj a = c.obj a') (ha : a = a') (f : a' ⟶ b)
    (g : b ⟶ Fin.last n) (f' : a ⟶ Fin.last n) {Z : B} (γ : c.obj (Fin.last n) ⟶ Z) :
    eqToHom h ≫ c.map f ≫ c.map g ≫ γ = c.map f' ≫ γ := by
  subst ha
  simp only [eqToHom_refl, Category.id_comp]
  rw [← Category.assoc, ← c.map_comp]
  exact congrArg (fun k => c.map k ≫ γ) (Subsingleton.elim _ _)

/-! ### The free cells -/

section Cell

variable {X : SSet.{u}} (j : X ⟶ Δ[n])

/-- The value of the free cell on `(γ, x)`. -/
noncomputable abbrev cellFun {c' : B} {m : ℕ} (q : ((Fb (c.obj (Fin.last n)) X).obj c') _⦋m⦌) :
    (LB (j ≫ sg c) c') _⦋m⦌ :=
  ofPair (j ≫ sg c) q.2 (βx c (j.app _ q.2) ≫ q.1)

lemma cellFun_map {c' : B} {m m' : ℕ} (φ : ⦋m'⦌ ⟶ ⦋m⦌) (q : ((Fb (c.obj (Fin.last n)) X).obj c') _⦋m⦌) :
    (LB (j ≫ sg c) c').map φ.op (cellFun c j q) = cellFun c j (((Fb (c.obj (Fin.last n)) X).obj c').map φ.op q) := by
  rcases q with ⟨γ, x⟩
  rw [cellFun, map_ofPair]
  refine congrArg (ofPair (j ≫ sg c) _) ?_
  exact eqToHom_map_map c _ (congrArg (fun θ : (Δ[n] : SSet.{u}) _⦋m'⦌ =>
    (stdSimplex.objEquiv θ).toOrderHom (Fin.last m')) (NatTrans.naturality_apply j φ.op x)) _ _ _ γ

/-- **The free cell `F_{c(n)} X → L_B X`.** -/
noncomputable def cell : Fb (c.obj (Fin.last n)) X ⟶ LBFunctor (j ≫ sg c) where
  app c' :=
    { app := fun U => ↾fun q => cellFun c j (m := U.unop.len) q
      naturality := fun U V φ => ConcreteCategory.hom_ext _ _ fun q => by
        obtain ⟨⟨m⟩⟩ := U
        obtain ⟨⟨m'⟩⟩ := V
        exact (cellFun_map c j φ.unop q).symm }
  naturality c' c'' g := NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun q => by
    obtain ⟨⟨m⟩⟩ := U
    rcases q with ⟨γ, x⟩
    change cellFun c j (((Fb _ X).map g).app _ (γ, x)) = (LBmap (j ≫ sg c) g).app _ (cellFun c j (γ, x))
    rw [LBmap_ofPair]
    exact congrArg (ofPair (j ≫ sg c) x) (Category.assoc _ _ _).symm)

lemma cell_app_apply {c' : B} {m : ℕ} (q : ((Fb (c.obj (Fin.last n)) X).obj c') _⦋m⦌) :
    ((cell c j).app c').app _ q = ofPair (j ≫ sg c) q.2 (βx c (j.app _ q.2) ≫ q.1) := rfl

end Cell

/-- The value of the top free cell on `(γ, θ)`. -/
noncomputable abbrev cellΔFun {c' : B} {m : ℕ} (q : ((Fb (c.obj (Fin.last n)) Δ[n]).obj c') _⦋m⦌) :
    (LB (sg c) c') _⦋m⦌ :=
  ofPair (sg c) q.2 (βx c q.2 ≫ q.1)

/-- **The top free cell `F_{c(n)} Δ[n] → L_B Δ[n]_σ`.** -/
noncomputable def cellΔ : Fb (c.obj (Fin.last n)) Δ[n] ⟶ LBFunctor (sg c) where
  app c' :=
    { app := fun U => ↾fun q => cellΔFun c (m := U.unop.len) q
      naturality := fun U V φ => ConcreteCategory.hom_ext _ _ fun q => by
        obtain ⟨⟨m⟩⟩ := U
        obtain ⟨⟨m'⟩⟩ := V
        exact (cellFun_map c (𝟙 _) φ.unop q).symm }
  naturality c' c'' g := NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun q => by
    obtain ⟨⟨m⟩⟩ := U
    rcases q with ⟨γ, x⟩
    change cellΔFun c (((Fb _ _).map g).app _ (γ, x)) = (LBmap (sg c) g).app _ (cellΔFun c (γ, x))
    rw [LBmap_ofPair]
    exact congrArg (ofPair (sg c) x) (Category.assoc _ _ _).symm)

lemma cellΔ_app_apply {c' : B} {m : ℕ} (q : ((Fb (c.obj (Fin.last n)) Δ[n]).obj c') _⦋m⦌) :
    ((cellΔ c).app c').app _ q = ofPair (sg c) q.2 (βx c q.2 ≫ q.1) := rfl

end CommaRect

end StableAdams.SectionedFibrationClassification
