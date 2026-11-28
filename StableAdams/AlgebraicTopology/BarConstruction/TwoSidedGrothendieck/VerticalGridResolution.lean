module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.LiftGridBisimplicial
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The vertical grid nerve resolution

Let `π : Q ⥤ W` be an ordinary functor of categories small
in a common universe `w`, with
lift-grid bisimplicial set `D = OperadicCoendMonad.TwoSided.liftGridBisimplicial π`
(`D_{n,m} = N 𝓛_n(π)_m`, horizontal index `n`, vertical index `m`).

* `grid x`: a simplex `x ∈ D_{n,m}` as the commuting `(m+1) × (n+1)` grid
  `Fin (m+1) × Fin (n+1) ⥤ Q` (vertical, horizontal); `x` is determined by its grid
  (`ext_grid`) and every grid with vertical arrows over identities arises (`mkD`, `grid_mkD`).
* `rho : diag D ⟶ N Q`, selecting the diagonal vertices, and `sec : N Q ⟶ diag D`, repeating every
  row vertically, with `sec ≫ rho = 𝟙` (`sec_rho`).
* **`rho` and `sec` are weak equivalences** (`rho_weak`, `sec_weak`). For fixed `m` the section
  `N Q ⟶ D_{•,m}` is weak, by the retraction to the first row and an explicit simplicial homotopy
  between the identity and section after retraction (the composites of the first `j` vertical
  arrows); diagonal invariance then makes `sec` weak; two-out-of-three makes `rho` weak.

No assumption on the fibers of `π` is made; empty categories are allowed.
-/

open CategoryTheory Opposite

universe w

namespace StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.VGrid

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.TwoSided StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.TwoSided

/-! ### Faithful functors injective on objects detect equality of functors -/

lemma functor_eq_of_comp_eq {C D E : Type*} [Category C] [Category D] [Category E]
    (F : D ⥤ E) [F.Faithful] (hF : Function.Injective F.obj) {G G' : C ⥤ D}
    (h : G ⋙ F = G' ⋙ F) : G = G' := by
  refine CategoryTheory.Functor.ext (fun X => hF (Functor.congr_obj h X)) fun X Y f => ?_
  apply F.map_injective
  rw [F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h f

variable {W Q : Type w} [SmallCategory W] [SmallCategory Q] (π : Q ⥤ W)

/-! ### Lifts as chains in `Q` -/

section Lifts

variable {n : ℕ}

/-- Forgetting the lift condition. -/
def forget (c : ComposableArrows W n) : LiftObj π c ⥤ ComposableArrows Q n where
  obj X := X.1
  map α := α.1

instance (c : ComposableArrows W n) : (forget π c).Faithful where
  map_injective h := Subtype.ext h

lemma forget_injective (c : ComposableArrows W n) : Function.Injective (forget π c).obj :=
  fun _ _ h => Subtype.ext h

/-- The underlying chains of the whole lift grid category `𝓛_n(π)`. -/
def gall (n : ℕ) : liftGrid π n ⥤ ComposableArrows Q n := Sigma.desc fun c => forget π c

lemma gall_map_injective (n : ℕ) : ∀ {X Y : liftGrid π n} (f g : X ⟶ Y),
    (gall π n).map f = (gall π n).map g → f = g
  | _, _, Sigma.SigmaHom.mk _, Sigma.SigmaHom.mk _, h => congrArg Sigma.SigmaHom.mk (Subtype.ext h)

instance (n : ℕ) : (gall π n).Faithful where
  map_injective {_ _} f g h := gall_map_injective π n f g h

lemma gall_injective (n : ℕ) : Function.Injective (gall π n).obj := by
  rintro ⟨c, X⟩ ⟨c', X'⟩ h
  change X.1 = X'.1 at h
  have hc : c = c' := X.2.symm.trans ((congrArg (· ⋙ π) h).trans X'.2)
  subst hc
  exact congrArg (Sigma.mk c) (Subtype.ext h)

end Lifts

/-! ### Grids -/

section Grids

variable {n m : ℕ}

/-- **The grid of a simplex** `x ∈ D_{n,m}`: `(j, i) ↦ q_i^j`. -/
abbrev grid (x : ComposableArrows (liftGrid π n) m) : Fin (m + 1) × Fin (n + 1) ⥤ Q :=
  Functor.uncurry.obj (x ⋙ gall π n)

/-- A simplex is determined by its grid. -/
theorem ext_grid {x x' : ComposableArrows (liftGrid π n) m} (h : grid π x = grid π x') : x = x' :=
  functor_eq_of_comp_eq (gall π n) (gall_injective π n) (Functor.uncurry_obj_injective h)

/-- The base `n`-chain of a simplex. -/
abbrev base (x : ComposableArrows (liftGrid π n) m) : ComposableArrows W n := (x.obj 0).1

lemma comp_eq_snd_comp_iff_hom {c : ComposableArrows W n}
    {Γ : Fin (m + 1) × Fin (n + 1) ⥤ Q} (h : Γ ⋙ π = CategoryTheory.Prod.snd _ _ ⋙ c) {a b : Fin (m + 1) × Fin (n + 1)}
    (f : a ⟶ b) :
    π.map (Γ.map f) = eqToHom (Functor.congr_obj h a) ≫ c.map f.2 ≫
      eqToHom (Functor.congr_obj h b).symm :=
  Functor.congr_hom h f

lemma map_eq_of_chain {c' : ComposableArrows Q n} {c : ComposableArrows W n} (h : c' ⋙ π = c)
    {i i' : Fin (n + 1)} (g : i ⟶ i') :
    π.map (c'.map g) = eqToHom (Functor.congr_obj h i) ≫ c.map g ≫
      eqToHom (Functor.congr_obj h i').symm :=
  Functor.congr_hom h g

/-- Every grid of a lift chain has its vertical arrows over identities. -/
theorem grid_fiber_comp_π (c : ComposableArrows W n) (y : ComposableArrows (LiftObj π c) m) :
    Functor.uncurry.obj (y ⋙ forget π c) ⋙ π = CategoryTheory.Prod.snd _ _ ⋙ c := by
  refine CategoryTheory.Functor.ext (fun ji => Functor.congr_obj (y.obj ji.1).2 ji.2) ?_
  rintro ⟨j, i⟩ ⟨j', i'⟩ ⟨f, g⟩
  change π.map ((y.map f).1.app i ≫ (y.obj j').1.map g) = _
  rw [π.map_comp, (y.map f).2 i, map_eq_of_chain π (y.obj j').2 g]
  simp only [eqToHom_trans_assoc]
  rfl

/-- **Every simplex is a grid with vertical arrows over identities of its base chain.** -/
theorem grid_comp_π (x : ComposableArrows (liftGrid π n) m) :
    grid π x ⋙ π = CategoryTheory.Prod.snd _ _ ⋙ base π x := by
  have hx : SigmaChain.toFiber x ⋙ Sigma.incl (base π x) = x :=
    (SigmaChain.equiv m).left_inv x
  have e : grid π x = Functor.uncurry.obj (SigmaChain.toFiber x ⋙ forget π (base π x)) := by
    conv_lhs => rw [← hx]
    rfl
  rw [e]
  exact grid_fiber_comp_π π _ _

/-- The lift chain with a prescribed grid. -/
def liftOfGrid (c : ComposableArrows W n) (Γ : Fin (m + 1) × Fin (n + 1) ⥤ Q)
    (h : Γ ⋙ π = CategoryTheory.Prod.snd _ _ ⋙ c) : ComposableArrows (LiftObj π c) m where
  obj j := ⟨(Functor.curry.obj Γ).obj j, by
    refine CategoryTheory.Functor.ext (fun i => Functor.congr_obj h (j, i)) fun i i' g => ?_
    change π.map (Γ.map (CategoryTheory.Prod.mkHom (𝟙 j) g)) = _
    rw [comp_eq_snd_comp_iff_hom π h]⟩
  map f := ⟨(Functor.curry.obj Γ).map f, fun i => by
    change π.map (Γ.map (CategoryTheory.Prod.mkHom f (𝟙 i))) = _
    rw [comp_eq_snd_comp_iff_hom π h]
    simp⟩
  map_id j := Subtype.ext ((Functor.curry.obj Γ).map_id j)
  map_comp f g := Subtype.ext ((Functor.curry.obj Γ).map_comp f g)

/-- The simplex of `D_{n,m}` with a prescribed grid. -/
abbrev mkD (c : ComposableArrows W n) (Γ : Fin (m + 1) × Fin (n + 1) ⥤ Q)
    (h : Γ ⋙ π = CategoryTheory.Prod.snd _ _ ⋙ c) : ComposableArrows (liftGrid π n) m :=
  liftOfGrid π c Γ h ⋙ Sigma.incl c

theorem grid_mkD (c : ComposableArrows W n) (Γ : Fin (m + 1) × Fin (n + 1) ⥤ Q)
    (h : Γ ⋙ π = CategoryTheory.Prod.snd _ _ ⋙ c) : grid π (mkD π c Γ h) = Γ :=
  Functor.uncurry_obj_curry_obj Γ

theorem base_mkD (c : ComposableArrows W n) (Γ : Fin (m + 1) × Fin (n + 1) ⥤ Q)
    (h : Γ ⋙ π = CategoryTheory.Prod.snd _ _ ⋙ c) : base π (mkD π c Γ h) = c := rfl

end Grids

/-! ### The simplicial operators on grids -/

section Operators

/-- The monotone map `[n'] ⟶ [n]` as a functor of the indexing posets. -/
abbrev thF {n n' : ℕ} (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n) :
    Fin (n' + 1) ⥤ Fin (n + 1) := (SimplexCategory.toCat.map θ).toFunctor

/-- The restriction functors commute with the underlying chains. -/
theorem restrict_gall {n n' : ℕ} (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n) :
    liftGridRestrict π θ ⋙ gall π n' = gall π n ⋙ (Functor.whiskeringLeft _ _ Q).obj (thF θ) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  rintro ⟨c, X⟩ ⟨_, Y⟩ ⟨f⟩
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  erw [Category.id_comp, Category.comp_id]
  rfl

variable (n m : ℕ)

/-- The lift-grid bisimplicial set `D`. -/
abbrev D : SimplexCategoryᵒᵖ ⥤ SSet.{w} := liftGridBisimplicial π

lemma D_inner {m' : ℕ} (θ' : SimplexCategory.mk m ⟶ SimplexCategory.mk m')
    (x : ComposableArrows (liftGrid π n) m') :
    ((D π).obj (op (SimplexCategory.mk n))).map θ'.op x = thF θ' ⋙ x := rfl

lemma D_outer {n' : ℕ} (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)
    (x : ComposableArrows (liftGrid π n) m) :
    ((D π).map θ.op).app (op (SimplexCategory.mk m)) x = x ⋙ liftGridRestrict π θ := rfl

variable {n m}

theorem grid_inner {m' : ℕ} (θ' : SimplexCategory.mk m ⟶ SimplexCategory.mk m')
    (x : ComposableArrows (liftGrid π n) m') :
    grid π (thF θ' ⋙ x) = (thF θ').prod (𝟭 _) ⋙ grid π x := rfl

theorem grid_outer {n' : ℕ} (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)
    (x : ComposableArrows (liftGrid π n) m) :
    grid π (x ⋙ liftGridRestrict π θ) = (𝟭 _).prod (thF θ) ⋙ grid π x := by
  change Functor.uncurry.obj (x ⋙ (liftGridRestrict π θ ⋙ gall π n')) = _
  rw [restrict_gall]
  rfl

/-- The vertically constant simplex on a chain `y` of `Q` (every row repeated). -/
abbrev constD (y : ComposableArrows Q n) : ComposableArrows (liftGrid π n) m :=
  (Functor.const _).obj ⟨y ⋙ π, ⟨y, rfl⟩⟩

theorem grid_constD (y : ComposableArrows Q n) :
    grid π (constD (m := m) π y) = CategoryTheory.Prod.snd _ _ ⋙ y := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  rintro ⟨j, i⟩ ⟨j', i'⟩ ⟨f, g⟩
  change ((gall π n).map (𝟙 (⟨y ⋙ π, ⟨y, rfl⟩⟩ : liftGrid π n))).app i ≫ y.map g =
    𝟙 _ ≫ y.map g ≫ 𝟙 _
  rw [CategoryTheory.Functor.map_id]
  erw [Category.id_comp, Category.id_comp, Category.comp_id]

end Operators

/-! ### The section and the retraction at a fixed vertical degree -/

section Row

variable (m : ℕ)

/-- `D_{•,m}`. -/
abbrev Drow : SSet.{w} := ((flipFunctor _ _ _).obj (D π)).obj (op (SimplexCategory.mk m))

/-- The bisimplicial set `B_{n,m} = (N Q)_n`. -/
abbrev Bc : SimplexCategoryᵒᵖ ⥤ SSet.{w} := nerve Q ⋙ Functor.const SimplexCategoryᵒᵖ

lemma constD_restrict {n n' m : ℕ} (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)
    (y : ComposableArrows Q n) :
    grid π (constD (m := m) π (thF θ ⋙ y)) = grid π (constD π y ⋙ liftGridRestrict π θ) := by
  rw [grid_outer, grid_constD, grid_constD]
  rfl

/-- **The bisimplicial section** `B ⟶ D`, `y ↦` the vertically constant grid. -/
def secBis : Bc (Q := Q) ⟶ D π where
  app N :=
    { app := fun M => TypeCat.ofHom fun y => constD (m := M.unop.len) π y
      naturality := fun _ _ _ => rfl }
  naturality N N' θ := by
    ext M y
    refine ext_grid π ?_
    exact constD_restrict π θ.unop y

/-- The retraction `D_{•,m} ⟶ N Q` to the first row. -/
def ret : Drow π m ⟶ nerve Q where
  app N := TypeCat.ofHom fun x => (gall π _).obj (x.obj 0)
  naturality N N' θ := by
    ext x
    exact (Functor.congr_obj (restrict_gall π θ.unop) (x.obj 0)).symm

lemma sec_ret : ((flipFunctor _ _ _).map (secBis π)).app (op (SimplexCategory.mk m)) ≫ ret π m =
    𝟙 (nerve Q) := rfl

end Row

/-! ### The flag-cut homotopy -/

open scoped Simplicial MonoidalCategory

section Homotopy

variable {n m : ℕ}

instance {a b : Fin (m + 1) × Fin (n + 1)} : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton ((a.1 ⟶ b.1) × (a.2 ⟶ b.2)))

lemma phi_mono (τ : Fin (n + 1) →o Fin 2) {p p' : Fin (m + 1) × Fin (n + 1)} (f : p ⟶ p') :
    (if τ p.2 = 0 then (0 : Fin (m + 1)) else p.1) ≤ (if τ p'.2 = 0 then 0 else p'.1) := by
  have h1 : p.1 ≤ p'.1 := leOfHom f.1
  have h2 : τ p.2 ≤ τ p'.2 := τ.monotone (leOfHom f.2)
  split_ifs with ha hb hb
  · exact le_rfl
  · exact Fin.zero_le _
  · exact absurd (le_antisymm (hb ▸ h2) (Fin.zero_le _)) ha
  · exact h1

/-- **The flag cut** `(j, i) ↦ (0 or j, i)`: before the cut of `τ` the first row, after it the
row `j`. -/
def phi (τ : Fin (n + 1) →o Fin 2) : Fin (m + 1) × Fin (n + 1) ⥤ Fin (m + 1) × Fin (n + 1) where
  obj p := (if τ p.2 = 0 then 0 else p.1, p.2)
  map f := (homOfLE (phi_mono τ f), f.2)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

lemma phi_snd (τ : Fin (n + 1) →o Fin 2) :
    phi (m := m) τ ⋙ CategoryTheory.Prod.snd _ _ = CategoryTheory.Prod.snd _ _ := rfl

lemma phi_restrict {n' : ℕ} (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)
    (τ : Fin (n + 1) →o Fin 2) :
    phi (m := m) (τ.comp θ.toOrderHom) ⋙ (𝟭 _).prod (thF θ) = (𝟭 _).prod (thF θ) ⋙ phi τ :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _

lemma phi_one (τ : Fin (n + 1) →o Fin 2) (hτ : ∀ i, τ i = 1) : phi (m := m) τ = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun p => by simp [phi, hτ]) fun _ _ _ => Subsingleton.elim _ _

/-- The first-row functor `(j, i) ↦ (0, i)`. -/
abbrev zrow : Fin (m + 1) × Fin (n + 1) ⥤ Fin (m + 1) × Fin (n + 1) :=
  ((Functor.const _).obj 0).prod' (CategoryTheory.Prod.snd _ _)

lemma phi_zero (τ : Fin (n + 1) →o Fin 2) (hτ : ∀ i, τ i = 0) : phi (m := m) τ = zrow :=
  CategoryTheory.Functor.ext (fun p => by simp [phi, hτ]) fun _ _ _ => Subsingleton.elim _ _

lemma zrow_grid (x : ComposableArrows (liftGrid π n) m) :
    zrow ⋙ grid π x = CategoryTheory.Prod.snd _ _ ⋙ (gall π n).obj (x.obj 0) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  rintro ⟨j, i⟩ ⟨j', i'⟩ ⟨f, g⟩
  change ((gall π n).map (x.map (𝟙 0))).app i ≫ ((gall π n).obj (x.obj 0)).map g =
    𝟙 _ ≫ ((gall π n).obj (x.obj 0)).map g ≫ 𝟙 _
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  erw [Category.id_comp, Category.id_comp, Category.comp_id]

/-- The order map `[n] → [1]` of a simplex of `Δ[1]`. -/
abbrev tau {N : SimplexCategoryᵒᵖ} (z : (Δ[1] : SSet.{w}).obj N) : Fin (N.unop.len + 1) →o Fin 2 :=
  (SSet.stdSimplex.objEquiv z).toOrderHom

lemma phi_comp_π (x : ComposableArrows (liftGrid π n) m) (τ : Fin (n + 1) →o Fin 2) :
    (phi τ ⋙ grid π x) ⋙ π = CategoryTheory.Prod.snd _ _ ⋙ base π x := by
  rw [Functor.assoc, grid_comp_π]
  rfl

lemma grid_mkD_restrict {n' : ℕ} (c : ComposableArrows W n) (Γ : Fin (m + 1) × Fin (n + 1) ⥤ Q)
    (h : Γ ⋙ π = CategoryTheory.Prod.snd _ _ ⋙ c) (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n) :
    grid π (mkD π c Γ h ⋙ liftGridRestrict π θ) = (𝟭 _).prod (thF θ) ⋙ Γ := by
  rw [grid_outer, grid_mkD]

lemma htpy_nat_aux {n' : ℕ} (x : ComposableArrows (liftGrid π n) m) (τ : Fin (n + 1) →o Fin 2)
    (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n) :
    phi (τ.comp θ.toOrderHom) ⋙ grid π (x ⋙ liftGridRestrict π θ) =
      (𝟭 _).prod (thF θ) ⋙ phi τ ⋙ grid π x := by
  rw [grid_outer, ← Functor.assoc, ← Functor.assoc]
  exact congrArg (· ⋙ grid π x) (phi_restrict θ τ)

lemma htpy_zero_aux (x : ComposableArrows (liftGrid π n) m) (τ : Fin (n + 1) →o Fin 2)
    (hτ : ∀ i, τ i = 0) :
    phi τ ⋙ grid π x = grid π (constD π ((gall π n).obj (x.obj 0))) := by
  rw [phi_zero τ hτ, zrow_grid, grid_constD]

lemma htpy_one_aux (x : ComposableArrows (liftGrid π n) m) (τ : Fin (n + 1) →o Fin 2)
    (hτ : ∀ i, τ i = 1) : phi τ ⋙ grid π x = grid π x := by
  rw [phi_one τ hτ]
  rfl

variable (m) in
/-- **The simplicial homotopy** `D_{•,m} ⊗ Δ[1] ⟶ D_{•,m}`: the composites of the first `j`
vertical arrows, cut along the flag of `τ`. -/
noncomputable def htpy : Drow π m ⊗ Δ[1] ⟶ Drow π m where
  app N := TypeCat.ofHom fun p => mkD π (base π p.1) (phi (tau p.2) ⋙ grid π p.1)
    (phi_comp_π π p.1 (tau p.2))
  naturality N N' θ := by
    ext ⟨x, z⟩
    refine ext_grid π ((grid_mkD π _ _ _).trans ((?_ : _ = _).trans
      (grid_mkD_restrict π _ _ _ θ.unop).symm))
    exact htpy_nat_aux π x (tau z) θ.unop

theorem ι₀_htpy : SSet.ι₀ ≫ htpy π m =
    ret π m ≫ ((flipFunctor _ _ _).map (secBis π)).app (op (SimplexCategory.mk m)) := by
  ext N x
  refine ext_grid π ((grid_mkD π _ _ _).trans ?_)
  exact htpy_zero_aux π x _ (fun _ => rfl)

theorem ι₁_htpy : SSet.ι₁ ≫ htpy π m = 𝟙 _ := by
  ext N x
  refine ext_grid π ((grid_mkD π _ _ _).trans ?_)
  exact htpy_one_aux π x _ (fun _ => rfl)

end Homotopy

/-! ### Weak equivalences -/

section Weak

lemma weak_iff_of_homotopy {X Y : SSet.{w}} {f g : X ⟶ Y} (H : X ⊗ Δ[1] ⟶ Y)
    (h₀ : SSet.ι₀ ≫ H = f) (h₁ : SSet.ι₁ ≫ H = g) :
    SSetW.IsWeakEquivalence f ↔ SSetW.IsWeakEquivalence g := by
  unfold SSetW.IsWeakEquivalence
  exact IsWeakHomotopyEquivalence.iff_of_homotopic (KanQuillen.homotopic_of_homotopy H h₀ h₁)

lemma weak_of_retract_homotopic {X Y : SSet.{w}} (s : X ⟶ Y) (r : Y ⟶ X) (hsr : s ≫ r = 𝟙 X)
    (hrs : SSetW.IsWeakEquivalence (r ≫ s)) : SSetW.IsWeakEquivalence s := by
  have h1 : SSetW.IsWeakEquivalence (s ≫ r) := hsr ▸ SSetW.isWeakEquivalence_id X
  unfold SSetW.IsWeakEquivalence at h1 hrs ⊢
  rw [CategoryTheory.Functor.map_comp, TopCat.hom_comp] at h1 hrs
  exact IsWeakHomotopyEquivalence.of_comp_of_comp h1 hrs

/-- **The rowwise section `N Q ⟶ D_{•,m}` is a weak equivalence.** -/
theorem secRow_weak (m : ℕ) : SSetW.IsWeakEquivalence
    (((flipFunctor _ _ _).map (secBis π)).app (op (SimplexCategory.mk m))) := by
  refine weak_of_retract_homotopic _ (ret π m) (sec_ret π m) ?_
  exact (weak_iff_of_homotopy (htpy π m) (ι₀_htpy π (m := m)) (ι₁_htpy π (m := m))).2
    (SSetW.isWeakEquivalence_id _)

end Weak

/-! ### The diagonal maps `ρ` and `c` -/

section Diagonal

open StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

/-- The diagonal functor `[n] ⥤ [n] × [n]`. -/
abbrev dg (n : ℕ) : Fin (n + 1) ⥤ Fin (n + 1) × Fin (n + 1) := (𝟭 _).prod' (𝟭 _)

/-- `diag B ≅ N Q`. -/
def diagBIso : diag.obj (Bc (Q := Q)) ≅ nerve Q :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- **The section** `c : N Q ⟶ diag N 𝓛_•(π)`, repeating every row vertically. -/
def sec : nerve Q ⟶ diag.obj (D π) := (diagBIso (Q := Q)).inv ≫ diag.map (secBis π)

theorem sec_app (n : ℕ) (y : ComposableArrows Q n) :
    (sec π).app (op (SimplexCategory.mk n)) y = constD π y := rfl

lemma grid_diag {n n' : ℕ} (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)
    (x : ComposableArrows (liftGrid π n) n) :
    grid π (thF θ ⋙ x ⋙ liftGridRestrict π θ) = (thF θ).prod (thF θ) ⋙ grid π x := by
  rw [grid_inner, grid_outer]
  rfl

lemma rho_nat_aux {n n' : ℕ} (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)
    (x : ComposableArrows (liftGrid π n) n) :
    dg n' ⋙ grid π (thF θ ⋙ x ⋙ liftGridRestrict π θ) = thF θ ⋙ dg n ⋙ grid π x := by
  rw [grid_diag]
  rfl

lemma sec_rho_aux {n : ℕ} (y : ComposableArrows Q n) : dg n ⋙ grid π (constD π y) = y := by
  rw [grid_constD]
  rfl

/-- **The grid map** `ρ : diag N 𝓛_•(π) ⟶ N Q`, selecting the diagonal vertices `q_i^i`. -/
def rho : diag.obj (D π) ⟶ nerve Q where
  app N := TypeCat.ofHom fun x => dg N.unop.len ⋙ grid π x
  naturality N N' θ := by
    ext x
    exact rho_nat_aux π θ.unop x

theorem rho_obj (n : ℕ) (x : ComposableArrows (liftGrid π n) n) (i : Fin (n + 1)) :
    ((rho π).app (op (SimplexCategory.mk n)) x).obj i = (grid π x).obj (i, i) := rfl

/-- **`ρ c = 1`.** -/
theorem sec_rho : sec π ≫ rho π = 𝟙 (nerve Q) := by
  ext N y
  exact sec_rho_aux π y

/-- **`c` is a weak equivalence** (rowwise weak, then diagonal invariance). -/
theorem sec_weak : SSetW.IsWeakEquivalence (sec π) := by
  refine (SSetW.isWeakEquivalence_of_isIso _).comp ?_
  refine StableAdams.GammaSpaceHomotopyTheory.Diagonal.diag_weakEquivalence_of_levelwise_inner (secBis π) fun M => ?_
  exact secRow_weak π M.unop.len

/-- **The grid map `ρ : diag N 𝓛_•(π) ⟶ N Q` is a weak
equivalence**, for every functor `π` (no assumption on its fibers). -/
theorem rho_weak : SSetW.IsWeakEquivalence (rho π) :=
  SSetW.IsWeakEquivalence.of_comp_right (sec_weak π)
    (by rw [sec_rho]; exact SSetW.isWeakEquivalence_id _)

end Diagonal

end StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.VGrid
