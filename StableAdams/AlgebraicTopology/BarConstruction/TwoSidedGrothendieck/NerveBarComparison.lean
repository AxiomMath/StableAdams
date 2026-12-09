module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.VerticalGridResolution
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The two-sided Grothendieck nerve–bar comparison

The comparison uses the conventions
`SignedWordHammockDiagram.TwoSided` (`Obj F G = 𝒬(F, W, G)`, `proj`, the two-sided bar `bar F G`), the lift grids
`OperadicCoendMonad.TwoSided.liftGridBisimplicial` and the grid augmentation `VerticalGridNerveResolution.VGrid.rho`.

For strict `F : Wᵒᵖ ⥤ Cat`, `G : W ⥤ Cat` (all small in one universe `w`):

* `Psi σ : (F(w_n) × G(w₀)) × [n] ⥤ 𝒬`, `((A, B), i) ↦ (F(w_i → w_n) A, w_i, G(w₀ → w_i) B)`,
  with arrows the transported fiber arrows (`Psi_obj`, `Psi_map_u`);
* `sLift σ : F(w_n) × G(w₀) ⥤ Lifts(σ)`, the transport functor `s_n`, and
  `chiBis : bar F G ⟶ N 𝓛_•(π)`, the bisimplicial map `N s`;
* `chi = diag (N s) ≫ ρ : diag (bar F G) ⟶ N 𝒬`, with the vertex formula (`chi_obj`).
-/

open CategoryTheory Opposite Simplicial

universe w

namespace StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.TwoSidedBar

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.TwoSided StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.TwoSided StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.VGrid

variable {W : Type w} [SmallCategory W] {F : Wᵒᵖ ⥤ Cat.{w, w}} {G : W ⥤ Cat.{w, w}}

section Transport

variable {n : ℕ} (σ : ComposableArrows W n)

/-- `F(w_i → w_n)`. -/
abbrev TA (i : Fin (n + 1)) : F.obj (op (σ.obj (Fin.last n))) ⥤ F.obj (op (σ.obj i)) :=
  (F.map (σ.map (homOfLE (Fin.le_last i))).op).toFunctor

/-- `G(w₀ → w_i)`. -/
abbrev TB (i : Fin (n + 1)) : G.obj (σ.obj 0) ⥤ G.obj (σ.obj i) :=
  (G.map (σ.map (homOfLE (Fin.zero_le i)))).toFunctor

lemma TA_functor_comp {i j : Fin (n + 1)} (f : i ⟶ j) :
    TA (F := F) σ j ⋙ (F.map (σ.map f).op).toFunctor = TA σ i := by
  rw [← Cat.Hom.comp_toFunctor, ← F.map_comp, ← op_comp, ← σ.map_comp]
  congr 4

lemma TB_functor_comp {i j : Fin (n + 1)} (f : i ⟶ j) :
    TB (G := G) σ i ⋙ (G.map (σ.map f)).toFunctor = TB σ j := by
  rw [← Cat.Hom.comp_toFunctor, ← G.map_comp, ← σ.map_comp]
  congr 3

lemma TA_comp_obj {i j : Fin (n + 1)} (f : i ⟶ j) (A : F.obj (op (σ.obj (Fin.last n)))) :
    (F.map (σ.map f).op).toFunctor.obj ((TA σ j).obj A) = (TA σ i).obj A :=
  Functor.congr_obj (TA_functor_comp σ f) A

lemma TB_comp_obj {i j : Fin (n + 1)} (f : i ⟶ j) (B : G.obj (σ.obj 0)) :
    (G.map (σ.map f)).toFunctor.obj ((TB σ i).obj B) = (TB σ j).obj B :=
  Functor.congr_obj (TB_functor_comp σ f) B

lemma TA_comp_map {i j : Fin (n + 1)} (f : i ⟶ j) {A A' : F.obj (op (σ.obj (Fin.last n)))}
    (g : A ⟶ A') :
    (F.map (σ.map f).op).toFunctor.map ((TA σ j).map g) =
      eqToHom (TA_comp_obj σ f A) ≫ (TA σ i).map g ≫ eqToHom (TA_comp_obj σ f A').symm :=
  Functor.congr_hom (TA_functor_comp σ f) g

lemma TB_comp_map {i j : Fin (n + 1)} (f : i ⟶ j) {B B' : G.obj (σ.obj 0)} (g : B ⟶ B') :
    (G.map (σ.map f)).toFunctor.map ((TB σ i).map g) =
      eqToHom (TB_comp_obj σ f B) ≫ (TB σ j).map g ≫ eqToHom (TB_comp_obj σ f B').symm :=
  Functor.congr_hom (TB_functor_comp σ f) g

/-- The fiber categories `F(w_n) × G(w₀)` of the two-sided bar. -/
abbrev Fib : Type w := F.obj (op (σ.obj (Fin.last n))) × G.obj (σ.obj 0)

attribute [local simp] eqToHom_map

/-- **The transport grid** `((A, B), i) ↦ (F(w_i → w_n) A, w_i, G(w₀ → w_i) B)`. -/
def Psi : Fib (F := F) (G := G) σ × Fin (n + 1) ⥤ Obj F G where
  obj p := ⟨σ.obj p.2, (TA σ p.2).obj p.1.1, (TB σ p.2).obj p.1.2⟩
  map {p q} f := ⟨σ.map f.2, (TA σ p.2).map f.1.1 ≫ eqToHom (TA_comp_obj σ f.2 q.1.1).symm,
    eqToHom (TB_comp_obj σ f.2 p.1.2) ≫ (TB σ q.2).map f.1.2⟩
  map_id p := by
    refine hom_ext' _ _ (by simp) ?_ ?_
    · simp only [prod_id_fst, prod_id_snd, CategoryTheory.Functor.map_id, Category.id_comp,
        eqToHom_trans]
      rfl
    · simp only [prod_id_fst, prod_id_snd, CategoryTheory.Functor.map_id, Category.comp_id,
        eqToHom_trans]
      rfl
  map_comp {p q r} f g := by
    refine hom_ext' _ _ (by simp) ?_ ?_
    · simp only [comp_a]
      simp only [Functor.map_comp, TA_comp_map, eqToHom_map, Category.assoc, prod_comp_fst,
        prod_comp_snd, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      congr 2
      rw [eqToHom_trans, eqToHom_trans]
      rfl
    · simp only [comp_b]
      simp only [Functor.map_comp, TB_comp_map, eqToHom_map, Category.assoc, prod_comp_fst,
        prod_comp_snd, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rfl

@[simp] lemma Psi_obj (p : Fib (F := F) (G := G) σ × Fin (n + 1)) :
    (Psi σ).obj p = ⟨σ.obj p.2, (TA σ p.2).obj p.1.1, (TB σ p.2).obj p.1.2⟩ := rfl

@[simp] lemma Psi_map_u {p q : Fib (F := F) (G := G) σ × Fin (n + 1)} (f : p ⟶ q) :
    Hom.u ((Psi σ).map f) = σ.map f.2 := rfl

theorem Psi_proj : Psi (F := F) (G := G) σ ⋙ proj F G = CategoryTheory.Prod.snd _ _ ⋙ σ :=
  rfl

end Transport

/-! ### Functors into lift categories -/

section LiftFun

variable {n : ℕ} {J : Type w} [SmallCategory J] {c : ComposableArrows W n}

lemma map_proj_of_eq {Γ : J × Fin (n + 1) ⥤ Obj F G}
    (h : Γ ⋙ proj F G = CategoryTheory.Prod.snd _ _ ⋙ c) {a b : J × Fin (n + 1)} (f : a ⟶ b) :
    (proj F G).map (Γ.map f) = eqToHom (Functor.congr_obj h a) ≫ c.map f.2 ≫
      eqToHom (Functor.congr_obj h b).symm :=
  Functor.congr_hom h f

/-- A functor `J × [n] ⥤ 𝒬` over `c` gives a functor `J ⥤ Lifts(c)`. -/
def liftFun (Γ : J × Fin (n + 1) ⥤ Obj F G)
    (h : Γ ⋙ proj F G = CategoryTheory.Prod.snd _ _ ⋙ c) : J ⥤ LiftObj (proj F G) c where
  obj j := ⟨(Functor.curry.obj Γ).obj j, by
    refine CategoryTheory.Functor.ext (fun i => Functor.congr_obj h (j, i)) fun i i' g => ?_
    change (proj F G).map (Γ.map (CategoryTheory.Prod.mkHom (𝟙 j) g)) = _
    rw [map_proj_of_eq h]⟩
  map f := ⟨(Functor.curry.obj Γ).map f, fun i => by
    change (proj F G).map (Γ.map (CategoryTheory.Prod.mkHom f (𝟙 i))) = _
    rw [map_proj_of_eq h]
    simp⟩
  map_id j := Subtype.ext ((Functor.curry.obj Γ).map_id j)
  map_comp f g := Subtype.ext ((Functor.curry.obj Γ).map_comp f g)

lemma liftFun_forget (Γ : J × Fin (n + 1) ⥤ Obj F G)
    (h : Γ ⋙ proj F G = CategoryTheory.Prod.snd _ _ ⋙ c) :
    liftFun Γ h ⋙ forget (proj F G) c = Functor.curry.obj Γ := rfl

end LiftFun

/-! ### The transport functor `s_n` and the bisimplicial map -/

section Bisimplicial

variable {n : ℕ} (σ : ComposableArrows W n)

/-- **The transport functor** `s : F(w_n) × G(w₀) ⥤ Lifts(σ)`. -/
def sLift : Fib (F := F) (G := G) σ ⥤ LiftObj (proj F G) σ := liftFun (Psi σ) (Psi_proj σ)

variable {m : ℕ}

/-- The simplex `N s (σ, x, y)` of `N 𝓛_n(π)_m`. -/
abbrev chiSimp (e : E F G n m) : ComposableArrows (liftGrid (proj F G) n) m :=
  e.2.1.prod' e.2.2 ⋙ sLift e.1 ⋙ Sigma.incl e.1

lemma uncurry_comp_curry {J K L M : Type*} [Category J] [Category K] [Category L] [Category M]
    (P : J ⥤ K) (Γ : K × L ⥤ M) :
    Functor.uncurry.obj (P ⋙ Functor.curry.obj Γ) = P.prod (𝟭 L) ⋙ Γ :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun ⟨j, l⟩ ⟨j', l'⟩ ⟨f, g⟩ => by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change Γ.map (CategoryTheory.Prod.mkHom (P.map f) (𝟙 l)) ≫
      Γ.map (CategoryTheory.Prod.mkHom (𝟙 (P.obj j')) g) = Γ.map (CategoryTheory.Prod.mkHom (P.map f) g)
    rw [← Γ.map_comp]
    congr 1
    ext <;> simp

theorem grid_chiSimp (e : E F G n m) :
    grid (proj F G) (chiSimp e) = (e.2.1.prod' e.2.2).prod (𝟭 _) ⋙ Psi e.1 :=
  uncurry_comp_curry _ _

end Bisimplicial


/-! ### Heterogeneous extensionality in `𝒬` -/

section HExt

lemma obj_ext' {X Y : Obj F G} (hw : X.w = Y.w) (hA : X.A ≍ Y.A) (hB : X.B ≍ Y.B) : X = Y := by
  cases X; cases Y
  cases hw
  cases hA
  cases hB
  rfl

lemma hom_hext {X X' Y Y' : Obj F G} (hX : X = X') (hY : Y = Y') (f : X ⟶ Y) (g : X' ⟶ Y')
    (hu : Hom.u f ≍ Hom.u g) (ha : Hom.a f ≍ Hom.a g) (hb : Hom.b f ≍ Hom.b g) : f ≍ g := by
  subst hX hY
  rcases f with ⟨u, a, b⟩
  rcases g with ⟨u', a', b'⟩
  cases hu
  cases ha
  cases hb
  rfl

end HExt

/-! ### Compatibility of the transport grids with outer operators -/

section Restr

variable {n n' : ℕ} (σ : ComposableArrows W n) (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)

lemma lastArr_TA (i : Fin (n' + 1)) :
    (F.map (lastArr σ θ).op).toFunctor ⋙ TA (restr θ σ) i = TA σ ((thF θ).obj i) := by
  have h : (lastArr σ θ).op ≫ ((restr θ σ).map (homOfLE (Fin.le_last i))).op =
      (σ.map (homOfLE (Fin.le_last ((thF θ).obj i)))).op := by
    apply Quiver.Hom.unop_inj
    change σ.map ((thF θ).map (homOfLE (Fin.le_last i))) ≫ σ.map (homOfLE (Fin.le_last _)) = _
    rw [← σ.map_comp]
    congr 1
  have e := congrArg Cat.Hom.toFunctor
    (F.map_comp (lastArr σ θ).op ((restr θ σ).map (homOfLE (Fin.le_last i))).op)
  exact ((Cat.Hom.comp_toFunctor _ _).symm.trans e.symm).trans
    (congrArg (fun f => (F.map f).toFunctor) h)

lemma firstArr_TB (i : Fin (n' + 1)) :
    (G.map (firstArr σ θ)).toFunctor ⋙ TB (restr θ σ) i = TB σ ((thF θ).obj i) := by
  have h : firstArr σ θ ≫ (restr θ σ).map (homOfLE (Fin.zero_le i)) =
      σ.map (homOfLE (Fin.zero_le ((thF θ).obj i))) := by
    change σ.map (homOfLE (Fin.zero_le _)) ≫ σ.map ((thF θ).map (homOfLE (Fin.zero_le i))) = _
    rw [← σ.map_comp]
    congr 1
  have e := congrArg Cat.Hom.toFunctor
    (G.map_comp (firstArr σ θ) ((restr θ σ).map (homOfLE (Fin.zero_le i))))
  exact ((Cat.Hom.comp_toFunctor _ _).symm.trans e.symm).trans
    (congrArg (fun f => (G.map f).toFunctor) h)

/-- **The transport grids commute with the outer operators**: transporting along the restricted
chain after `F(w_{θ n'} → w_n)`, `G(w₀ → w_{θ 0})` is transporting along the original chain at
the vertices `θ i`. -/
theorem Psi_restr :
    (((F.map (lastArr σ θ).op).toFunctor.prod (G.map (firstArr σ θ)).toFunctor).prod (𝟭 _)) ⋙
        Psi (restr θ σ) = ((𝟭 _).prod (thF θ)) ⋙ Psi σ := by
  have hobj : ∀ p, ((((F.map (lastArr σ θ).op).toFunctor.prod
      (G.map (firstArr σ θ)).toFunctor).prod (𝟭 _)) ⋙ Psi (restr θ σ)).obj p =
      (((𝟭 _).prod (thF θ)) ⋙ Psi σ).obj p := fun p =>
    obj_ext' rfl (heq_of_eq (Functor.congr_obj (lastArr_TA σ θ p.2) p.1.1))
      (heq_of_eq (Functor.congr_obj (firstArr_TB σ θ p.2) p.1.2))
  refine CategoryTheory.Functor.hext hobj fun p q f => ?_
  · refine hom_hext (hobj p) (hobj q) _ _ HEq.rfl ?_ ?_
    · change (TA (restr θ σ) p.2).map ((F.map (lastArr σ θ).op).toFunctor.map f.1.1) ≫
          eqToHom _ ≍ (TA σ ((thF θ).obj p.2)).map f.1.1 ≫ eqToHom _
      refine (comp_eqToHom_heq _ _).trans ((comp_eqToHom_heq _ _).trans ?_).symm
      have := Functor.congr_hom (lastArr_TA σ θ p.2) f.1.1
      change (TA (restr θ σ) p.2).map ((F.map (lastArr σ θ).op).toFunctor.map f.1.1) = _ at this
      rw [this]
      exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
    · change eqToHom _ ≫ (TB (restr θ σ) q.2).map ((G.map (firstArr σ θ)).toFunctor.map f.1.2) ≍
          eqToHom _ ≫ (TB σ ((thF θ).obj q.2)).map f.1.2
      refine (eqToHom_comp_heq _ _).trans ((eqToHom_comp_heq _ _).trans ?_).symm
      have := Functor.congr_hom (firstArr_TB σ θ q.2) f.1.2
      change (TB (restr θ σ) q.2).map ((G.map (firstArr σ θ)).toFunctor.map f.1.2) = _ at this
      rw [this]
      exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm

end Restr

lemma conj_self {C : Type*} [Category C] {a b : C} (p : a = a) (g : a ⟶ b) (q : b = b) :
    eqToHom p ≫ g ≫ eqToHom q = g := by simp

/-! ### The bisimplicial map `N s : E ⟶ D` -/

section Chi

variable (F G)

theorem chiSimp_outer {n n' m : ℕ} (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)
    (e : E F G n m) :
    chiSimp (outerMap θ e) = chiSimp e ⋙ liftGridRestrict (proj F G) θ := by
  refine ext_grid (proj F G) ?_
  rw [grid_outer, grid_chiSimp, grid_chiSimp]
  rcases e with ⟨σ, x, y⟩
  change ((x.prod' y).prod (𝟭 _)) ⋙ (((F.map (lastArr σ θ).op).toFunctor.prod
      (G.map (firstArr σ θ)).toFunctor).prod (𝟭 _)) ⋙ Psi (restr θ σ) = _
  rw [Psi_restr]
  rfl

/-- **The bisimplicial comparison** `N s : E(F, G) ⟶ N 𝓛_•(π)`. -/
def chiBis : bar F G ⟶ liftGridBisimplicial (proj F G) where
  app N :=
    { app := fun M => TypeCat.ofHom fun e => chiSimp e
      naturality := fun _ _ _ => rfl }
  naturality N N' θ := by
    ext M e
    exact chiSimp_outer F G θ.unop e

/-- **The comparison** `χ = ρ ∘ diag (N s) : diag E(F, G) ⟶ N 𝒬(F, W, G)`. -/
def chi : StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (bar F G) ⟶ nerve (Obj F G) :=
  StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (chiBis F G) ≫ rho (proj F G)

/-- **The vertex formula**: the `i`-th vertex of `χ(σ, A, B)` is
`(F(w_i → w_n) A_i, w_i, G(w₀ → w_i) B_i)`. -/
theorem chi_obj {n : ℕ} (e : E F G n n) (i : Fin (n + 1)) :
    ((chi F G).app (op (SimplexCategory.mk n)) e).obj i =
      ⟨e.1.obj i, (TA e.1 i).obj (e.2.1.obj i), (TB e.1 i).obj (e.2.2.obj i)⟩ := rfl

/-- **The arrow formula**: the arrow `i → i'` of `χ(σ, A, B)` is the transported pair of fiber
arrows, `Psi σ ((A_i → A_{i'}, B_i → B_{i'}), i → i')`, i.e. `u = w_i → w_{i'}`,
`a = F(w_i → w_n)(A_i → A_{i'})`, `b = G(w₀ → w_{i'})(B_i → B_{i'})` up to the strict functor laws. -/
theorem chi_map {n : ℕ} (e : E F G n n) {i i' : Fin (n + 1)} (f : i ⟶ i') :
    ((chi F G).app (op (SimplexCategory.mk n)) e).map f =
      (Psi e.1).map (CategoryTheory.Prod.mkHom (CategoryTheory.Prod.mkHom (e.2.1.map f)
        (e.2.2.map f)) f) := by
  have h := Functor.congr_hom (grid_chiSimp e) (X := (i, i)) (Y := (i', i'))
    (CategoryTheory.Prod.mkHom f f)
  exact h.trans (conj_self _ _ _)

end Chi

/-! ### `eqToHom` chains -/

lemma map_eqToHom_comp {C D : Type*} [Category C] [Category D] (Φ : C ⥤ D) {x y : C} {z : D}
    (p : x = y) (q : Φ.obj y = z) :
    Φ.map (eqToHom p) ≫ eqToHom q = eqToHom ((congrArg Φ.obj p).trans q) := by
  subst p; subst q; simp

lemma eqToHom_comp_map {C D : Type*} [Category C] [Category D] (Φ : C ⥤ D) {x y : C} {z : D}
    (q : z = Φ.obj x) (p : x = y) :
    eqToHom q ≫ Φ.map (eqToHom p) = eqToHom (q.trans (congrArg Φ.obj p)) := by
  subst p; subst q; simp

lemma eqToHom_map_eqToHom {C D : Type*} [Category C] [Category D] (Φ : C ⥤ D) {x y : C}
    {z z' : D} (q : z = Φ.obj x) (p : x = y) (r : Φ.obj y = z') :
    eqToHom q ≫ Φ.map (eqToHom p) ≫ eqToHom r =
      eqToHom (q.trans ((congrArg Φ.obj p).trans r)) := by
  subst p; subst q; subst r; simp

lemma chain_aux {C : Type*} [Category C] {a b c d f : C} (e1 : a ⟶ b) (m : b ⟶ c) (e2 : c ⟶ d)
    (e4 : a ⟶ d) (h : e1 ≫ m ≫ e2 = e4) (rest : d ⟶ f) : e1 ≫ m ≫ e2 ≫ rest = e4 ≫ rest := by
  rw [← h]; simp

/-! ### Endpoint evaluation `t : Lifts(σ) ⥤ F(w_n) × G(w₀)` -/

section Endpoint

variable {n : ℕ} {σ : ComposableArrows W n}

/-- The underlying chain of a lift. -/
def ch (X : LiftObj (proj F G) σ) : ComposableArrows (Obj F G) n := X.1

/-- The underlying transformation of a morphism of lifts. -/
def chm {X Y : LiftObj (proj F G) σ} (α : X ⟶ Y) : ch X ⟶ ch Y := α.1

@[simp] lemma chm_id (X : LiftObj (proj F G) σ) : chm (𝟙 X) = 𝟙 (ch X) := rfl
@[simp] lemma chm_comp {X Y Z : LiftObj (proj F G) σ} (α : X ⟶ Y) (β : Y ⟶ Z) :
    chm (α ≫ β) = chm α ≫ chm β := rfl

lemma ch_proj (X : LiftObj (proj F G) σ) : ch X ⋙ proj F G = σ := X.2

/-- `w_i^X = w_i` for a lift `X`. -/
lemma hw (X : LiftObj (proj F G) σ) (i : Fin (n + 1)) : ((ch X).obj i).w = σ.obj i :=
  Functor.congr_obj (ch_proj X) i

lemma hmap (X : LiftObj (proj F G) σ) {i j : Fin (n + 1)} (f : i ⟶ j) :
    Hom.u ((ch X).map f) = eqToHom (hw X i) ≫ σ.map f ≫ eqToHom (hw X j).symm :=
  Functor.congr_hom (ch_proj X) f

lemma liftHom_u {X Y : LiftObj (proj F G) σ} (α : X ⟶ Y) (i : Fin (n + 1)) :
    Hom.u ((chm α).app i) = eqToHom ((hw X i).trans (hw Y i).symm) :=
  α.2 i

/-- Transport `F(w) ⥤ F(w')` along `w = w'`. -/
abbrev castF {a b : W} (h : a = b) : F.obj (op a) ⥤ F.obj (op b) :=
  (F.map (eqToHom h.symm).op).toFunctor

/-- Transport `G(w) ⥤ G(w')` along `w = w'`. -/
abbrev castG {a b : W} (h : a = b) : G.obj a ⥤ G.obj b := (G.map (eqToHom h)).toFunctor

lemma castF_comp {a b c : W} (u : a ⟶ b) (h : a = c) (h' : b = c) (hu : u = eqToHom (h.trans h'.symm)) :
    (F.map u.op).toFunctor ⋙ castF (F := F) h = castF h' := by
  subst hu
  have e : (F.map (eqToHom (h.trans h'.symm)).op ≫ F.map (eqToHom h.symm).op) =
      F.map (eqToHom h'.symm).op := by
    rw [← F.map_comp, ← op_comp, eqToHom_trans]
  exact (Cat.Hom.comp_toFunctor _ _).symm.trans (congrArg Cat.Hom.toFunctor e)

lemma castG_comp {a b c : W} (u : a ⟶ b) (h : a = c) (h' : b = c) (hu : u = eqToHom (h.trans h'.symm)) :
    castG (G := G) h = (G.map u).toFunctor ⋙ castG h' := by
  subst hu
  have e : G.map (eqToHom h) = G.map (eqToHom (h.trans h'.symm)) ≫ G.map (eqToHom h') := by
    rw [← G.map_comp, eqToHom_trans]
  exact (congrArg Cat.Hom.toFunctor e).trans (Cat.Hom.comp_toFunctor _ _)

lemma tA_eq {X Y : LiftObj (proj F G) σ} (α : X ⟶ Y) (i : Fin (n + 1)) :
    (castF (hw X i)).obj ((F.map (Hom.u ((chm α).app i)).op).toFunctor.obj ((ch Y).obj i).A) =
      (castF (hw Y i)).obj ((ch Y).obj i).A :=
  Functor.congr_obj (castF_comp _ (hw X i) (hw Y i) (liftHom_u α i)) _

lemma tB_eq {X Y : LiftObj (proj F G) σ} (α : X ⟶ Y) (i : Fin (n + 1)) :
    (castG (hw X i)).obj ((ch X).obj i).B =
      (castG (hw Y i)).obj ((G.map (Hom.u ((chm α).app i))).toFunctor.obj ((ch X).obj i).B) :=
  Functor.congr_obj (castG_comp _ (hw X i) (hw Y i) (liftHom_u α i)) _

/-- The `A`-endpoint `A_n` of a morphism of lifts. -/
def tAmap {X Y : LiftObj (proj F G) σ} (α : X ⟶ Y) (i : Fin (n + 1)) :
    (castF (hw X i)).obj ((ch X).obj i).A ⟶ (castF (hw Y i)).obj ((ch Y).obj i).A :=
  (castF (hw X i)).map ((chm α).app i).a ≫ eqToHom (tA_eq α i)

/-- The `B`-endpoint of a morphism of lifts. -/
def tBmap {X Y : LiftObj (proj F G) σ} (α : X ⟶ Y) (i : Fin (n + 1)) :
    (castG (hw X i)).obj ((ch X).obj i).B ⟶ (castG (hw Y i)).obj ((ch Y).obj i).B :=
  eqToHom (tB_eq α i) ≫ (castG (hw Y i)).map ((chm α).app i).b

lemma id_a (Y : Obj F G) : Hom.a (𝟙 Y) = eqToHom (F_id_obj Y.w Y.A).symm := rfl
lemma id_b (Y : Obj F G) : Hom.b (𝟙 Y) = eqToHom (G_id_obj Y.w Y.B) := rfl

lemma tAmap_id (X : LiftObj (proj F G) σ) (i : Fin (n + 1)) : tAmap (𝟙 X) i = 𝟙 _ := by
  unfold tAmap
  exact (map_eqToHom_comp (castF (hw X i)) (F_id_obj _ _).symm _).trans (eqToHom_refl _ _)

lemma tBmap_id (X : LiftObj (proj F G) σ) (i : Fin (n + 1)) : tBmap (𝟙 X) i = 𝟙 _ := by
  unfold tBmap
  exact (eqToHom_comp_map (castG (hw X i)) _ (G_id_obj _ _)).trans (eqToHom_refl _ _)

lemma tAmap_comp {X Y Z : LiftObj (proj F G) σ} (α : X ⟶ Y) (β : Y ⟶ Z) (i : Fin (n + 1)) :
    tAmap (α ≫ β) i = tAmap α i ≫ tAmap β i := by
  unfold tAmap
  change (castF (hw X i)).map (((chm α).app i).a ≫ (F.map (Hom.u ((chm α).app i)).op).toFunctor.map
    ((chm β).app i).a ≫ eqToHom _) ≫ eqToHom _ = _
  rw [Functor.map_comp, Functor.map_comp,
    ← Functor.comp_map (F.map (Hom.u ((chm α).app i)).op).toFunctor (castF (hw X i)),
    Functor.congr_hom (castF_comp _ (hw X i) (hw Y i) (liftHom_u α i))]
  simp only [Category.assoc]
  congr 3
  exact eqToHom_map_eqToHom (castF (F := F) (hw X i)) _ _ _

lemma tBmap_comp {X Y Z : LiftObj (proj F G) σ} (α : X ⟶ Y) (β : Y ⟶ Z) (i : Fin (n + 1)) :
    tBmap (α ≫ β) i = tBmap α i ≫ tBmap β i := by
  unfold tBmap
  change eqToHom _ ≫ (castG (hw Z i)).map (eqToHom _ ≫ (G.map (Hom.u ((chm β).app i))).toFunctor.map
    ((chm α).app i).b ≫ ((chm β).app i).b) = _
  rw [Functor.map_comp, Functor.map_comp,
    ← Functor.comp_map (G.map (Hom.u ((chm β).app i))).toFunctor (castG (hw Z i))]
  erw [Functor.congr_hom (castG_comp _ (hw Y i) (hw Z i) (liftHom_u β i)).symm]
  simp only [Category.assoc]
  exact chain_aux _ _ _ _ (eqToHom_map_eqToHom (castG (G := G) (hw Z i)) _ _ _) _

variable (σ) in
/-- **Endpoint evaluation** `t : Lifts(σ) ⥤ F(w_n) × G(w₀)`, `X ↦ (A_n, B₀)`. -/
def tLift : LiftObj (proj F G) σ ⥤ Fib (F := F) (G := G) σ where
  obj X := ((castF (hw X (Fin.last n))).obj ((ch X).obj (Fin.last n)).A,
    (castG (hw X 0)).obj ((ch X).obj 0).B)
  map α := (tAmap α (Fin.last n), tBmap α 0)
  map_id X := Prod.ext (tAmap_id X _) (tBmap_id X _)
  map_comp α β := Prod.ext (tAmap_comp α β _) (tBmap_comp α β _)

end Endpoint

/-! ### The `B`-transport functor on arrows of `𝒬` -/

section RFun

lemma hR {m m' : Arrow (Obj F G)} (sq : m ⟶ m') :
    (G.map (Hom.u sq.right)).toFunctor.obj ((G.map (Hom.u m.hom)).toFunctor.obj m.left.B) =
      (G.map (Hom.u m'.hom)).toFunctor.obj ((G.map (Hom.u sq.left)).toFunctor.obj m.left.B) := by
  have hw : Hom.u sq.left ≫ Hom.u m'.hom = Hom.u m.hom ≫ Hom.u sq.right := by
    rw [← comp_u, ← comp_u, Arrow.w]
  rw [← G_comp_obj, ← G_comp_obj, hw]

lemma G_square_map {w₀ w₁ w₂ w₃ : W} (l : w₀ ⟶ w₁) (m₁ : w₁ ⟶ w₃) (m₂ : w₀ ⟶ w₂) (r : w₂ ⟶ w₃)
    (h : l ≫ m₁ = m₂ ≫ r) {x y : G.obj w₀} (g : x ⟶ y) :
    (G.map m₁).toFunctor.map ((G.map l).toFunctor.map g) =
      eqToHom ((G_comp_obj l m₁ x).symm.trans ((congrArg (fun c => (G.map c).toFunctor.obj x) h).trans
          (G_comp_obj m₂ r x))) ≫
        (G.map r).toFunctor.map ((G.map m₂).toFunctor.map g) ≫
          eqToHom ((G_comp_obj l m₁ y).symm.trans ((congrArg (fun c => (G.map c).toFunctor.obj y) h).trans
            (G_comp_obj m₂ r y))).symm := by
  refine (conj_eqToHom_iff_heq _ _ _ ((G_comp_obj l m₁ y).symm.trans
    ((congrArg (fun c => (G.map c).toFunctor.obj y) h).trans (G_comp_obj m₂ r y)))).2 ?_
  have e1 := G_map_comp_hom (G := G) l m₁ g
  have e2 := G_map_comp_hom (G := G) m₂ r g
  rw [conj_eqToHom_iff_heq'] at e1 e2
  exact e1.symm.trans ((congr_arg_heq (fun c => (G.map c).toFunctor.map g) h).trans e2)

lemma comp_eqToHom_self {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) (h : Y = Y) :
    f ≫ eqToHom h = f := by simp

lemma eqToHom_eqToHom_map {C D : Type*} [Category C] [Category D] (Φ : C ⥤ D) {x y : C}
    {a b : D} (p : a = b) (q : b = Φ.obj x) (r : x = y) :
    eqToHom p ≫ eqToHom q ≫ Φ.map (eqToHom r) = eqToHom (p.trans (q.trans (congrArg Φ.obj r))) := by
  subst r; subst q; subst p; simp

lemma chain4b {C D : Type*} [Category C] [Category D] (Φ : C ⥤ D) {x y : C} {a b c c' d : D}
    (p : a = b) (q : b = Φ.obj x) (r : x = y) (s : Φ.obj y = c) (rest : c ⟶ d) (t : a = c')
    (t' : c' = c) :
    eqToHom p ≫ eqToHom q ≫ Φ.map (eqToHom r) ≫ eqToHom s ≫ rest =
      eqToHom t ≫ eqToHom t' ≫ rest := by
  subst r; subst q; subst p; subst s; subst t'; simp

lemma heq_H1 {C D : Type*} [Category C] [Category D] (Φ : C ⥤ D) {a : D} {x y : C}
    (f : a ⟶ Φ.obj x) (p : x = y) {c d : D} (q : Φ.obj y = c) (q' : c = d) :
    (f ≫ Φ.map (eqToHom p) ≫ eqToHom q) ≫ eqToHom q' ≍ f := by
  subst p; subst q; subst q'; simp

lemma heq_H2 {C : Type*} [Category C] {a b c d e f' : C} (s : a = b) (t : b = c) (g : c ⟶ d)
    (t' : d = e) (t'' : e = f') : eqToHom s ≫ (eqToHom t ≫ g ≫ eqToHom t') ≫ eqToHom t'' ≍ g := by
  subst s; subst t; subst t'; subst t''; simp

lemma heq_H3 {C : Type*} [Category C] {a b c d e f' g k : C} (e1 : a = b) (e2 : b = c)
    (e3 : c = d) (e4 : d = e) (X : e ⟶ f') (e5 : f' = g) (e6 : g = f') (Y : f' ⟶ k) :
    eqToHom e1 ≫ eqToHom e2 ≫ (eqToHom e3 ≫ (eqToHom e4 ≫ X) ≫ eqToHom e5) ≫ eqToHom e6 ≫ Y ≍
      X ≫ Y := by
  subst e1; subst e2; subst e3; subst e4; subst e5; simp

lemma heq_H4 {C D : Type*} [Category C] [Category D] (Φ : C ⥤ D) {x y z : C} {a k : D}
    (e : a = Φ.obj x) (p : x = y) (g : y ⟶ z) (h : Φ.obj z ⟶ k) :
    eqToHom e ≫ Φ.map (eqToHom p ≫ g) ≫ h ≍ Φ.map g ≫ h := by
  subst p; subst e; simp

/-- **The transport of `B` along an arrow**: `(m : P → Q) ↦ (Q.A, Q.w, G(m.u) P.B)`. -/
def RFun : Arrow (Obj F G) ⥤ Obj F G where
  obj m := ⟨m.right.w, m.right.A, (G.map (Hom.u m.hom)).toFunctor.obj m.left.B⟩
  map {m m'} sq := ⟨Hom.u (X := m.right) (Y := m'.right) sq.right,
    Hom.a (X := m.right) (Y := m'.right) sq.right,
    eqToHom (hR sq) ≫ (G.map (Hom.u m'.hom)).toFunctor.map (Hom.b sq.left)⟩
  map_id m := by
    refine hom_ext' _ _ rfl (by simp [id_a]) ?_
    exact eqToHom_eqToHom_map (G.map (Hom.u m.hom)).toFunctor _ _ (G_id_obj m.left.w m.left.B)
  map_comp {m m' m''} sq sq' := by
    refine hom_ext' _ _ rfl (by exact comp_eqToHom_self _ _) ?_
    change eqToHom _ ≫ eqToHom _ ≫ (G.map (Hom.u m''.hom)).toFunctor.map
        (eqToHom _ ≫ (G.map (Hom.u sq'.left)).toFunctor.map (Hom.b sq.left) ≫ Hom.b sq'.left) =
      eqToHom _ ≫ (G.map (Hom.u sq'.right)).toFunctor.map
        (eqToHom _ ≫ (G.map (Hom.u m'.hom)).toFunctor.map (Hom.b sq.left)) ≫
          eqToHom _ ≫ (G.map (Hom.u m''.hom)).toFunctor.map (Hom.b sq'.left)
    have hsq : Hom.u sq'.left ≫ Hom.u m''.hom = Hom.u m'.hom ≫ Hom.u sq'.right := by
      rw [← comp_u, ← comp_u, Arrow.w]
    simp only [Functor.map_comp, eqToHom_map, Category.assoc]
    rw [G_square_map _ _ _ _ hsq]
    simp only [Category.assoc]
    exact chain4b (G.map (Hom.u m''.hom)).toFunctor _ _ _ _ _ _ _

/-- `RFun ⟶ target`: `(1, 1, m.b) : (Q.A, Q.w, G(m.u) P.B) ⟶ Q`. -/
def rToRight : RFun (F := F) (G := G) ⟶ Arrow.rightFunc where
  app m := ⟨𝟙 _, eqToHom (F_id_obj _ _).symm,
    eqToHom (G_id_obj _ _) ≫ Hom.b (X := m.left) (Y := m.right) m.hom⟩
  naturality {m m'} sq := by
    have hsq : Hom.u sq.left ≫ Hom.u m'.hom = Hom.u m.hom ≫ Hom.u sq.right := by
      rw [← comp_u, ← comp_u, Arrow.w]
    refine hom_ext' _ _ (by change Hom.u sq.right ≫ 𝟙 _ = 𝟙 _ ≫ Hom.u sq.right; simp) ?_ ?_
    · apply eq_of_heq
      dsimp only [RFun, Arrow.rightFunc, Comma.snd]
      simp only [comp_a, F_map_id_hom]
      exact (heq_H1 (F.map (Hom.u sq.right).op).toFunctor _ _ _ _).trans
        (heq_H2 (C := F.obj (op m.right.w)) _ _ _ _ _).symm
    · apply eq_of_heq
      dsimp only [RFun, Arrow.rightFunc, Comma.snd]
      simp only [comp_b, G_map_id_hom]
      have key := congr_arg_heq (fun f => Hom.b f) (Arrow.w sq)
      simp only [comp_b] at key
      exact (heq_H3 _ _ _ _ _ _ _ _).trans ((eqToHom_comp_heq _ _).symm.trans
        (key.trans ((eqToHom_comp_heq _ _).trans
          (heq_H4 (G.map (Hom.u sq.right)).toFunctor _ _ _ _).symm)))

end RFun

/-! ### Natural transformations of lift functors -/

section LiftNat

variable {n : ℕ} {J : Type w} [SmallCategory J] {c : ComposableArrows W n}

/-- A transformation of functors `J × [n] ⥤ 𝒬` over `c` with components over identities. -/
def liftNat {Γ Γ' : J × Fin (n + 1) ⥤ Obj F G}
    (h : Γ ⋙ proj F G = CategoryTheory.Prod.snd _ _ ⋙ c)
    (h' : Γ' ⋙ proj F G = CategoryTheory.Prod.snd _ _ ⋙ c) (τ : Γ ⟶ Γ')
    (hτ : ∀ x, Hom.u (τ.app x) = eqToHom ((Functor.congr_obj h x).trans
      (Functor.congr_obj h' x).symm)) :
    liftFun Γ h ⟶ liftFun Γ' h' where
  app j := ⟨(Functor.curry.map τ).app j, fun i => hτ (j, i)⟩
  naturality j j' f := Subtype.ext ((Functor.curry.map τ).naturality f)

lemma liftFun_comp_eq {K : Type w} [SmallCategory K] (P : J ⥤ K) (Γ : K × Fin (n + 1) ⥤ Obj F G)
    (h : Γ ⋙ proj F G = CategoryTheory.Prod.snd _ _ ⋙ c)
    (h' : (P.prod (𝟭 _) ⋙ Γ) ⋙ proj F G = CategoryTheory.Prod.snd _ _ ⋙ c) :
    liftFun (P.prod (𝟭 _) ⋙ Γ) h' = P ⋙ liftFun Γ h := by
  refine functor_eq_of_comp_eq (forget (proj F G) c) (forget_injective (proj F G) c) ?_
  change Functor.curry.obj (P.prod (𝟭 _) ⋙ Γ) = P ⋙ Functor.curry.obj Γ
  rw [← uncurry_comp_curry, Functor.curry_obj_uncurry_obj]

lemma liftFun_forget_eq (h : Functor.uncurry.obj (forget (proj F G) c) ⋙ proj F G =
      CategoryTheory.Prod.snd _ _ ⋙ c) :
    liftFun (Functor.uncurry.obj (forget (proj F G) c)) h = 𝟭 _ := by
  refine functor_eq_of_comp_eq (forget (proj F G) c) (forget_injective (proj F G) c) ?_
  change Functor.curry.obj (Functor.uncurry.obj (forget (proj F G) c)) = forget (proj F G) c
  rw [Functor.curry_obj_uncurry_obj]

end LiftNat


lemma heq_L1 {C D : Type*} [Category C] [Category D] (Φ : C ⥤ D) {a : D} {x y y' : C}
    (f : a ⟶ Φ.obj x) (g : x ⟶ y) (p : y = y') {c d : D} (q : Φ.obj y' = c) (q' : c = d) :
    (f ≫ Φ.map (g ≫ eqToHom p) ≫ eqToHom q) ≫ eqToHom q' ≍ f ≫ Φ.map g := by
  subst p; subst q; subst q'; simp

lemma heq_L1' {C D : Type*} [Category C] [Category D] (Φ : C ⥤ D) {a : D} {x y : C}
    (f : a ⟶ Φ.obj x) (g : x ⟶ y) {c : D} (q : Φ.obj y = c) :
    f ≫ Φ.map g ≫ eqToHom q ≍ f ≫ Φ.map g := by
  subst q; simp

lemma heq_L2 {C₁ C₂ C₃ C₄ : Type*} [Category C₁] [Category C₂] [Category C₃] [Category C₄]
    (Φ₁ : C₁ ⥤ C₂) (Φ₂ : C₂ ⥤ C₃) (Φ₃ : C₃ ⥤ C₄) (Ψ : C₁ ⥤ C₄) (hΦ : Φ₁ ⋙ Φ₂ ⋙ Φ₃ = Ψ)
    {a : C₄} {y y' : C₁} (f : a ⟶ Ψ.obj y) (p : Ψ.obj y = Φ₃.obj (Φ₂.obj (Φ₁.obj y))) (g : y ⟶ y')
    {z : C₂} {z' : C₃} {t : C₄} (q : Φ₁.obj y' = z) (r : Φ₂.obj z = z') (s : Φ₃.obj z' = t) :
    (f ≫ eqToHom p) ≫ Φ₃.map (Φ₂.map (Φ₁.map g ≫ eqToHom q) ≫ eqToHom r) ≫ eqToHom s ≍
      f ≫ Ψ.map g := by
  subst hΦ; subst q; subst r; subst s; simp

lemma heq_L3 {C D : Type*} [Category C] [Category D] (Φ : C ⥤ D) {x x' y : C} {a b : D}
    (e₁ : a = b) (e₂ : b = Φ.obj x) (p : x = x') (g : x' ⟶ y) {c : D} (q : Φ.obj y = c) :
    eqToHom e₁ ≫ eqToHom e₂ ≫ Φ.map (eqToHom p ≫ g) ≫ eqToHom q ≍ Φ.map g := by
  subst p; subst e₁; subst e₂; subst q; simp

lemma heq_L4 {C D E : Type*} [Category C] [Category D] [Category E] (Φ : C ⥤ D) (Ψ : E ⥤ D)
    {x x' : C} {u u' v : E} {a : D} (e₁ : a = Φ.obj x) (p : x = x') (e₂ : Φ.obj x' = Ψ.obj u)
    (q : u = u') (g : u' ⟶ v) :
    eqToHom e₁ ≫ Φ.map (eqToHom p) ≫ eqToHom e₂ ≫ Ψ.map (eqToHom q ≫ g) ≍ Ψ.map g := by
  subst p; subst q; subst e₁
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
  exact eqToHom_comp_heq (Ψ.map g) e₂

lemma heq_of_functor_eq {C D : Type*} [Category C] [Category D] {Φ Ψ : C ⥤ D} (h : Φ = Ψ)
    {x y : C} (g : x ⟶ y) : Φ.map g ≍ Ψ.map g := by
  subst h; rfl

/-! ### The zigzag `P ⟶ 𝟭`, `P ⟶ t ⋙ s` on `Lifts(σ)` -/

section Zigzag

variable {n : ℕ} (σ : ComposableArrows W n)

/-- `(X, i) ↦ (X₀ → X_i)`. -/
def AF : LiftObj (proj F G) σ × Fin (n + 1) ⥤ Arrow (Obj F G) where
  obj p := Arrow.mk ((ch p.1).map (homOfLE (Fin.zero_le p.2)))
  map {p q} f := Arrow.homMk ((chm f.1).app 0) ((chm f.1).app p.2 ≫ (ch q.1).map f.2) (by
    change (chm f.1).app 0 ≫ (ch q.1).map _ =
      (ch p.1).map _ ≫ (chm f.1).app p.2 ≫ (ch q.1).map f.2
    rw [← Category.assoc, (chm f.1).naturality, Category.assoc, ← Functor.map_comp]
    rfl)
  map_id p := by
    ext
    · rfl
    · change 𝟙 _ ≫ (ch p.1).map (𝟙 p.2) = 𝟙 _
      simp
  map_comp {p q r} f g := by
    ext
    · rfl
    · change ((chm f.1).app p.2 ≫ (chm g.1).app p.2) ≫ (ch r.1).map (f.2 ≫ g.2) =
        ((chm f.1).app p.2 ≫ (ch q.1).map f.2) ≫ (chm g.1).app q.2 ≫ (ch r.1).map g.2
      rw [Functor.map_comp, Category.assoc, Category.assoc, ← Category.assoc ((chm g.1).app p.2),
        ← (chm g.1).naturality]
      simp

lemma AF_right : AF (F := F) (G := G) σ ⋙ Arrow.rightFunc =
    Functor.uncurry.obj (forget (proj F G) σ) := rfl

lemma eqToHom_chain_u {C : Type*} [Category C] {a b c d e : C} (p : a = b) (q : b = c) (g : c ⟶ d)
    (r : d = e) (p' : a = c) :
    eqToHom p ≫ eqToHom q ≫ g ≫ eqToHom r = eqToHom p' ≫ g ≫ eqToHom r := by
  subst p; subst q; simp

/-- `Γ_P = AF ⋙ RFun`: `(X, i) ↦ (A_i, w_i, G(w₀ → w_i) B₀)` along `X`'s own arrows. -/
abbrev GammaP : LiftObj (proj F G) σ × Fin (n + 1) ⥤ Obj F G := AF σ ⋙ RFun

lemma GammaP_proj : GammaP σ ⋙ proj F G = CategoryTheory.Prod.snd _ _ ⋙ σ :=
  CategoryTheory.Functor.ext (fun p => hw p.1 p.2) fun p q f => by
    change Hom.u ((chm f.1).app p.2) ≫ Hom.u ((ch q.1).map f.2) = _
    rw [liftHom_u, hmap]
    exact eqToHom_chain_u _ _ _ _ _

lemma forget_proj : Functor.uncurry.obj (forget (proj F G) σ) ⋙ proj F G =
    CategoryTheory.Prod.snd _ _ ⋙ σ := by
  rw [← AF_right, Functor.assoc]
  exact CategoryTheory.Functor.ext (fun p => hw p.1 p.2) fun p q f => by
    change Hom.u ((chm f.1).app p.2) ≫ Hom.u ((ch q.1).map f.2) = _
    rw [liftHom_u, hmap]
    exact eqToHom_chain_u _ _ _ _ _

/-- **`P : Lifts(σ) ⥤ Lifts(σ)`**: keep the `A`-sequence, transport `B₀` along the lift. -/
def PLift : LiftObj (proj F G) σ ⥤ LiftObj (proj F G) σ := liftFun (GammaP σ) (GammaP_proj σ)

/-- **`P ⟶ 𝟭`**, by the composite transition maps of the `B`-sequence. -/
def alphaLift : PLift (F := F) (G := G) σ ⟶ 𝟭 _ :=
  liftNat (GammaP_proj σ) (forget_proj σ) (Functor.whiskerLeft (AF σ) rToRight)
      (fun _ => (eqToHom_refl _ _).symm) ≫
    eqToHom (liftFun_forget_eq (forget_proj σ))

/-- `Γ_{st} = (t × 1) ⋙ Psi`. -/
abbrev GammaST : LiftObj (proj F G) σ × Fin (n + 1) ⥤ Obj F G := (tLift σ).prod (𝟭 _) ⋙ Psi σ

lemma GammaST_proj : GammaST (F := F) (G := G) σ ⋙ proj F G = CategoryTheory.Prod.snd _ _ ⋙ σ :=
  rfl

variable {σ}

lemma betaA (X : LiftObj (proj F G) σ) (i : Fin (n + 1)) :
    (F.map (Hom.u ((ch X).map (homOfLE (Fin.le_last i)))).op).toFunctor.obj
        ((ch X).obj (Fin.last n)).A =
      (F.map (eqToHom (hw X i)).op).toFunctor.obj
        ((TA σ i).obj ((castF (hw X (Fin.last n))).obj ((ch X).obj (Fin.last n)).A)) := by
  rw [hmap, F_comp_obj, F_comp_obj, Category.assoc]

lemma betaB (X : LiftObj (proj F G) σ) (i : Fin (n + 1)) :
    (G.map (eqToHom (hw X i))).toFunctor.obj
        ((G.map (Hom.u ((ch X).map (homOfLE (Fin.zero_le i))))).toFunctor.obj ((ch X).obj 0).B) =
      (TB σ i).obj ((castG (hw X 0)).obj ((ch X).obj 0).B) := by
  rw [← G_comp_obj, ← G_comp_obj, hmap]
  simp

lemma functorE (X : LiftObj (proj F G) σ) (i : Fin (n + 1)) :
    castF (hw X (Fin.last n)) ⋙ TA σ i ⋙ (F.map (eqToHom (hw X i)).op).toFunctor =
      (F.map (Hom.u ((ch X).map (homOfLE (Fin.le_last i)))).op).toFunctor := by
  rw [hmap]
  simp only [op_comp, Functor.map_comp, Cat.Hom.comp_toFunctor]
  rfl

lemma functorB (Y : LiftObj (proj F G) σ) (j : Fin (n + 1)) :
    (G.map (Hom.u ((ch Y).map (homOfLE (Fin.zero_le j))))).toFunctor ⋙
        (G.map (eqToHom (hw Y j))).toFunctor = castG (hw Y 0) ⋙ TB σ j := by
  rw [← Cat.Hom.comp_toFunctor, ← Cat.Hom.comp_toFunctor, ← G.map_comp, ← G.map_comp, hmap]
  simp

lemma mr_eq {X Y : LiftObj (proj F G) σ} (α : X ⟶ Y) {i j : Fin (n + 1)} (g : i ⟶ j) :
    ((chm α).app i ≫ (ch Y).map g) ≫ (ch Y).map (homOfLE (Fin.le_last j)) =
      (ch X).map (homOfLE (Fin.le_last i)) ≫ (chm α).app (Fin.last n) := by
  rw [Category.assoc, ← Functor.map_comp, (chm α).naturality]
  rfl

variable (σ)

/-- The components of `P ⟶ t ⋙ s` on grids. -/
def tauB : GammaP (F := F) (G := G) σ ⟶ GammaST σ where
  app p := ⟨eqToHom (hw p.1 p.2),
    Hom.a ((ch p.1).map (homOfLE (Fin.le_last p.2))) ≫ eqToHom (betaA p.1 p.2),
    eqToHom (betaB p.1 p.2)⟩
  naturality p q f := by
    rcases p with ⟨X, i⟩
    rcases q with ⟨Y, j⟩
    rcases f with ⟨α, g⟩
    refine hom_ext' _ _ ?_ ?_ ?_
    · change (Hom.u ((chm α).app i) ≫ Hom.u ((ch Y).map g)) ≫ eqToHom (hw Y j) =
        eqToHom (hw X i) ≫ σ.map g
      rw [liftHom_u, hmap]
      simp
    · apply eq_of_heq
      dsimp only [GammaP, GammaST, RFun, AF, Psi, Functor.comp_map, Functor.prod_map, tLift, tAmap,
        tBmap]
      simp only [comp_a]
      refine (heq_L1 _ _ _ _ _ _).trans ((heq_L1' _ _ _ _).symm.trans
        ((congr_arg_heq (fun f => Hom.a f) (mr_eq α g)).trans ((heq_L1' _ _ _ _).trans
          (heq_L2 _ _ _ _ (functorE X i) _ _ _ _ _ _).symm)))
    · apply eq_of_heq
      dsimp only [GammaP, GammaST, RFun, AF, Psi, Functor.comp_map, Functor.prod_map, tLift, tAmap,
        tBmap]
      simp only [comp_b]
      refine (heq_L3 _ _ _ _ _ _).trans (HEq.trans ?_ (heq_L4 _ _ _ _ _ _ _).symm)
      exact heq_of_functor_eq (functorB Y j) _

/-- **`P ⟶ t ⋙ s`**, by the composite transition maps of the `A`-sequence. -/
def betaLift : PLift (F := F) (G := G) σ ⟶ tLift σ ⋙ sLift σ :=
  liftNat (GammaP_proj σ) (GammaST_proj σ) (tauB σ) (fun _ => rfl) ≫
    eqToHom (liftFun_comp_eq (tLift σ) (Psi σ) (Psi_proj σ) (GammaST_proj σ))

lemma TA_last_castF (h : σ.obj (Fin.last n) = σ.obj (Fin.last n)) :
    TA σ (Fin.last n) ⋙ castF (F := F) h = 𝟭 _ := by
  have e : σ.map (homOfLE (Fin.le_last (Fin.last n))) = 𝟙 _ := by
    rw [← σ.map_id]; rfl
  have e' : F.map (σ.map (homOfLE (Fin.le_last (Fin.last n)))).op ≫ F.map (eqToHom h.symm).op =
      𝟙 _ := by
    rw [e, eqToHom_refl, op_id, F.map_id, Category.id_comp]
  exact (Cat.Hom.comp_toFunctor _ _).symm.trans (congrArg Cat.Hom.toFunctor e')

lemma TB_zero_castG (h : σ.obj 0 = σ.obj 0) :
    TB σ 0 ⋙ castG (G := G) h = 𝟭 _ := by
  have e : σ.map (homOfLE (Fin.zero_le (0 : Fin (n + 1)))) = 𝟙 _ := by
    rw [← σ.map_id]; rfl
  have e' : G.map (σ.map (homOfLE (Fin.zero_le (0 : Fin (n + 1))))) ≫ G.map (eqToHom h) = 𝟙 _ := by
    rw [e, eqToHom_refl, G.map_id, Category.id_comp]
  exact (Cat.Hom.comp_toFunctor _ _).symm.trans (congrArg Cat.Hom.toFunctor e')

lemma eq_conj_of_heq {C : Type*} [Category C] {a b a' b' : C} (f : a ⟶ b) (T : a' ⟶ b')
    (p : b = b') (q : a = a') (h : f ≍ T) : f ≫ eqToHom p = eqToHom q ≫ T := by
  subst p; subst q; simp [eq_of_heq h]

lemma heq_L5 {C D E : Type*} [Category C] [Category D] [Category E] (Φ₁ : C ⥤ D) (Φ₂ : D ⥤ E)
    (Ψ : C ⥤ E) (hΦ : Φ₁ ⋙ Φ₂ = Ψ) {y y' : C} (g : y ⟶ y') {z : D} {t : E}
    (q : Φ₁.obj y' = z) (r : Φ₂.obj z = t) :
    Φ₂.map (Φ₁.map g ≫ eqToHom q) ≫ eqToHom r ≍ Ψ.map g := by
  subst hΦ; subst q; subst r; simp

lemma heq_L6 {C D E : Type*} [Category C] [Category D] [Category E] (Φ₁ : C ⥤ D) (Φ₂ : D ⥤ E)
    (Ψ : C ⥤ E) (hΦ : Φ₁ ⋙ Φ₂ = Ψ) {y y' : C} (g : y ⟶ y') {z : D} {t : E}
    (q : z = Φ₁.obj y) (r : t = Φ₂.obj z) :
    eqToHom r ≫ Φ₂.map (eqToHom q ≫ Φ₁.map g) ≍ Ψ.map g := by
  subst hΦ; subst q; subst r; simp

/-- **`𝟭 ⟶ s ⋙ t`** (componentwise identities up to the strict functor laws). -/
def gammaLift : 𝟭 (Fib (F := F) (G := G) σ) ⟶ sLift σ ⋙ tLift σ where
  app p := (eqToHom (Functor.congr_obj (TA_last_castF σ _) p.1).symm,
    eqToHom (Functor.congr_obj (TB_zero_castG σ _) p.2).symm)
  naturality p q f := by
    refine Prod.ext ?_ ?_
    · refine eq_conj_of_heq f.1 (tAmap ((sLift σ).map f) (Fin.last n))
        (Functor.congr_obj (TA_last_castF σ (hw ((sLift σ).obj q) (Fin.last n))) q.1).symm
        (Functor.congr_obj (TA_last_castF σ (hw ((sLift σ).obj p) (Fin.last n))) p.1).symm ?_
      exact (heq_of_functor_eq (TA_last_castF σ _) f.1).symm.trans
        (heq_L5 _ _ _ rfl _ _ _).symm
    · refine eq_conj_of_heq f.2 (tBmap ((sLift σ).map f) 0)
        (Functor.congr_obj (TB_zero_castG σ (hw ((sLift σ).obj q) 0)) q.2).symm
        (Functor.congr_obj (TB_zero_castG σ (hw ((sLift σ).obj p) 0)) p.2).symm ?_
      exact (heq_of_functor_eq (TB_zero_castG σ _) f.2).symm.trans
        (heq_L6 _ _ _ rfl _ _ _).symm

end Zigzag

/-! ### Weakness of `N s` in every outer degree, and of `χ` -/

section Weak

variable (F G) (n : ℕ)

/-- `∐_{w₀ → ⋯ → w_n} F(w_n) × G(w₀)`, as a disjoint union of categories. -/
abbrev Cn : Type w := Σ σ : ComposableArrows W n, Fib (F := F) (G := G) σ

/-- **`s_n : ∐ F(w_n) × G(w₀) ⥤ 𝓛_n(π)`.** -/
def sN : Cn F G n ⥤ liftGrid (proj F G) n := Sigma.desc fun σ => sLift σ ⋙ Sigma.incl σ

/-- Endpoint evaluation `𝓛_n(π) ⥤ ∐ F(w_n) × G(w₀)`. -/
def tN : liftGrid (proj F G) n ⥤ Cn F G n := Sigma.desc fun σ => tLift σ ⋙ Sigma.incl σ

/-- `P` on all summands. -/
def PN : liftGrid (proj F G) n ⥤ liftGrid (proj F G) n :=
  Sigma.desc fun σ => PLift σ ⋙ Sigma.incl σ

def alphaN : PN F G n ⟶ 𝟭 _ :=
  Sigma.natTrans fun σ => Functor.whiskerRight (alphaLift σ) (Sigma.incl σ)

def betaN : PN F G n ⟶ tN F G n ⋙ sN F G n :=
  Sigma.natTrans fun σ => Functor.whiskerRight (betaLift σ) (Sigma.incl σ)

def gammaN : 𝟭 (Cn F G n) ⟶ sN F G n ⋙ tN F G n :=
  Sigma.natTrans fun σ => Functor.whiskerRight (gammaLift σ)
    (Sigma.incl (C := fun σ : ComposableArrows W n => Fib (F := F) (G := G) σ) σ)

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA in
/-- **`N s_n` is a weak equivalence**: `t s ⟵ P ⟶ 1` and `1 ⟶ s t` are natural. -/
theorem sN_weak : SSetW.IsWeakEquivalence (nerveMap (sN F G n)) := by
  have hP : SSetW.IsWeakEquivalence (nerveMap (PN F G n)) :=
    (nerveMap_weak_iff_of_natTrans (alphaN F G n)).2 (SSetW.isWeakEquivalence_id _)
  have hts : SSetW.IsWeakEquivalence (nerveMap (tN F G n ⋙ sN F G n)) :=
    nerveMap_weak_of_natTrans (betaN F G n) hP
  have hst : SSetW.IsWeakEquivalence (nerveMap (sN F G n ⋙ tN F G n)) :=
    nerveMap_weak_of_natTrans (gammaN F G n) (SSetW.isWeakEquivalence_id _)
  unfold SSetW.IsWeakEquivalence at hts hst ⊢
  rw [nerveMap_comp, CategoryTheory.Functor.map_comp, TopCat.hom_comp] at hts hst
  exact IsWeakHomotopyEquivalence.of_comp_of_comp hst hts

/-- The identification of the bar column with `N(∐ F(w_n) × G(w₀))`. -/
def colMap : barCol F G n ⟶ nerve (Cn F G n) where
  app m := TypeCat.ofHom fun e => e.2.1.prod' e.2.2 ⋙
    Sigma.incl (C := fun σ : ComposableArrows W n => Fib (F := F) (G := G) σ) e.1
  naturality _ _ _ := by ext; rfl

lemma colMap_bijective (m : SimplexCategoryᵒᵖ) :
    Function.Bijective ((colMap F G n).app m) := by
  let e₁ : E F G n m.unop.len ≃ Σ σ : ComposableArrows W n,
      ComposableArrows (Fib (F := F) (G := G) σ) m.unop.len :=
    Equiv.sigmaCongrRight fun σ =>
      { toFun := fun p => p.1.prod' p.2
        invFun := fun z => (z ⋙ CategoryTheory.Prod.fst _ _, z ⋙ CategoryTheory.Prod.snd _ _)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have : ⇑((colMap F G n).app m) = (SigmaChain.equiv m.unop.len).symm ∘ e₁ := by
    funext e; rfl
  rw [this]
  exact (SigmaChain.equiv m.unop.len).symm.bijective.comp e₁.bijective

theorem colMap_isIso : IsIso (colMap F G n) := by
  have : ∀ m, IsIso ((colMap F G n).app m) := fun m =>
    (isIso_iff_bijective _).2 (colMap_bijective F G n m)
  exact NatIso.isIso_of_isIso_app _

lemma chiBis_app (N : SimplexCategoryᵒᵖ) :
    (chiBis F G).app N = colMap F G N.unop.len ≫ nerveMap (sN F G N.unop.len) := by
  ext M e
  rfl

/-- **`N s` is a weak equivalence in every outer degree.** -/
theorem chiBis_app_weak (N : SimplexCategoryᵒᵖ) :
    SSetW.IsWeakEquivalence ((chiBis F G).app N) := by
  rw [chiBis_app]
  exact (@SSetW.isWeakEquivalence_of_isIso _ _ (colMap F G N.unop.len)
    (colMap_isIso F G N.unop.len)).comp (sN_weak F G _)

/-- **`χ` is a weak equivalence**, with no
fiber or saturation assumption on `F`, `G`. -/
theorem chi_weak : SSetW.IsWeakEquivalence (chi F G) :=
  (StableAdams.GammaSpaceHomotopyTheory.Diagonal.diag_weakEquivalence_of_levelwise (chiBis F G)
    (chiBis_app_weak F G)).comp (rho_weak (proj F G))

end Weak

end StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.TwoSidedBar
