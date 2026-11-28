module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.Degreewise
public import StableAdams.AlgebraicTopology.GammaSpace.Basic
public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.Basic
import Aesop.Main
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Parameterized roofs and bar constructions

For a simplicial category `C` (in the
application `C = 𝓜_cf`) with a wide subcategory `W` satisfying two-out-of-three and classes
`TF, TC ⊆ W` (trivial fibrations and trivial cofibrations):

* `SX TF X`: trivial fibrations `p : U → X`, all maps over `X`; `TY TC Y`: trivial cofibrations
  `j : Y → V`, all maps under `Y`; their arrows lie in `W` (`SX.weak`, `TY.weak`), `1_X` is
  terminal in `S_X` and `1_Y` initial in `T_Y`;
* `K q : S_Xᵒᵖ × T_Y ⥤ Type`, `K_q(U,V) = 𝓜(U,V)_q`, acting by `f ↦ b f a` with constant
  simplices;
* `Roof q X Y` (`Z_q(X,Y)`): roofs `X ←p U →f V ←j Y` with `f ∈ 𝓜(U,V)_q`; arrows `(a, b)` with
  `p' a = p`, `b j = j'`, `b f = f' a` (both vertical arrows point down);
* `r q : N Z_q ⟶ H(C_q, W_q)(X, Y)`: reduce an `n`-chain of roofs to the normalized width-`n`
  hammock `X ← U → V ← Y`;
* `z`: `f ↦` the chain of identity roofs on `X ←1 X →f Y ←1 Y`, with `r_q (z f) = e f`
  (`r_z_eq_e`), the exact equality `diag r_q ∘ z = e` in every degree.
* `Bar.bar I F` (`𝖡(I,F)`): `𝖡(I,F)_{n,m} = ∐_{i₀ → ⋯ → i_n} F(i₀)_m`, with first face applying
  `F` and the others composing or deleting index arrows, and `Bar.real` its diagonal `𝖻(I,F)`.

No weak comparison or model structure on `C_q` is asserted.
-/

open CategoryTheory Limits Opposite Simplicial SimplicialCategory MorphismProperty

universe v u w w'

namespace StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock Quiver

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-! ### `S_X` and `T_Y` -/

/-- The objects of `Over X` whose structure map lies in `TF`. -/
def overProp (TF : MorphismProperty C) (X : C) : ObjectProperty (Over X) := fun A => TF A.hom

/-- The objects of `Under Y` whose structure map lies in `TC`. -/
def underProp (TC : MorphismProperty C) (Y : C) : ObjectProperty (Under Y) := fun B => TC B.hom

/-- `S_X`: trivial fibrations `p : U → X`, all maps over `X`. -/
abbrev SX (TF : MorphismProperty C) (X : C) : Type (max u v) := (overProp TF X).FullSubcategory

/-- `T_Y`: trivial cofibrations `j : Y → V`, all maps under `Y`. -/
abbrev TY (TC : MorphismProperty C) (Y : C) : Type (max u v) := (underProp TC Y).FullSubcategory

variable {W TF TC : MorphismProperty C} {X Y : C}

/-- The arrows of `S_X` are weak, by two-out-of-three. -/
lemma SX.weak [W.HasTwoOutOfThreeProperty] (hTF : TF ≤ W) {A B : SX TF X} (a : A ⟶ B) :
    W a.hom.left :=
  W.of_postcomp _ _ (hTF _ B.property) (by rw [Over.w a.hom]; exact hTF _ A.property)

/-- The arrows of `T_Y` are weak, by two-out-of-three. -/
lemma TY.weak [W.HasTwoOutOfThreeProperty] (hTC : TC ≤ W) {A B : TY TC Y} (b : A ⟶ B) :
    W b.hom.right :=
  W.of_precomp _ _ (hTC _ A.property) (by rw [Under.w b.hom]; exact hTC _ B.property)

/-- `1_X ∈ S_X`. -/
def SX.one [TF.ContainsIdentities] (X : C) : SX TF X := ⟨Over.mk (𝟙 X), TF.id_mem X⟩

/-- `1_Y ∈ T_Y`. -/
def TY.one [TC.ContainsIdentities] (Y : C) : TY TC Y := ⟨Under.mk (𝟙 Y), TC.id_mem Y⟩

/-- `1_X` is terminal in `S_X`. -/
def SX.isTerminal [TF.ContainsIdentities] (X : C) : IsTerminal (SX.one (TF := TF) X) :=
  IsTerminal.ofUniqueHom
    (fun A => ObjectProperty.homMk (Over.homMk A.obj.hom (Category.comp_id _)))
    (fun A a => by
      ext
      exact (Category.comp_id _).symm.trans (Over.w a.hom))

/-- `1_Y` is initial in `T_Y`. -/
def TY.isInitial [TC.ContainsIdentities] (Y : C) : IsInitial (TY.one (TC := TC) Y) :=
  IsInitial.ofUniqueHom
    (fun B => ObjectProperty.homMk (Under.homMk B.obj.hom (Category.id_comp _)))
    (fun B b => by
      ext
      exact (Category.id_comp _).symm.trans (Under.w b.hom))

/-! ### The functors `K_q` -/

variable (TF TC X Y) in
/-- `K_q : S_Xᵒᵖ × T_Y ⥤ Type`, `K_q(U, V) = 𝓜(U, V)_q`, acting by `f ↦ b f a` (constant
simplices `a`, `b`). -/
noncomputable def K (q : ℕ) : (SX TF X)ᵒᵖ × TY TC Y ⥤ Type v where
  obj P := (degF (C := C) q).obj P.1.unop.obj.left ⟶ (degF (C := C) q).obj P.2.obj.right
  map {P P'} m := TypeCat.ofHom fun f =>
    ((degF (C := C) q).map m.1.unop.hom.left ≫ f ≫ (degF (C := C) q).map m.2.hom.right :
      (degF (C := C) q).obj P'.1.unop.obj.left ⟶ (degF (C := C) q).obj P'.2.obj.right)
  map_id P := by
    ext f
    change (degF (C := C) q).map (𝟙 _) ≫ f ≫ (degF (C := C) q).map (𝟙 _) = f
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  map_comp {P P' P''} m m' := by
    ext f
    change (degF (C := C) q).map (m'.1.unop.hom.left ≫ m.1.unop.hom.left) ≫ f ≫
        (degF (C := C) q).map (m.2.hom.right ≫ m'.2.hom.right) = _
    change _ = (degF (C := C) q).map m'.1.unop.hom.left ≫ ((degF (C := C) q).map m.1.unop.hom.left ≫ f ≫
      (degF (C := C) q).map m.2.hom.right) ≫ (degF (C := C) q).map m'.2.hom.right
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]

/-! ### The roof categories `Z_q(X, Y)` -/

variable (TF TC X Y) in
/-- A roof `X ←p U →f V ←j Y` with `f ∈ 𝓜(U, V)_q`. -/
structure Roof (q : ℕ) where
  /-- the trivial fibration `p : U → X` -/
  U : SX TF X
  /-- the trivial cofibration `j : Y → V` -/
  V : TY TC Y
  /-- the `q`-simplex `f : U → V` -/
  f : (degF (C := C) q).obj U.obj.left ⟶ (degF (C := C) q).obj V.obj.right

namespace Roof

variable {q : ℕ}

/-- Arrows of roofs: `(a, b)` with `p' a = p`, `b j = j'` and `b f = f' a`. -/
@[ext]
structure Hom (r r' : Roof TF TC X Y q) where
  a : r.U ⟶ r'.U
  b : r.V ⟶ r'.V
  w : (degF (C := C) q).map a.hom.left ≫ r'.f = r.f ≫ (degF (C := C) q).map b.hom.right

instance : Category (Roof TF TC X Y q) where
  Hom := Hom
  id r := ⟨𝟙 _, 𝟙 _, by
    change (degF (C := C) q).map (𝟙 _) ≫ r.f = r.f ≫ (degF (C := C) q).map (𝟙 _)
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]⟩
  comp {r r' r''} m m' := ⟨m.a ≫ m'.a, m.b ≫ m'.b, by
    change (degF (C := C) q).map (m.a.hom.left ≫ m'.a.hom.left) ≫ r''.f =
      r.f ≫ (degF (C := C) q).map (m.b.hom.right ≫ m'.b.hom.right)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc, m'.w,
      ← Category.assoc, m.w, Category.assoc]⟩

@[simp] lemma id_a (r : Roof TF TC X Y q) : Hom.a (𝟙 r) = 𝟙 _ := rfl
@[simp] lemma id_b (r : Roof TF TC X Y q) : Hom.b (𝟙 r) = 𝟙 _ := rfl
@[simp] lemma comp_a {r r' r'' : Roof TF TC X Y q} (m : r ⟶ r') (m' : r' ⟶ r'') :
    Hom.a (m ≫ m') = m.a ≫ m'.a := rfl
@[simp] lemma comp_b {r r' r'' : Roof TF TC X Y q} (m : r ⟶ r') (m' : r' ⟶ r'') :
    Hom.b (m ≫ m') = m.b ≫ m'.b := rfl

@[ext] lemma hom_ext {r r' : Roof TF TC X Y q} {m m' : r ⟶ r'} (ha : m.a = m'.a) (hb : m.b = m'.b) :
    m = m' := Hom.ext ha hb

end Roof

/-! ### The reduction `r_q : N Z_q ⟶ H(C_q, W_q)(X, Y)` -/

section Reduction

variable [W.IsMultiplicative] [W.HasTwoOutOfThreeProperty] (hTF : TF ≤ W) (hTC : TC ≤ W)
  {q n : ℕ} (x : Fin (n + 1) ⥤ Roof TF TC X Y q)

variable (TF TC X Y q) in
/-- The `U`-row functor `Z_q ⥤ C_q`. -/
noncomputable def πU : Roof TF TC X Y q ⥤ Deg C q where
  obj r := (degF (C := C) q).obj r.U.obj.left
  map m := (degF (C := C) q).map m.a.hom.left
  map_id r := (degF (C := C) q).map_id _
  map_comp m m' := (degF (C := C) q).map_comp _ _

variable (TF TC X Y q) in
/-- The `V`-row functor `Z_q ⥤ C_q`. -/
noncomputable def πV : Roof TF TC X Y q ⥤ Deg C q where
  obj r := (degF (C := C) q).obj r.V.obj.right
  map m := (degF (C := C) q).map m.b.hom.right
  map_id r := (degF (C := C) q).map_id _
  map_comp m m' := (degF (C := C) q).map_comp _ _

include hTF in
/-- The `U`-row chain `U₀ → ⋯ → U_n` in `C_q`. -/
noncomputable def chainU : VChain (Wq W q) n where
  F := x ⋙ πU TF TC X Y q
  mem h := ⟨_, SX.weak hTF (x.map h).a, rfl⟩

include hTC in
/-- The `V`-row chain `V₀ → ⋯ → V_n` in `C_q`. -/
noncomputable def chainV : VChain (Wq W q) n where
  F := x ⋙ πV TF TC X Y q
  mem h := ⟨_, TY.weak hTC (x.map h).b, rfl⟩

/-- The backward column `X ← U` (components `p_i`). -/
noncomputable def colP : Column (VChain.const (W := Wq W q) n (toDeg q X)) (chainU hTF x) :=
  Column.bwd
    { app := fun i => (degF (C := C) q).map (x.obj i).U.obj.hom
      naturality := fun i j h => by
        change (degF (C := C) q).map (x.map h).a.hom.left ≫ (degF (C := C) q).map (x.obj j).U.obj.hom =
          (degF (C := C) q).map (x.obj i).U.obj.hom ≫ 𝟙 ((degF (C := C) q).obj X)
        rw [← CategoryTheory.Functor.map_comp, Over.w (x.map h).a.hom, Category.comp_id] }
    (fun i => ⟨_, hTF _ (x.obj i).U.property, rfl⟩)

/-- The forward column `U → V` (components `f_i`). -/
noncomputable def colF : Column (chainU hTF x) (chainV hTC x) :=
  Column.fwd
    { app := fun i => (x.obj i).f
      naturality := fun i j h => (x.map h).w }

/-- The backward column `V ← Y` (components `j_i`). -/
noncomputable def colJ : Column (chainV hTC x) (VChain.const (W := Wq W q) n (toDeg q Y)) :=
  Column.bwd
    { app := fun i => (degF (C := C) q).map (x.obj i).V.obj.hom
      naturality := fun i j h => by
        change 𝟙 ((degF (C := C) q).obj Y) ≫ (degF (C := C) q).map (x.obj j).V.obj.hom =
          (degF (C := C) q).map (x.obj i).V.obj.hom ≫ (degF (C := C) q).map (x.map h).b.hom.right
        rw [← CategoryTheory.Functor.map_comp, Under.w (x.map h).b.hom, Category.id_comp] }
    (fun i => ⟨_, hTC _ (x.obj i).V.property, rfl⟩)

/-- The unnormalized width-`n` hammock `X ← U → V ← Y` of a chain of roofs. -/
noncomputable def rawWord : HammockWord (W := Wq W q) n (toDeg q X) (toDeg q Y) :=
  ((Path.nil.cons (colP hTF x)).cons (colF hTF hTC x)).cons (colJ hTC x)

/-- The reduced hammock of a chain of roofs. -/
noncomputable def rWord : RWord (Wq W q) n (toDeg q X) (toDeg q Y) :=
  ⟨norm (rawWord hTF hTC x), norm_isReduced _⟩

lemma rawWord_restrict {m : ℕ} (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    (rawWord hTF hTC x).restrict θ =
      rawWord hTF hTC ((SimplexCategory.toCat.map θ).toFunctor ⋙ x) := rfl

variable (q) in
/-- **`r_q : N Z_q ⟶ H(C_q, W_q)(X, Y)`**: reduce an `n`-chain of roofs. -/
noncomputable def r : nerve (Roof TF TC X Y q) ⟶ hom (Wq W q) (toDeg q X) (toDeg q Y) where
  app k := TypeCat.ofHom fun x => rWord hTF hTC x
  naturality k k' θ := by
    ext x
    apply Subtype.ext
    change norm (rawWord hTF hTC ((SimplexCategory.toCat.map θ.unop).toFunctor ⋙ x)) =
      norm (HammockWord.restrict θ.unop (norm (rawWord hTF hTC x)))
    exact (congrArg HammockColumnNormalization.Hammock.norm (rawWord_restrict hTF hTC x θ.unop)).symm.trans
      (norm_restrict_norm θ.unop _).symm

end Reduction

/-! ### Deleting identity end columns -/

section Delete

variable {D : Type*} [Category D] {V' : MorphismProperty D}
  [V'.IsMultiplicative] {m : ℕ}

lemma norm_del_front {a b c : VChain V' m} (h : a = b) (β : b.F ⟶ a.F) (hβ : ∀ i, V' (β.app i))
    (hβid : ∀ i, HEq (β.app i) (𝟙 (a.F.obj i))) (p : Path b c) :
    HammockColumnNormalization.Hammock.norm ((Path.nil.cons (Column.bwd β hβ : a ⟶ b)).comp p) =
      HammockColumnNormalization.Hammock.norm (p.cast h.symm rfl) := by
  subst h
  obtain rfl : β = 𝟙 a.F := NatTrans.ext (funext fun i => eq_of_heq (hβid i))
  rw [Quiver.Path.cast_rfl_rfl, norm_eq_of_step (Step.del Path.nil _ (Column.IsId.bwd a hβ) p),
    Path.nil_comp]

lemma norm_del_back {a b c : VChain V' m} (h : b = c) (β : c.F ⟶ b.F) (hβ : ∀ i, V' (β.app i))
    (hβid : ∀ i, HEq (β.app i) (𝟙 (b.F.obj i))) (p : Path a b) :
    HammockColumnNormalization.Hammock.norm (p.cons (Column.bwd β hβ : b ⟶ c)) =
      HammockColumnNormalization.Hammock.norm (p.cast rfl h) := by
  subst h
  obtain rfl : β = 𝟙 b.F := NatTrans.ext (funext fun i => eq_of_heq (hβid i))
  have := norm_eq_of_step (Step.del p _ (Column.IsId.bwd b hβ) Path.nil)
  rw [Path.comp_nil, Path.comp_nil] at this
  rw [Quiver.Path.cast_rfl_rfl, this]

lemma single_fwd_heq {a b a' b' : VChain V' m} (ha : a = a') (hb : b = b') (α : a.F ⟶ b.F)
    (α' : a'.F ⟶ b'.F) (h : ∀ i, HEq (α.app i) (α'.app i)) :
    HEq (Path.nil.cons (Column.fwd α : a ⟶ b) : Path a b)
      (Path.nil.cons (Column.fwd α' : a' ⟶ b') : Path a' b') := by
  subst ha hb
  obtain rfl : α = α' := NatTrans.ext (funext fun i => eq_of_heq (h i))
  rfl

lemma cast_comp_right {a b c c' : VChain V' m} (p : Path a b) (p' : Path b c) (h : c = c') :
    (p.comp p').cast rfl h = p.comp (p'.cast rfl h) := by
  subst h; rfl

end Delete

/-! ### The identity roofs `z` and `r_q ∘ z = e` -/

section Z

variable [W.IsMultiplicative] [W.HasTwoOutOfThreeProperty] (hTF : TF ≤ W) (hTC : TC ≤ W)
  [TF.ContainsIdentities] [TC.ContainsIdentities]

/-- The identity roof `X ←1 X →f Y ←1 Y`. -/
def idRoof {q : ℕ} (f : toDeg q X ⟶ toDeg q Y) : Roof TF TC X Y q :=
  ⟨SX.one X, TY.one Y, f⟩

/-- `z(f)`: the constant `q`-chain of identity roofs, a `q`-simplex of `N Z_q`. -/
def zq {q : ℕ} (f : toDeg q X ⟶ toDeg q Y) : (nerve (Roof TF TC X Y q)).obj (op ⦋q⦌) :=
  (Functor.const _).obj (idRoof f)

include hTF in
lemma chainU_zq {q : ℕ} (f : toDeg q X ⟶ toDeg q Y) :
    VChain.const (W := Wq W q) q (toDeg q X) = chainU hTF (zq (TF := TF) (TC := TC) f) := by
  ext1
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j h => ?_
  change 𝟙 _ = 𝟙 _ ≫ (degF (C := C) q).map (𝟙 X) ≫ 𝟙 _
  rw [CategoryTheory.Functor.map_id]
  erw [Category.id_comp, Category.id_comp]

include hTC in
lemma chainV_zq {q : ℕ} (f : toDeg q X ⟶ toDeg q Y) :
    chainV hTC (zq (TF := TF) (TC := TC) f) = VChain.const (W := Wq W q) q (toDeg q Y) := by
  ext1
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j h => ?_
  change (degF (C := C) q).map (𝟙 Y) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
  rw [CategoryTheory.Functor.map_id]
  erw [Category.id_comp, Category.id_comp]

/-- **`diag r_q ∘ z = e`**: the reduced hammock of the identity-roof chain of `f` is `e(f)`. -/
theorem r_z_eq_e {q : ℕ} (f : toDeg q X ⟶ toDeg q Y) :
    (r hTF hTC q).app (op ⦋q⦌) (zq (TF := TF) (TC := TC) f) = eApp W q f := by
  apply Subtype.ext
  change HammockColumnNormalization.Hammock.norm (rawWord (n := q) hTF hTC (zq (TF := TF) (TC := TC) f)) =
    HammockColumnNormalization.Hammock.norm (colWord (Wq W q) q f)
  unfold rawWord colJ
  refine (norm_del_back (chainV_zq hTC f) _ _ ?_ _).trans ?_
  · intro i
    exact heq_of_eq ((degF (C := C) q).map_id Y)
  change HammockColumnNormalization.Hammock.norm (((Path.nil.cons (colP hTF (zq (TF := TF) (TC := TC) f))).comp
    (Path.nil.cons (colF hTF hTC (zq (TF := TF) (TC := TC) f)))).cast rfl _) = _
  rw [cast_comp_right]
  unfold colP
  refine (norm_del_front (chainU_zq hTF f) _ _ ?_ _).trans ?_
  · intro i
    exact heq_of_eq ((degF (C := C) q).map_id X)
  rw [Quiver.Path.cast_cast]
  congr 1
  rw [Quiver.Path.cast_eq_iff_heq]
  unfold colWord colF
  exact single_fwd_heq (chainU_zq hTF f).symm (chainV_zq hTC f) _ _ fun i => HEq.rfl

end Z

/-! ### The degree operators on roofs -/

section Degree

lemma Roof.ext' {q : ℕ} {r r' : Roof TF TC X Y q} (hU : r.U = r'.U) (hV : r.V = r'.V)
    (hf : HEq r.f r'.f) : r = r' := by
  cases r; cases r'; cases hU; cases hV; cases hf; rfl

lemma Roof.eqToHom_a {q : ℕ} {r r' : Roof TF TC X Y q} (h : r = r') :
    (eqToHom h).a = eqToHom (congrArg Roof.U h) := by subst h; rfl

lemma Roof.eqToHom_b {q : ℕ} {r r' : Roof TF TC X Y q} (h : r = r') :
    (eqToHom h).b = eqToHom (congrArg Roof.V h) := by subst h; rfl

variable (TF TC X Y) in
/-- The simplicial operator `θ^* : Z_q ⥤ Z_p` on roofs. -/
noncomputable def roofMap {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) :
    Roof TF TC X Y q ⥤ Roof TF TC X Y p where
  obj r := ⟨r.U, r.V, (opF θ).map r.f⟩
  map {r r'} m := ⟨m.a, m.b, by
    change (degF (C := C) p).map m.a.hom.left ≫ (opF θ).map r'.f =
      (opF θ).map r.f ≫ (degF (C := C) p).map m.b.hom.right
    have h := congrArg (fun g => (opF θ).map g) m.w
    simp only [CategoryTheory.Functor.map_comp, opF_degF_map] at h
    exact h⟩
  map_id r := rfl
  map_comp m m' := rfl

lemma roofMap_id (q : ℕ) : roofMap TF TC X Y (𝟙 (SimplexCategory.mk q)) = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun r => Roof.ext' rfl rfl (heq_of_eq ?_)) fun r r' m => ?_
  · exact Functor.map_id_apply (sHom (C := C) _ _) _ _
  · apply Roof.hom_ext
    · rw [Roof.comp_a, Roof.comp_a, Roof.eqToHom_a, Roof.eqToHom_a]
      change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
      erw [Category.id_comp, Category.comp_id]
      rfl
    · rw [Roof.comp_b, Roof.comp_b, Roof.eqToHom_b, Roof.eqToHom_b]
      change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
      erw [Category.id_comp, Category.comp_id]
      rfl

lemma roofMap_comp {p q s : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    (θ' : SimplexCategory.mk q ⟶ SimplexCategory.mk s) :
    roofMap TF TC X Y (θ ≫ θ') = roofMap TF TC X Y θ' ⋙ roofMap TF TC X Y θ := by
  refine CategoryTheory.Functor.ext (fun r => Roof.ext' rfl rfl (heq_of_eq ?_)) fun r r' m => ?_
  · change (sHom (C := C) _ _).map (θ ≫ θ').op r.f =
      (sHom (C := C) _ _).map θ.op ((sHom (C := C) _ _).map θ'.op r.f)
    rw [op_comp, Functor.map_comp_apply]
  · apply Roof.hom_ext
    · rw [Roof.comp_a, Roof.comp_a, Roof.eqToHom_a, Roof.eqToHom_a]
      change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
      erw [Category.id_comp, Category.comp_id]
      rfl
    · rw [Roof.comp_b, Roof.comp_b, Roof.eqToHom_b, Roof.eqToHom_b]
      change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
      erw [Category.id_comp, Category.comp_id]
      rfl

variable (TF TC X Y) in
/-- **The bisimplicial set** `(q, n) ↦ (N Z_q)_n`. -/
noncomputable def NZ : SimplexCategoryᵒᵖ ⥤ SSet.{max u v} where
  obj q := nerve (Roof TF TC X Y q.unop.len)
  map θ := nerveMap (roofMap TF TC X Y θ.unop)
  map_id q := by
    change nerveMap (roofMap TF TC X Y (𝟙 (SimplexCategory.mk q.unop.len))) = _
    rw [roofMap_id]
    rfl
  map_comp θ θ' := by
    change nerveMap (roofMap TF TC X Y (θ'.unop ≫ θ.unop)) = _
    rw [roofMap_comp]
    rfl

end Degree

/-! ### `r` commutes with the degree operators -/

section RNatural

lemma path3_heq {D : Type*} [Category D] {V' : MorphismProperty D} [V'.IsMultiplicative] {m : ℕ}
    {a b c d a' b' c' d' : VChain V' m} (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (β : b.F ⟶ a.F) (hβ : ∀ i, V' (β.app i)) (β' : b'.F ⟶ a'.F) (hβ' : ∀ i, V' (β'.app i))
    (h1 : ∀ i, HEq (β.app i) (β'.app i))
    (α : b.F ⟶ c.F) (α' : b'.F ⟶ c'.F) (h2 : ∀ i, HEq (α.app i) (α'.app i))
    (γ : d.F ⟶ c.F) (hγ : ∀ i, V' (γ.app i)) (γ' : d'.F ⟶ c'.F) (hγ' : ∀ i, V' (γ'.app i))
    (h3 : ∀ i, HEq (γ.app i) (γ'.app i)) :
    HEq (((Path.nil.cons (Column.bwd β hβ : a ⟶ b)).cons (Column.fwd α : b ⟶ c)).cons
        (Column.bwd γ hγ : c ⟶ d) : Path a d)
      (((Path.nil.cons (Column.bwd β' hβ' : a' ⟶ b')).cons (Column.fwd α' : b' ⟶ c')).cons
        (Column.bwd γ' hγ' : c' ⟶ d') : Path a' d') := by
  subst ha hb hc hd
  obtain rfl : β = β' := NatTrans.ext (funext fun i => eq_of_heq (h1 i))
  obtain rfl : α = α' := NatTrans.ext (funext fun i => eq_of_heq (h2 i))
  obtain rfl : γ = γ' := NatTrans.ext (funext fun i => eq_of_heq (h3 i))
  rfl

variable [W.IsMultiplicative] [W.HasTwoOutOfThreeProperty] (hTF : TF ≤ W) (hTC : TC ≤ W)

lemma chainMap_chainU {p q n : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    (y : Fin (n + 1) ⥤ Roof TF TC X Y q) :
    chainMap (opF θ) (opF_rel W θ) (chainU hTF y) = chainU hTF (y ⋙ roofMap TF TC X Y θ) := by
  ext1
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j h => ?_
  refine (opF_degF_map θ (y.map h).a.hom.left).trans ?_
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  erw [Category.id_comp, Category.comp_id]
  rfl

lemma chainMap_chainV {p q n : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    (y : Fin (n + 1) ⥤ Roof TF TC X Y q) :
    chainMap (opF θ) (opF_rel W θ) (chainV hTC y) = chainV hTC (y ⋙ roofMap TF TC X Y θ) := by
  ext1
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j h => ?_
  refine (opF_degF_map θ (y.map h).b.hom.right).trans ?_
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  erw [Category.id_comp, Category.comp_id]
  rfl

/-- **`r` commutes with the degree operators**: `r_p ∘ N(θ^*) = H(θ^*) ∘ r_q`. -/
theorem rWord_roofMap {p q n : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    (y : Fin (n + 1) ⥤ Roof TF TC X Y q) :
    rWord hTF hTC (y ⋙ roofMap TF TC X Y θ) = (rWord hTF hTC y).map (opF θ) (opF_rel W θ) := by
  apply Subtype.ext
  change HammockColumnNormalization.Hammock.norm (rawWord hTF hTC (y ⋙ roofMap TF TC X Y θ)) =
    HammockColumnNormalization.Hammock.norm (wordMap (opF θ) (opF_rel W θ) (HammockColumnNormalization.Hammock.norm (rawWord hTF hTC y)))
  rw [norm_map_norm]
  congr 1
  unfold wordMap
  refine Eq.symm ((Quiver.Path.cast_eq_iff_heq _ _ _ _).2 ?_)
  unfold rawWord colP colF colJ
  simp only [Prefunctor.mapPath_cons, Prefunctor.mapPath_nil]
  exact path3_heq (chainMap_const _ _ _) (chainMap_chainU hTF θ y) (chainMap_chainV hTC θ y)
    (chainMap_const _ _ _) _ _ _ _ (fun i => heq_of_eq (opF_degF_map θ _)) _ _ (fun i => HEq.rfl)
    _ _ _ _ (fun i => heq_of_eq (opF_degF_map θ _))

end RNatural

/-! ### `diag r_q`, `z` and `diag r_q ∘ z = e` as simplicial maps -/

section Diagonal

variable [W.IsMultiplicative] [W.HasTwoOutOfThreeProperty] (hTF : TF ≤ W) (hTC : TC ≤ W)

lemma rWord_restrict {q n m : ℕ} (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (x : Fin (n + 1) ⥤ Roof TF TC X Y q) :
    rWord hTF hTC ((SimplexCategory.toCat.map θ).toFunctor ⋙ x) = (rWord hTF hTC x).restrict θ := by
  apply Subtype.ext
  exact (congrArg HammockColumnNormalization.Hammock.norm (rawWord_restrict hTF hTC x θ)).symm.trans
    (norm_restrict_norm θ _).symm

variable (W TF TC X Y) in
/-- **`diag r_q : diag N Z ⟶ D(C, W)(X, Y)`**. -/
noncomputable def diagR : StableAdams.GammaSpaceHomotopyTheory.diagonal (NZ TF TC X Y) ⟶ dHom W X Y where
  app k := TypeCat.ofHom fun x => rWord hTF hTC x
  naturality k k' θ := by
    ext x
    change rWord hTF hTC ((SimplexCategory.toCat.map θ.unop).toFunctor ⋙
        (x ⋙ roofMap TF TC X Y θ.unop)) = dMap W θ.unop (rWord hTF hTC x)
    exact (rWord_roofMap hTF hTC θ.unop ((SimplexCategory.toCat.map θ.unop).toFunctor ⋙ x)).trans
      (congrArg (fun w => RWord.map (opF θ.unop) (opF_rel W θ.unop) w)
        (rWord_restrict hTF hTC θ.unop x))

variable [TF.ContainsIdentities] [TC.ContainsIdentities]

variable (TF TC X Y) in
/-- **`z : 𝓜(X, Y) ⟶ diag N Z`**: repeat the identity roof. -/
noncomputable def zMap : (sHom X Y ⋙ uliftFunctor.{u, v}) ⟶ StableAdams.GammaSpaceHomotopyTheory.diagonal (NZ TF TC X Y) where
  app k := TypeCat.ofHom fun f => zq (TF := TF) (TC := TC) (q := k.unop.len) f.down
  naturality k k' θ := rfl

/-- **The exact equality `diag r_q ∘ z = e`** of simplicial maps
`𝓜(X, Y) ⟶ D(C, W)(X, Y)`. -/
theorem diagR_comp_z : zMap TF TC X Y ≫ diagR W TF TC X Y hTF hTC = eHom W X Y := by
  ext k f
  exact r_z_eq_e hTF hTC f.down

end Diagonal

/-! ### Bar constructions `𝖡(I, F)` and `𝖻(I, F)` -/

namespace Bar

variable {I : Type w} [Category.{w} I] (F : I ⥤ SSet.{w})

/-- The arrow `i₀ ⟶ i_{θ(0)}` of a chain. -/
def head {n n' : ℕ} (σ : ComposableArrows I n) (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n) :
    σ.obj 0 ⟶ σ.obj (θ.toOrderHom 0) :=
  σ.map (homOfLE (Fin.zero_le _))

lemma head_id {n : ℕ} (σ : ComposableArrows I n) : head σ (𝟙 (SimplexCategory.mk n)) = 𝟙 _ :=
  σ.map_id _

lemma head_comp {n n' n'' : ℕ} (σ : ComposableArrows I n)
    (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)
    (θ' : SimplexCategory.mk n'' ⟶ SimplexCategory.mk n') :
    head σ (θ' ≫ θ) = head σ θ ≫ head ((SimplexCategory.toCat.map θ).toFunctor ⋙ σ) θ' := by
  unfold head
  change σ.map _ = σ.map _ ≫ σ.map _
  erw [← σ.map_comp]
  rfl

/-- The column `n` of `𝖡(I, F)`: the simplicial set `m ↦ ∐_{i₀ → ⋯ → i_n} F(i₀)_m`. -/
def col (n : ℕ) : SSet.{w} where
  obj m := Σ σ : ComposableArrows I n, (F.obj (σ.obj 0)).obj m
  map {m m'} φ := TypeCat.ofHom fun x => ⟨x.1, (F.obj (x.1.obj 0)).map φ x.2⟩
  map_id m := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change (⟨x.1, (F.obj (x.1.obj 0)).map (𝟙 m) x.2⟩ :
      Σ σ : ComposableArrows I n, (F.obj (σ.obj 0)).obj m) = x
    exact Sigma.ext rfl (heq_of_eq (Functor.map_id_apply (F.obj (x.1.obj 0)) _ x.2))
  map_comp φ φ' := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change (⟨x.1, (F.obj (x.1.obj 0)).map (φ ≫ φ') x.2⟩ :
      Σ σ : ComposableArrows I n, (F.obj (σ.obj 0)).obj _) =
        ⟨x.1, (F.obj (x.1.obj 0)).map φ' ((F.obj (x.1.obj 0)).map φ x.2)⟩
    exact Sigma.ext rfl (heq_of_eq (Functor.map_comp_apply (F.obj (x.1.obj 0)) φ φ' x.2))

/-- The operator of `𝖡(I, F)` along `θ : [n'] → [n]`: restrict the chain and apply `F` to
`i₀ → i_{θ(0)}` (the first face applies `F`; the others compose or delete index arrows). -/
def colMap {n n' : ℕ} (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n) : col F n ⟶ col F n' where
  app m := TypeCat.ofHom fun x =>
    ⟨(SimplexCategory.toCat.map θ).toFunctor ⋙ x.1, (F.map (head x.1 θ)).app m x.2⟩
  naturality m m' φ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change (⟨(SimplexCategory.toCat.map θ).toFunctor ⋙ x.1,
        (F.map (head x.1 θ)).app m' ((F.obj (x.1.obj 0)).map φ x.2)⟩ :
        Σ σ : ComposableArrows I n', (F.obj (σ.obj 0)).obj m') =
      ⟨(SimplexCategory.toCat.map θ).toFunctor ⋙ x.1,
        (F.obj (x.1.obj (θ.toOrderHom 0))).map φ ((F.map (head x.1 θ)).app m x.2)⟩
    exact Sigma.ext rfl (heq_of_eq (NatTrans.naturality_apply (F.map (head x.1 θ)) φ x.2))

/-- **`𝖡(I, F)`**, the bisimplicial set `𝖡(I, F)_{n,m} = ∐_{i₀ → ⋯ → i_n} F(i₀)_m`. -/
def bar : SimplexCategoryᵒᵖ ⥤ SSet.{w} where
  obj n := col F n.unop.len
  map θ := colMap F θ.unop
  map_id n := by
    ext m x
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (F.map (head x.1 (𝟙 (SimplexCategory.mk n.unop.len)))).app m x.2 = x.2
    rw [head_id]
    erw [F.map_id]
    rfl
  map_comp θ θ' := by
    ext m x
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (F.map (head x.1 (θ'.unop ≫ θ.unop))).app m x.2 =
      (F.map (head ((SimplexCategory.toCat.map θ.unop).toFunctor ⋙ x.1) θ'.unop)).app m
        ((F.map (head x.1 θ.unop)).app m x.2)
    rw [head_comp]
    erw [F.map_comp]
    rfl

/-- **`𝖻(I, F)`**: the realization of the bar construction, its simplicial diagonal. -/
def real : SSet.{w} := StableAdams.GammaSpaceHomotopyTheory.diagonal (bar F)

/-- Discrete values: a set-valued diagram as a diagram of constant simplicial sets. -/
def discrete (G : I ⥤ Type w) : I ⥤ SSet.{w} := G ⋙ Functor.const SimplexCategoryᵒᵖ

end Bar

/-! ### The stipulated simplicial model category: `C = 𝓜_cf` -/

section Model

variable (M : Type u) [Category.{v} M] [HomotopicalAlgebra.ModelCategory M] [SimplicialCategory M]

open HomotopicalAlgebra SimplicialModelFunctionComplex

/-- The forgetful functor `𝓜_cf ⥤ M`. -/
abbrev cfι : McfS M ⥤ M := inducedFunctor _

/-- Weak equivalences between cofibrant–fibrant objects. -/
abbrev Wcf : MorphismProperty (McfS M) := (weakEquivalences M).inverseImage (cfι M)
/-- Trivial fibrations between cofibrant–fibrant objects. -/
abbrev TFcf : MorphismProperty (McfS M) := (trivialFibrations M).inverseImage (cfι M)
/-- Trivial cofibrations between cofibrant–fibrant objects. -/
abbrev TCcf : MorphismProperty (McfS M) := (trivialCofibrations M).inverseImage (cfι M)

lemma TFcf_le : TFcf M ≤ Wcf M := fun _ _ _ h => h.2
lemma TCcf_le : TCcf M ≤ Wcf M := fun _ _ _ h => h.2

end Model

end StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv
