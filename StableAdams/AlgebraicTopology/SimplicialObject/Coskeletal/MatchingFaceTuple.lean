module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Maps into the matching object `(cosk_n W)_{n+1}` are compatible face tuples

For a simplicial object `W` of a category `C` in which the right Kan extensions along
`(Truncated.inclusion n).op` exist and are pointwise (the actual Mathlib `SimplicialObject.cosk n`), write
`R = (cosk n).obj W`. Its `(n+1)`-st term is the pointwise limit over the structured arrows
`[n+1] ← [m]`, `m ≤ n`, with legs `leg a = R.map a.hom ≫ ε_{a.right}` (`ε` the Kan counit). Then:

* `leg_map`, `legS_map`: naturality of the legs;
* `faceTuple g = (g ≫ leg (δ i))_{i ∈ Fin (n+2)}` satisfies the simplicial face identities `FCompat`
  (trivial for `n = 0`; `f_{j+1} ≫ W(δ_i) = f_i ≫ W(δ_j)` for `i ≤ j`) (`fCompat_faceTuple`);
* **`faceTuple_injective`**, **`faceLift`/`faceTuple_faceLift`**: maps `T ⟶ R_{n+1}` are exactly the compatible
  face tuples (every non-surjective `[m] ⟶ [n+1]` factors through a face, `indep`);
* **`faceTuple_matchMap`**: the matching map `W_{n+1} ⟶ R_{n+1}` (the unit of `coskAdj n`) has face tuple
  `(W(δ_i))_i`.
-/

open CategoryTheory Limits Opposite Simplicial

namespace StableAdams.AlgebraicPermutativeCategories

namespace CoskFace

variable {C : Type*} [Category C] (n : ℕ)
  [∀ F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C, (SimplexCategory.Truncated.inclusion n).op.HasRightKanExtension F]
  [∀ F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C,
    (SimplexCategory.Truncated.inclusion n).op.HasPointwiseRightKanExtension F]
  (W : SimplicialObject C)

/-- The inclusion functor along which the coskeleton is the right Kan extension. -/
abbrev Lι : (SimplexCategory.Truncated n)ᵒᵖ ⥤ SimplexCategoryᵒᵖ := (SimplexCategory.Truncated.inclusion n).op

/-- The `n`-coskeleton of `W`. -/
noncomputable abbrev R : SimplicialObject C := (SimplicialObject.cosk n).obj W

/-- The legs of the pointwise limit cone at `[n+1]`. -/
noncomputable def leg (a : StructuredArrow (op ⦋n + 1⦌) (Lι n)) :
    (R n W).obj (op ⦋n + 1⦌) ⟶ W.obj ((Lι n).obj a.right) :=
  (R n W).map a.hom ≫ ((Lι n).ranCounit.app ((SimplicialObject.truncation n).obj W)).app a.right

/-- The structured arrow of `θ : [m] ⟶ [n+1]`, `m ≤ n`. -/
def sa {m : ℕ} (hm : m ≤ n) (θ : ⦋m⦌ ⟶ ⦋n + 1⦌) : StructuredArrow (op ⦋n + 1⦌) (Lι n) :=
  StructuredArrow.mk (Y := op (⟨⦋m⦌, hm⟩ : SimplexCategory.Truncated n))
    (show op ⦋n + 1⦌ ⟶ (Lι n).obj (op (⟨⦋m⦌, hm⟩ : SimplexCategory.Truncated n)) from θ.op)

/-- The leg at `θ`. -/
noncomputable abbrev legS {m : ℕ} (hm : m ≤ n) (θ : ⦋m⦌ ⟶ ⦋n + 1⦌) :
    (R n W).obj (op ⦋n + 1⦌) ⟶ W.obj (op ⦋m⦌) :=
  leg n W (sa n hm θ)

/-- The face legs. -/
noncomputable abbrev faceLeg (i : Fin (n + 2)) : (R n W).obj (op ⦋n + 1⦌) ⟶ W.obj (op ⦋n⦌) :=
  legS n W le_rfl (SimplexCategory.δ i)

/-- **Naturality of the legs.** -/
lemma leg_map {a b : StructuredArrow (op ⦋n + 1⦌) (Lι n)} (g : a ⟶ b) :
    leg n W a ≫ W.map ((Lι n).map g.right) = leg n W b := by
  have hc := ((Lι n).ranCounit.app ((SimplicialObject.truncation n).obj W)).naturality g.right
  have hw : a.hom ≫ (Lι n).map g.right = b.hom := StructuredArrow.w g
  exact (Category.assoc _ _ _).trans ((congrArg ((R n W).map a.hom ≫ ·) hc.symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (((R n W).map_comp _ _).symm.trans (congrArg (R n W).map hw)))))

lemma legS_map {m m' : ℕ} (hm : m ≤ n) (hm' : m' ≤ n) (θ : ⦋m⦌ ⟶ ⦋n + 1⦌) (φ : ⦋m'⦌ ⟶ ⦋m⦌) :
    legS n W hm θ ≫ W.map φ.op = legS n W hm' (φ ≫ θ) := by
  have h := leg_map n W (a := sa n hm θ) (b := sa n hm' (φ ≫ θ))
    (StructuredArrow.homMk (ObjectProperty.homMk (X := (⟨⦋m'⦌, hm'⟩ : SimplexCategory.Truncated n))
      (Y := ⟨⦋m⦌, hm⟩) φ).op (by apply Quiver.Hom.unop_inj; rfl))
  exact h

/-- The limit property of the legs. -/
noncomputable def isLimitLegs :
    IsLimit ((Functor.RightExtension.mk _ ((Lι n).ranCounit.app ((SimplicialObject.truncation n).obj W))).coneAt
      (op ⦋n + 1⦌)) :=
  (Lι n).isPointwiseRightKanExtensionRanCounit ((SimplicialObject.truncation n).obj W) (op ⦋n + 1⦌)

/-- Maps into `R_{n+1}` are determined by their legs. -/
lemma leg_ext {T : C} (g g' : T ⟶ (R n W).obj (op ⦋n + 1⦌)) (h : ∀ a, g ≫ leg n W a = g' ≫ leg n W a) :
    g = g' :=
  (isLimitLegs n W).hom_ext fun a => h a

/-- The map into `R_{n+1}` with prescribed natural legs. -/
noncomputable def liftLegs {T : C} (c : ∀ a : StructuredArrow (op ⦋n + 1⦌) (Lι n), T ⟶ W.obj ((Lι n).obj a.right))
    (hc : ∀ (a b : StructuredArrow (op ⦋n + 1⦌) (Lι n)) (g : a ⟶ b), c a ≫ W.map ((Lι n).map g.right) = c b) :
    T ⟶ (R n W).obj (op ⦋n + 1⦌) :=
  (isLimitLegs n W).lift (Cone.mk T (NatTrans.mk c (fun a b g => by
    change 𝟙 T ≫ c b = c a ≫ W.map ((Lι n).map g.right)
    rw [Category.id_comp, hc])))

lemma liftLegs_leg {T : C} (c : ∀ a : StructuredArrow (op ⦋n + 1⦌) (Lι n), T ⟶ W.obj ((Lι n).obj a.right))
    (hc : ∀ (a b : StructuredArrow (op ⦋n + 1⦌) (Lι n)) (g : a ⟶ b), c a ≫ W.map ((Lι n).map g.right) = c b)
    (a : StructuredArrow (op ⦋n + 1⦌) (Lι n)) :
    liftLegs n W c hc ≫ leg n W a = c a :=
  (isLimitLegs n W).fac _ a

/-! ### Face tuples -/

/-- The simplicial face identities of an `(n+2)`-tuple of maps into `W_n`, in the index form
`f_{j+1} ≫ W(δ_i) = f_i ≫ W(δ_j)` for `i ≤ j` (no condition for `n = 0`). -/
def FCompat (W : SimplicialObject C) : (n : ℕ) → {T : C} → (Fin (n + 2) → (T ⟶ W.obj (op ⦋n⦌))) → Prop
  | 0, _, _ => True
  | p + 1, _, f => ∀ i j : Fin (p + 2), i ≤ j →
      f j.succ ≫ W.map (SimplexCategory.δ i).op = f i.castSucc ≫ W.map (SimplexCategory.δ j).op

/-- The chosen factorization of a structured arrow through a face. -/
noncomputable def fac (a : StructuredArrow (op ⦋n + 1⦌) (Lι n)) :
    Σ' (i : Fin (n + 2)) (θ' : a.right.unop.obj ⟶ ⦋n⦌), a.hom.unop = θ' ≫ SimplexCategory.δ i := by
  have hns : ¬ Function.Surjective a.hom.unop.toOrderHom := by
    have hle : a.right.unop.obj.len ≤ n := a.right.unop.property
    intro hs
    have := Fintype.card_le_of_surjective _ hs
    simp only [Fintype.card_fin] at this
    change a.right.unop.obj.len + 1 ≥ n + 1 + 1 at this
    omega
  have := SimplexCategory.eq_comp_δ_of_not_surjective a.hom.unop hns
  exact ⟨this.choose, this.choose_spec.choose, this.choose_spec.choose_spec⟩

/-- The face tuple of a map into `R_{n+1}`. -/
noncomputable def faceTuple {T : C} (g : T ⟶ (R n W).obj (op ⦋n + 1⦌)) : Fin (n + 2) → (T ⟶ W.obj (op ⦋n⦌)) :=
  fun i => g ≫ faceLeg n W i

/-- **Face tuples are compatible.** -/
theorem fCompat_faceTuple {T : C} (g : T ⟶ (R n W).obj (op ⦋n + 1⦌)) : FCompat W n (faceTuple n W g) := by
  cases n with
  | zero => trivial
  | succ p =>
    intro i j hij
    simp only [faceTuple, Category.assoc]
    rw [legS_map (p + 1) W le_rfl (Nat.le_succ p), legS_map (p + 1) W le_rfl (Nat.le_succ p),
      SimplexCategory.δ_comp_δ hij]

/-- **Faces determine maps into the matching object.** -/
theorem faceTuple_injective {T : C} {g g' : T ⟶ (R n W).obj (op ⦋n + 1⦌)}
    (h : faceTuple n W g = faceTuple n W g') : g = g' := by
  refine leg_ext n W g g' fun a => ?_
  obtain ⟨i, θ', hθ⟩ := fac n a
  have hm := leg_map n W (a := sa n le_rfl (SimplexCategory.δ i)) (b := a)
    (StructuredArrow.homMk (ObjectProperty.homMk θ').op (by
      apply Quiver.Hom.unop_inj
      exact hθ.symm))
  rw [← hm, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (congrFun h i)

/-! ### Every compatible tuple lifts -/

variable {n W}

lemma indep_lt (W : SimplicialObject C) {n : ℕ} {T : C} {f : Fin (n + 2) → (T ⟶ W.obj (op ⦋n⦌))}
    (hf : FCompat W n f) {m : ℕ} {i i' : Fin (n + 2)} (hii : i < i') (θ' θ'' : ⦋m⦌ ⟶ ⦋n⦌)
    (h : θ' ≫ SimplexCategory.δ i = θ'' ≫ SimplexCategory.δ i') :
    f i ≫ W.map θ'.op = f i' ≫ W.map θ''.op := by
  cases n with
  | zero =>
    exfalso
    have h0 := congrArg (fun φ : ⦋m⦌ ⟶ ⦋1⦌ => φ.toOrderHom 0) h
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply] at h0
    have hiv : i.val = 0 := by have := Fin.lt_def.1 hii; omega
    have hiv' : i'.val = 1 := by have := Fin.lt_def.1 hii; have := i'.isLt; omega
    obtain rfl : i = 0 := Fin.ext hiv
    obtain rfl : i' = 1 := Fin.ext hiv'
    change (0 : Fin 2).succAbove _ = (1 : Fin 2).succAbove _ at h0
    have e1 : ∀ x : Fin 1, (0 : Fin 2).succAbove x = 1 := fun x => by
      rw [Subsingleton.elim x 0]; rfl
    have e2 : ∀ x : Fin 1, (1 : Fin 2).succAbove x = 0 := fun x => by
      rw [Subsingleton.elim x 0]; rfl
    rw [e1, e2] at h0
    exact absurd h0 (by decide)
  | succ p =>
    have hi'0 : i' ≠ 0 := Fin.pos_iff_ne_zero.1 (lt_of_le_of_lt (Fin.zero_le _) hii)
    set j := i'.pred hi'0 with hj
    have hi'j : i' = j.succ := (Fin.succ_pred _ _).symm
    have hilt : i.val < p + 2 := by have := i'.isLt; omega
    set i₀ : Fin (p + 2) := ⟨i.val, hilt⟩ with hi₀
    have hii₀ : i = i₀.castSucc := Fin.ext rfl
    have hle : i₀ ≤ j := by
      rw [Fin.le_def]; have := Fin.lt_def.1 hii; rw [hi'j] at this; simp at this; simp [hi₀]; omega
    -- `θ'` misses `j`, `θ''` misses `i₀`
    have hmiss' : ∀ x, θ'.toOrderHom x ≠ j := by
      intro x hx
      have h1 := congrArg (fun φ : ⦋m⦌ ⟶ ⦋p + 2⦌ => φ.toOrderHom x) h
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply] at h1
      change i.succAbove (θ'.toOrderHom x) = i'.succAbove (θ''.toOrderHom x) at h1
      rw [hx, Fin.succAbove_of_le_castSucc i j (by rw [hii₀, Fin.castSucc_le_castSucc_iff]; exact hle)] at h1
      exact Fin.succAbove_ne i' _ (h1.symm.trans hi'j.symm)
    have hmiss'' : ∀ x, θ''.toOrderHom x ≠ i₀ := by
      intro x hx
      have h1 := congrArg (fun φ : ⦋m⦌ ⟶ ⦋p + 2⦌ => φ.toOrderHom x) h
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply] at h1
      change i.succAbove (θ'.toOrderHom x) = i'.succAbove (θ''.toOrderHom x) at h1
      rw [hx, Fin.succAbove_of_castSucc_lt i' i₀ (by rw [← hii₀]; exact hii)] at h1
      exact Fin.succAbove_ne i _ (h1.trans hii₀.symm)
    obtain ⟨a, ha⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' θ' j hmiss'
    obtain ⟨b, hb⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' θ'' i₀ hmiss''
    have hab : a = b := by
      have e : a ≫ (SimplexCategory.δ j ≫ SimplexCategory.δ i₀.castSucc) =
          b ≫ (SimplexCategory.δ j ≫ SimplexCategory.δ i₀.castSucc) := by
        calc a ≫ (SimplexCategory.δ j ≫ SimplexCategory.δ i₀.castSucc) = θ' ≫ SimplexCategory.δ i := by
              rw [← Category.assoc, ← ha]
              exact congrArg (fun k => θ' ≫ SimplexCategory.δ k) hii₀.symm
          _ = θ'' ≫ SimplexCategory.δ i' := h
          _ = b ≫ (SimplexCategory.δ j ≫ SimplexCategory.δ i₀.castSucc) := by
              rw [← SimplexCategory.δ_comp_δ hle, ← Category.assoc, ← hb]
              exact congrArg (fun k => θ'' ≫ SimplexCategory.δ k) hi'j
      exact cancel_mono _ |>.1 e
    subst hab
    have key : f i ≫ W.map (SimplexCategory.δ j).op = f i' ≫ W.map (SimplexCategory.δ i₀).op := by
      rw [show f i = f i₀.castSucc from congrArg f hii₀, show f i' = f j.succ from congrArg f hi'j]
      exact (hf i₀ j hle).symm
    rw [ha, hb, op_comp, op_comp, W.map_comp, W.map_comp, ← Category.assoc, ← Category.assoc, key]

/-- **Independence of the factorization through a face.** -/
lemma indep (W : SimplicialObject C) {n : ℕ} {T : C} {f : Fin (n + 2) → (T ⟶ W.obj (op ⦋n⦌))}
    (hf : FCompat W n f) {m : ℕ} (i i' : Fin (n + 2)) (θ' θ'' : ⦋m⦌ ⟶ ⦋n⦌)
    (h : θ' ≫ SimplexCategory.δ i = θ'' ≫ SimplexCategory.δ i') :
    f i ≫ W.map θ'.op = f i' ≫ W.map θ''.op := by
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact indep_lt W hf hlt θ' θ'' h
  · subst heq
    rw [cancel_mono _ |>.1 h]
  · exact (indep_lt W hf hgt θ'' θ' h.symm).symm

variable (n W)

/-- **The lift of a compatible face tuple.** -/
noncomputable def faceLift {T : C} (f : Fin (n + 2) → (T ⟶ W.obj (op ⦋n⦌))) (hf : FCompat W n f) :
    T ⟶ (R n W).obj (op ⦋n + 1⦌) :=
  liftLegs n W (fun a => f (fac n a).1 ≫ W.map (fac n a).2.1.op) fun a b g => by
    have hw : a.hom ≫ (Lι n).map g.right = b.hom := StructuredArrow.w g
    have e : (g.right.unop.hom ≫ (fac n a).2.1) ≫ SimplexCategory.δ (fac n a).1 =
        (fac n b).2.1 ≫ SimplexCategory.δ (fac n b).1 := by
      rw [Category.assoc, ← (fac n a).2.2, ← (fac n b).2.2, ← hw]
      rfl
    have := indep W hf _ _ _ _ e
    rw [op_comp, W.map_comp, ← Category.assoc] at this
    exact this

/-- **The face tuple of the lift.** -/
theorem faceTuple_faceLift {T : C} (f : Fin (n + 2) → (T ⟶ W.obj (op ⦋n⦌))) (hf : FCompat W n f) :
    faceTuple n W (faceLift n W f hf) = f := by
  funext i
  simp only [faceTuple, faceLift]
  erw [liftLegs_leg]
  have e : 𝟙 ⦋n⦌ ≫ SimplexCategory.δ i = (fac n (sa n le_rfl (SimplexCategory.δ i))).2.1 ≫
      SimplexCategory.δ (fac n (sa n le_rfl (SimplexCategory.δ i))).1 := by
    rw [Category.id_comp, ← (fac n _).2.2]; rfl
  have := indep W hf _ _ _ _ e
  rw [op_id, W.map_id, Category.comp_id] at this
  exact this.symm

/-! ### The matching map -/

/-- The matching map `W_{n+1} ⟶ (cosk_n W)_{n+1}`. -/
noncomputable abbrev matchMap : W.obj (op ⦋n + 1⦌) ⟶ (R n W).obj (op ⦋n + 1⦌) :=
  ((SimplicialObject.coskAdj n).unit.app W).app (op ⦋n + 1⦌)

/-- **The legs of the matching map are the operators of `W`.** -/
theorem matchMap_leg (a : StructuredArrow (op ⦋n + 1⦌) (Lι n)) : matchMap n W ≫ leg n W a = W.map a.hom := by
  have hn := ((SimplicialObject.coskAdj n).unit.app W).naturality a.hom
  have ht := congrArg (fun φ => NatTrans.app φ a.right)
    ((Lι n).ranCounit_app_whiskerLeft_ranAdjunction_unit_app W)
  simp only [NatTrans.comp_app, NatTrans.id_app, Functor.whiskerLeft_app] at ht
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn.symm).trans ((Category.assoc _ _ _).trans
    ((congrArg (W.map a.hom ≫ ·) ht).trans (Category.comp_id _))))

/-- **The face tuple of the matching map.** -/
theorem faceTuple_matchMap : faceTuple n W (matchMap n W) = fun i => W.map (SimplexCategory.δ i).op :=
  funext fun i => matchMap_leg n W _

end CoskFace

end StableAdams.AlgebraicPermutativeCategories
