module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.FieldPoints.SphereAction
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.RigidSection
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.FieldPoints.ActionNerve
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.DiscretePoints
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.TeichmullerFrobeniusSquares
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Field points of the fixed-index models `K_J`, `O_{J,S}` and of the rigid nerves `D_J^S` of the actual `(S, N)` system

For the sphere–normalizer graded permutative category `PZ = sphereSN (Spec ℤ)` and a field `F`:

* `Gpts`: `Normalizer i Fˣ ≃* (Spec F ⟶ G_i)` for every rank (rank zero trivial; positive rank `normPtsF`);
* `KPts`: the group of `F`-points of `K_J = (∏_t G_{J_t}) × H_J` (generic `finPtsMulEquiv`, `tensorPtsMulEquiv`);
* `XPts`: the `F`-points of `(S^i)_s` are `sphereModel i (Fˣ)` (rank zero the point; positive rank `powPt`), natural
  in the simplicial operators (`XPts_map`), with the action the model right action `mAct` (`XPts_act`);
* `OPts`, `OPts_act`: the `F`-points of `O_{J,S}` for **every support `S`** (empty support: only `H_J`, whose
  isotropy is kept) with the `K_J`-action the factorwise model action `oAct`; `OPts_map`: naturality in
  the simplicial operators `OISmap`;
* **`rigPtsIso`**: `rigN PZ J S ⋙ (Spec F-points) ≅ ptDiag (oSimpData F J S)`, the actual rigid diagonal action
  nerve on `F`-points is the model diagonal nerve (via `diagPtsIso`);
* `mIota_mAct`, `teichCoord`, **`teichRigPts`**: the Teichmüller map `iota E` with `normalizerMap E.teich` is
  equivariant on the models and induces the map from the `F̄_q`-points to the `ℂ`-points of every `D_J^S`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

/-! ### Points of ordered products and tensors -/

section generic

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Points of an ordered product are families of points. -/
def finPtsEquiv {n : ℕ} (f : Fin n → C) (W : C) : (W ⟶ finProd n f) ≃ (∀ k, W ⟶ f k) where
  toFun u k := u ≫ finπ f k
  invFun := finLift f
  left_inv u := finLift_eta f u
  right_inv x := funext fun k => finLift_π f x k

/-- Points of a tensor are pairs of points. -/
def tensorPtsEquiv (A B W : C) : (W ⟶ A ⊗ B) ≃ (W ⟶ A) × (W ⟶ B) where
  toFun u := (u ≫ fst A B, u ≫ snd A B)
  invFun p := lift p.1 p.2
  left_inv u := by simp
  right_inv p := by simp

variable [BraidedCategory C]

/-- **Group points of an ordered product of group objects.** -/
def finPtsMulEquiv {n : ℕ} (f : Fin n → C) [∀ k, GrpObj (f k)] (W : C) :
    (W ⟶ finProd n f) ≃* (∀ k, W ⟶ f k) :=
  { finPtsEquiv f W with
    map_mul' := fun g h => funext fun k => mul_finπ f g h k }

/-- **Group points of a tensor of group objects.** -/
def tensorPtsMulEquiv (A B : C) [GrpObj A] [GrpObj B] (W : C) :
    (W ⟶ A ⊗ B) ≃* (W ⟶ A) × (W ⟶ B) where
  toFun u := (u ≫ fst A B, u ≫ snd A B)
  invFun p := lift p.1 p.2
  left_inv u := by simp
  right_inv p := by simp
  map_mul' g h := Prod.ext (MonObj.mul_comp _ _ _) (MonObj.mul_comp _ _ _)

end generic

/-! ### The actual `(S, N)` system over `Spec ℤ` -/

/-- The actual sphere–normalizer graded permutative category over `Spec ℤ`. -/
abbrev PZ : GradedPermCat (Over ZB) := (sphereSN ZB).toGradedPermCat

variable (F : Type) [Field F]

/-- `N_0(F)` is trivial. -/
lemma normalizer_zero_eq {A : Type} [CommGroup A] (x : Normalizer 0 A) : x = 1 :=
  SemidirectProduct.ext (funext fun k => k.elim0) (Subsingleton.elim _ _)

/-- **The graded group points**: `Normalizer i Fˣ ≃* (Spec F ⟶ G_i)` (rank zero: both trivial). -/
def Gpts : (i : ℕ) → Normalizer i Fˣ ≃* (TF F ⟶ PZ.G i)
  | 0 =>
    { toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun x => (normalizer_zero_eq x).symm
      right_inv := fun _ => toUnit_unique _ _
      map_mul' := fun _ _ => (mul_one 1).symm }
  | m + 1 => normPtsF F (m + 1)

/-- The model of `K_J`: `(∏_t N_{J_t}) × (∏_{T ∈ 𝒯_n} N_{μ_J(T)})`. -/
abbrev KModel {n : ℕ} (J : Fin n → ℕ) : Type :=
  (∀ t, Normalizer (J t) Fˣ) × (∀ k, Normalizer (GradedPermCat.muI J (GradedPermCat.compEnum n k).1) Fˣ)

/-- **The `F`-points of `K_J`** as a group. -/
def KPts {n : ℕ} (J : Fin n → ℕ) : KModel F J ≃* (TF F ⟶ PZ.KI J) :=
  (MulEquiv.prodCongr
      ((MulEquiv.piCongrRight fun t => Gpts F (J t)).trans (finPtsMulEquiv _ (TF F)).symm)
      ((MulEquiv.piCongrRight fun _ => Gpts F _).trans (finPtsMulEquiv _ (TF F)).symm)).trans
    (tensorPtsMulEquiv _ _ (TF F)).symm

/-- Points over `Spec ℤ` are absolute points. -/
def ovEquiv (X : Over ZB) : (SpecF F ⟶ X.left) ≃ (TF F ⟶ X) where
  toFun x := ovPt x
  invFun u := u.left
  left_inv _ := rfl
  right_inv u := by ext1; rfl

/-- The model of the degree-`s` sphere factor of rank `i`: `sphereModel i (Fˣ)` (rank zero a point). -/
abbrev MX (i : ℕ) (s : SimplexCategoryᵒᵖ) : Type := ((sphereModel i).obj (unitsDisc F)).obj s

/-- **The `F`-points of the rank-`i` sphere factor** `(S^i)_s` of the actual system: the `powPt` comparison in
positive rank (the points of `sphCmp`), the unique point in rank zero. -/
def XPts : (i : ℕ) → (s : SimplexCategoryᵒᵖ) → MX F i s ≃ (TF F ⟶ (PZ.X i).obj s)
  | 0, _ =>
    { toFun := fun _ => toUnit _
      invFun := fun _ => (PUnit.unit : PUnit.{1})
      left_inv := fun _ => rfl
      right_inv := fun _ => toUnit_unique _ _ }
  | m + 1, s => (powEquiv F s.unop m).trans (ovEquiv F ((PZ.X (m + 1)).obj s))

lemma XPts_succ (m : ℕ) (s : SimplexCategoryᵒᵖ) (v : MX F (m + 1) s) :
    XPts F (m + 1) s v = ovPt (X := (PZ.X (m + 1)).obj s) (powPt m (v : Pow Fˣ (m + 1) s.unop)) := rfl

/-- **The model right action** `y ⋆ x = x⁻¹ • y` (trivial in rank zero). -/
def mAct : (i : ℕ) → (s : SimplexCategoryᵒᵖ) → MX F i s → Normalizer i Fˣ → MX F i s
  | 0, _, v, _ => v
  | m + 1, s, v, x => (AdamsNormSch.nPow (G := Fˣ) (m := m + 1) (x := s.unop) x⁻¹ v : Pow Fˣ (m + 1) s.unop)

/-- The model right action as action data. -/
def mActData (i : ℕ) (s : SimplexCategoryᵒᵖ) : RightActData (MX F i s) (Normalizer i Fˣ) where
  act := mAct F i s
  act_one v := by
    match i with
    | 0 => rfl
    | m + 1 => exact (congrArg (fun z => AdamsNormSch.nPow (G := Fˣ) (m := m + 1) (x := s.unop) z
        (v : Pow Fˣ (m + 1) s.unop)) inv_one).trans (AdamsNormSch.nPow_one (G := Fˣ) (x := s.unop) _)
  act_mul v x y := by
    match i with
    | 0 => rfl
    | m + 1 =>
      change AdamsNormSch.nPow (G := Fˣ) (m := m + 1) (x := s.unop) y⁻¹
          (AdamsNormSch.nPow (G := Fˣ) (m := m + 1) (x := s.unop) x⁻¹ (v : Pow Fˣ (m + 1) s.unop)) =
        AdamsNormSch.nPow (G := Fˣ) (m := m + 1) (x := s.unop) (x * y)⁻¹ (v : Pow Fˣ (m + 1) s.unop)
      rw [mul_inv_rev]
      exact (AdamsNormSch.nPow_mul (G := Fˣ) (x := s.unop) y⁻¹ x⁻¹ (v : Pow Fˣ (m + 1) s.unop)).symm

/-- **The action of `G_i` on the `F`-points of `(S^i)_s` is the model action** (every rank,
including the rank-zero point). -/
theorem XPts_act (i : ℕ) (s : SimplexCategoryᵒᵖ) (v : MX F i s) (x : Normalizer i Fˣ) :
    lift (XPts F i s v) (Gpts F i x) ≫ (PZ.act i s).act = XPts F i s (mAct F i s v x) := by
  match i with
  | 0 => exact lift_fst _ _
  | m + 1 =>
    ext1
    exact actPos_powPt (F := F) s (v : Pow Fˣ (m + 1) s.unop) x

section OIS

open GradedPermCat

variable {n : ℕ} (J : Fin n → ℕ) (s : SimplexCategoryᵒᵖ) (S : Finset (Fin n))

/-- The model of the comparison group `H_J`. -/
abbrev HModel : Type := ∀ k, Normalizer (muI J (compEnum n k).1) Fˣ

/-- The model of `O_{J,S}`: the sphere coordinates indexed by `S` (in increasing order) and `H_J`. -/
abbrev OModel : Type := (∀ k : Fin S.card, MX F (J (sEnum S k)) s) × HModel F J

/-- **The `F`-points of `O_{J,S}`** (every support `S`, including the empty one, where only `H_J` remains). -/
def OPts : OModel F J s S ≃ (TF F ⟶ PZ.OIS J s S) :=
  (Equiv.prodCongr ((Equiv.piCongrRight fun _ => XPts F _ s).trans (finPtsEquiv _ (TF F)).symm)
    ((Equiv.piCongrRight fun _ => (Gpts F _).toEquiv).trans (finPtsEquiv _ (TF F)).symm)).trans
    (tensorPtsEquiv _ _ (TF F)).symm

/-- The model right action of `K_J` on `O_{J,S}`: factorwise, `(v_k, c)(g, h) = (v_k ⋆ g_{t_k}, c h)`. -/
def oAct (o : OModel F J s S) (g : KModel F J) : OModel F J s S :=
  (fun k => mAct F _ s (o.1 k) (g.1 (sEnum S k)), o.2 * g.2)

/-- The model action as action data. -/
def oActData : RightActData (OModel F J s S) (KModel F J) where
  act := oAct F J s S
  act_one o := Prod.ext (funext fun k => (mActData F _ s).act_one (o.1 k)) (mul_one _)
  act_mul o _ _ := Prod.ext (funext fun k => (mActData F _ s).act_mul (o.1 k) _ _) (mul_assoc _ _ _)

lemma OPts_xc (o : OModel F J s S) (k : Fin S.card) : OPts F J s S o ≫ PZ.xc J s S k = XPts F _ s (o.1 k) := by
  change (lift (finLift _ fun k => XPts F _ s (o.1 k)) (finLift _ fun k => Gpts F _ (o.2 k)) ≫
    fst (PZ.XIS J s S) (PZ.HI J)) ≫ finπ _ k = _
  rw [lift_fst]
  exact finLift_π _ _ k

lemma OPts_cc (o : OModel F J s S) : OPts F J s S o ≫ PZ.cc J s S = finLift _ fun k => Gpts F _ (o.2 k) :=
  lift_snd _ _

lemma KPts_gc (g : KModel F J) (t : Fin n) : KPts F J g ≫ PZ.gc J t = Gpts F _ (g.1 t) := by
  change (lift (finLift _ fun t => Gpts F _ (g.1 t)) (finLift _ fun k => Gpts F _ (g.2 k)) ≫
    fst (PZ.GI J) (PZ.HI J)) ≫ finπ _ t = _
  rw [lift_fst]
  exact finLift_π _ _ t

lemma KPts_hc (g : KModel F J) : KPts F J g ≫ PZ.hc J = finLift _ fun k => Gpts F _ (g.2 k) :=
  lift_snd _ _

/-- **The right action of `K_J` on the `F`-points of `O_{J,S}` is the model action.** -/
theorem OPts_act (o : OModel F J s S) (g : KModel F J) :
    lift (OPts F J s S o) (KPts F J g) ≫ (PZ.actIS J s S).act = OPts F J s S (oAct F J s S o g) := by
  refine PZ.OIS_ext J (fun k => ?_) ?_
  · change lift _ _ ≫ PZ.actMap J s S ≫ PZ.xc J s S k = _
    rw [actMap_xc, OPts_xc, KPts_gc, XPts_act, OPts_xc]
    rfl
  · change lift _ _ ≫ PZ.actMap J s S ≫ PZ.cc J s S = _
    rw [actMap_cc, OPts_cc, KPts_hc, OPts_cc, ← finLift_mul]
    congr 1
    funext k
    exact ((Gpts F _).map_mul _ _).symm

end OIS

/-! ### Simplicial naturality and the assembled nerve model -/

section nerve

open GradedPermCat

/-- **The sphere `F`-points are natural in the simplicial operators.** -/
theorem XPts_map (i : ℕ) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (v : MX F i s) :
    XPts F i s' (((sphereModel i).obj (unitsDisc F)).map α v) = XPts F i s v ≫ (PZ.X i).map α := by
  match i with
  | 0 => exact toUnit_unique _ _
  | m + 1 =>
    ext1
    exact (powPt_op m α.unop (v : Pow Fˣ (m + 1) s.unop)).symm

/-- The model action commutes with the simplicial operators. -/
theorem mAct_map (i : ℕ) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (v : MX F i s) (x : Normalizer i Fˣ) :
    ((sphereModel i).obj (unitsDisc F)).map α (mAct F i s v x) =
      mAct F i s' (((sphereModel i).obj (unitsDisc F)).map α v) x := by
  match i with
  | 0 => rfl
  | m + 1 => exact AdamsNormSch.powMap_nPow (G := Fˣ) x⁻¹ α.unop (v : Pow Fˣ (m + 1) s.unop)

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- **The model simplicial set of `O_{J,S}`**: sphere coordinates with the model operators, `H_J` constant. -/
def oSimp : SimplexCategoryᵒᵖ ⥤ Type where
  obj s := OModel F J s S
  map {s s'} α := TypeCat.ofHom fun (o : OModel F J s S) =>
    ((fun k => ((sphereModel _).obj (unitsDisc F)).map α (o.1 k), o.2) : OModel F J s' S)
  map_id s := by
    ext o k
    · change ((sphereModel _).obj (unitsDisc F)).map (𝟙 s) (o.1 k) = o.1 k
      rw [CategoryTheory.Functor.map_id]; rfl
    all_goals rfl
  map_comp {s s' s''} α β := by
    ext o k
    · change ((sphereModel _).obj (unitsDisc F)).map (α ≫ β) (o.1 k) =
        ((sphereModel _).obj (unitsDisc F)).map β (((sphereModel _).obj (unitsDisc F)).map α (o.1 k))
      rw [CategoryTheory.Functor.map_comp]; rfl
    all_goals rfl

/-- The model simplicial action of `K_J` on `O_{J,S}`. -/
def oSimpData : SimpActData (oSimp F J S) (KModel F J) where
  act s := oActData F J s S
  equivariant α o _ := Prod.ext (funext fun k => mAct_map F _ α (o.1 k) _) rfl

lemma OPts_map {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (o : OModel F J s S) :
    OPts F J s' S ((fun k => ((sphereModel _).obj (unitsDisc F)).map α (o.1 k), o.2) : OModel F J s' S) =
      OPts F J s S o ≫ PZ.OISmap J S α := by
  refine PZ.OIS_ext J (fun k => ?_) ?_
  · rw [OPts_xc, Category.assoc, OISmap_xc, ← Category.assoc, OPts_xc]
    exact XPts_map F _ α (o.1 k)
  · rw [OPts_cc, Category.assoc, OISmap_cc, OPts_cc]

/-- **The coordinate functor from the model to the `F`-points of the actual action nerve.** -/
def ptsCoordOIS : SimpCoord (oSimpData F J S) (ptsData (PZ.actSimp J S) (TF F)) where
  Φ s := CoordFunctor.ofEquivariant (OPts F J s S) (KPts F J).toMonoidHom
    (fun o g => (OPts_act F J s S o g).symm)
  F_natural α o := (OPts_map F J S α o).symm
  L_natural _ _ _ := rfl

theorem isIso_ptsCoordOIS : IsIso (ptsCoordOIS F J S).ptDiagHom := by
  have h : ∀ s, IsIso ((ptsCoordOIS F J S).ptDiagHom.app s) := fun s => by
    rw [isIso_iff_bijective]
    refine ⟨fun p p' hp => ?_, fun p => ?_⟩
    · have h1 := congrArg Prod.fst hp
      have h2 := congrArg Prod.snd hp
      refine Prod.ext ((OPts F J s S).injective h1) (funext fun k => (KPts F J).injective ?_)
      exact congrFun h2 k
    · refine ⟨((OPts F J s S).symm p.1, fun k => (KPts F J).symm (p.2 k)), Prod.ext ?_ (funext fun k => ?_)⟩
      · exact (OPts F J s S).apply_symm_apply p.1
      · exact (KPts F J).apply_symm_apply (p.2 k)
  exact NatIso.isIso_of_isIso_app _

/-- **The `F`-points of the actual rigid diagonal action nerve `D_J^S = rigN` of the `(S, N)` system are the
model diagonal nerve** (every grading `J` and every support `S`), via `diagPtsIso`. -/
def rigPtsIso :
    PZ.rigN J S ⋙ coyoneda.obj (op (TF F)) ≅ ptDiag (oSimpData F J S) :=
  have := isIso_ptsCoordOIS F J S
  diagPtsIso (PZ.actSimp J S) (TF F) ≪≫ (asIso (ptsCoordOIS F J S).ptDiagHom).symm

end nerve

/-! ### The Teichmüller map of nerve points -/

section teich

open GradedPermCat

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)

/-- The Teichmüller map of model sphere points (the existing `sphereModel` map of `iota E`). -/
abbrev mIota (i : ℕ) (s : SimplexCategoryᵒᵖ) : MX (Fqbar q) i s → MX ℂ i s :=
  fun v => ((sphereModel i).map (iota E)).app s v

/-- **The Teichmüller map is equivariant for the model right actions** along `normalizerMap E.teich`. -/
theorem mIota_mAct (i : ℕ) (s : SimplexCategoryᵒᵖ) (v : MX (Fqbar q) i s) (x : Normalizer i (Fqbar q)ˣ) :
    mIota E i s (mAct (Fqbar q) i s v x) = mAct ℂ i s (mIota E i s v) (normalizerMap E.teich x) := by
  match i with
  | 0 => rfl
  | m + 1 =>
    change powLab (x := s.unop) (m + 1) (iota E)
        (AdamsNormSch.nPow (G := (Fqbar q)ˣ) (x := s.unop) x⁻¹ (v : Pow (Fqbar q)ˣ (m + 1) s.unop)) =
      AdamsNormSch.nPow (G := ℂˣ) (x := s.unop) (normalizerMap E.teich x)⁻¹
        (powLab (x := s.unop) (m + 1) (iota E) v)
    rw [← map_inv]
    exact AdamsNormSch.powLab_nPow E.teich x⁻¹ (v : Pow (Fqbar q)ˣ (m + 1) s.unop)

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- The Teichmüller map of the model of `K_J`. -/
def kIota : KModel (Fqbar q) J →* KModel ℂ J where
  toFun g := (fun t => normalizerMap E.teich (g.1 t), fun k => normalizerMap E.teich (g.2 k))
  map_one' := Prod.ext (funext fun _ => map_one _) (funext fun _ => map_one _)
  map_mul' _ _ := Prod.ext (funext fun _ => map_mul _ _ _) (funext fun _ => map_mul _ _ _)

/-- **The Teichmüller coordinate functor on the model diagonal nerves of `O_{J,S}`.** -/
def teichCoord : SimpCoord (oSimpData (Fqbar q) J S) (oSimpData ℂ J S) where
  Φ s := CoordFunctor.ofEquivariant
    (fun o => ((fun k => mIota E _ s (o.1 k), fun k => normalizerMap E.teich (o.2 k)) : OModel ℂ J s S))
    (kIota E J) (fun o g => Prod.ext (funext fun k => mIota_mAct E _ s (o.1 k) (g.1 (sEnum S k)))
      (funext fun k => map_mul (normalizerMap E.teich) (o.2 k) (g.2 k)))
  F_natural α o := Prod.ext (funext fun k => by
      change (((sphereModel _).map (iota E)).app _ ≫ ((sphereModel _).obj CDisc).map α) (o.1 k) =
        (((sphereModel _).obj (FqDisc q)).map α ≫ ((sphereModel _).map (iota E)).app _) (o.1 k)
      rw [NatTrans.naturality]) rfl
  L_natural _ _ _ := rfl

/-- **The Teichmüller map of the `F̄_q`-points to the `ℂ`-points of the actual rigid nerve `D_J^S`** (every
grading and support), through the point models `rigPtsIso`. -/
def teichRigPts :
    PZ.rigN J S ⋙ coyoneda.obj (op (TF (Fqbar q))) ⟶ PZ.rigN J S ⋙ coyoneda.obj (op (TF ℂ)) :=
  (rigPtsIso (Fqbar q) J S).hom ≫ (teichCoord E J S).ptDiagHom ≫ (rigPtsIso ℂ J S).inv

end teich

end StableAdams.ArithmeticFractureSquare.PointNerve
