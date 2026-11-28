module

public import StableAdams.AlgebraicTopology.SimplicialObject.Coskeletal.MatchingFaceTuple
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Pullbacks
public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.SingularBisimplicialSet
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Analytic points of the matching objects of a simplicial scheme over `X`

**Topological matching spaces** (`AnRow`, the shape of `Cosk`): for an augmented simplicial
space `ε : Y ⟶ const T`, `MY ε r ⊆ (Y_r)^{r+2}` is the subspace of face-compatible tuples over one point of `T`,
`μY ε r : Y_{r+1} → MY ε r` the matching map, and `IsHypercover ε` the local-section property of `ε₀` and of every
`μY ε r`.

**The analytic row** of `W : SimplicialObject (Over X)` over `s : X ⟶ Spec ℂ`: `rowSO s W = W ⋙ Over.map s`,
`rowY s W = rowSO s W ⋙ ptFunctor` with the actual augmentation `rowEps s W` (from the structure maps of `W`,
`rowAugOf`-shaped).

**The matching object** `M = (cosk_r W)_{r+1}` (actual Mathlib coskeleton in `Over X`, the scheme of
`matchingObj W r`):

* `facePt`: its points to tuples of `r`-faces, `facePt_mem` (they lie in `MY`), `facePtInv` (the face lemma
  `CoskFace.faceLift` applied to the `Over X`-point), mutually inverse;
* `faceWide`: the scheme map `M ⟶ W_r ×_X ⋯ ×_X W_r` (`r+2` factors), **an immersion** (`isImmersion_faceWide`:
  it is an isomorphism for `r = 0` and the equalizer of the two face-compatibility maps for `r ≥ 1`);
* **`matchPtHomeo s W r : Pt (M.hom ≫ s) ≃ₜ MY (rowEps s W) r`** (subspace of the product topology);
* **`matchPtHomeo_matchingHom`**: the scheme matching map `matchingHom W r` corresponds to `μY`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Topology

set_option maxHeartbeats 4000000

namespace StableAdams.AlgebraicPermutativeCategories

namespace AnRow

/-! ### Topological matching spaces -/

section top

/-- Level `r` of a simplicial space. -/
abbrev Lv (Y : SimplexCategoryᵒᵖ ⥤ TopCat.{0}) (r : ℕ) : Type := Y.obj (op (SimplexCategory.mk r))

/-- The `i`-th face. -/
def fc (Y : SimplexCategoryᵒᵖ ⥤ TopCat.{0}) {r : ℕ} (i : Fin (r + 2)) : Lv Y (r + 1) → Lv Y r :=
  fun y => Y.map (SimplexCategory.δ i).op y

/-- Face compatibility of a tuple of `r`-simplices (`δ_i w_{j+1} = δ_j w_i` for `i ≤ j`). -/
def Compat (Y : SimplexCategoryᵒᵖ ⥤ TopCat.{0}) : (r : ℕ) → (Fin (r + 2) → Lv Y r) → Prop
  | 0, _ => True
  | p + 1, w => ∀ i j : Fin (p + 2), i ≤ j → fc Y i (w j.succ) = fc Y j (w i.castSucc)

open Simplicial

variable {Y : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} {T : TopCat.{0}} (ε : Y ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T)

/-- **The matching space** at level `r + 1`. -/
def MY (r : ℕ) : Set (Fin (r + 2) → Lv Y r) := {w | Compat Y r w ∧ ∀ a b, ε.app _ (w a) = ε.app _ (w b)}

lemma map_apply_comp {k k' k'' : SimplexCategoryᵒᵖ} (f : k ⟶ k') (g : k' ⟶ k'') (y : Y.obj k) :
    Y.map g (Y.map f y) = Y.map (f ≫ g) y := by
  rw [Y.map_comp]; rfl

theorem compat_faces (r : ℕ) (x : Lv Y (r + 1)) : Compat Y r (fun i => fc Y i x) := by
  cases r with
  | zero => trivial
  | succ p =>
    intro i j hij
    simp only [fc]
    rw [map_apply_comp, map_apply_comp, ← op_comp, ← op_comp, SimplexCategory.δ_comp_δ hij]

lemma ε_map {k k' : SimplexCategoryᵒᵖ} (f : k ⟶ k') (y : Y.obj k) : ε.app k' (Y.map f y) = ε.app k y := by
  have h := ε.naturality f
  have := congrArg (fun φ => (ConcreteCategory.hom φ) y) h
  simpa using this

/-- **The matching map.** -/
def μY (r : ℕ) : C(Lv Y (r + 1), MY ε r) :=
  ⟨fun x => ⟨fun i => fc Y i x, compat_faces r x, fun a b =>
      (ε_map ε (SimplexCategory.δ a).op x).trans (ε_map ε (SimplexCategory.δ b).op x).symm⟩,
    Continuous.subtype_mk (continuous_pi fun i => (Y.map (SimplexCategory.δ i).op).hom.continuous) _⟩

/-- **The hypercovering condition by local continuous sections.** -/
structure IsHypercover : Prop where
  base : ∀ t : T, ∃ U : Set T, IsOpen U ∧ t ∈ U ∧ ∃ s : C(U, Lv Y 0), ∀ x, ε.app _ (s x) = (x : T)
  step : ∀ (r : ℕ) (w : MY ε r), ∃ U : Set (MY ε r), IsOpen U ∧ w ∈ U ∧
    ∃ s : C(U, Lv Y (r + 1)), ∀ u, μY ε r (s u) = u

end top

/-! ### The analytic row of a simplicial scheme over `X` -/

section row

variable {X : Scheme.{0}} (s : X ⟶ SpecC) (W : SimplicialObject (Over X))

/-- The row as a simplicial complex scheme. -/
noncomputable abbrev rowSO : SimplicialObject (Over SpecC) := W ⋙ Over.map s

/-- The augmentation of the row to the constant `X` (structure maps of `W`). -/
noncomputable def rowAug : rowSO s W ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (Over.mk s) where
  app k := Over.homMk (W.obj k).hom rfl
  naturality k k' f := by
    ext
    change (W.map f).left ≫ (W.obj k').hom = (W.obj k).hom ≫ 𝟙 _
    rw [Over.w, Category.comp_id]

/-- **The analytic row.** -/
noncomputable abbrev rowY : SimplexCategoryᵒᵖ ⥤ TopCat.{0} := rowSO s W ⋙ ptFunctor

/-- **The actual analytic augmentation of the row** (`rowAugOf ptFunctor (rowAug s W)`). -/
noncomputable def rowEps : rowY s W ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (ptFunctor.obj (Over.mk s)) :=
  Functor.whiskerRight (rowAug s W) ptFunctor ≫ (Functor.constComp _ (Over.mk s) ptFunctor).hom

lemma rowEps_apply (k : SimplexCategoryᵒᵖ) (y : (rowY s W).obj k) :
    (rowEps s W).app k y = Pt.map _ (W.obj k).hom rfl y := rfl

end row

/-! ### The matching object -/

section matching

open Simplicial

variable {X : Scheme.{0}} (s : X ⟶ SpecC) (W : SimplicialObject (Over X)) (r : ℕ)

/-- The matching object `(cosk_r W)_{r+1}` in `Over X` (its scheme is `matchingObj W r`). -/
noncomputable abbrev MO : Over X := (CoskFace.R r W).obj (op ⦋r + 1⦌)

lemma MO_left : (MO W r).left = StableAdams.EtaleHomotopyType.matchingObj W r := rfl

/-- **The face points** of a point of the matching object. -/
noncomputable def facePt (x : Pt ((MO W r).hom ≫ s)) : Fin (r + 2) → Lv (rowY s W) r :=
  fun i => (Pt.map _ (CoskFace.faceLeg r W i).left (by
    show (CoskFace.faceLeg r W i).left ≫ ((W.obj (op ⦋r⦌)).hom ≫ s) = _
    rw [← Category.assoc, Over.w]) x : Pt _)

lemma facePt_coe (x : Pt ((MO W r).hom ≫ s)) (i : Fin (r + 2)) :
    (facePt s W r x i).1 = x.1 ≫ (CoskFace.faceLeg r W i).left := rfl

lemma continuous_facePt : Continuous (facePt s W r) :=
  continuous_pi fun _ => continuous_Pt_map _ _ _ _

theorem facePt_mem (x : Pt ((MO W r).hom ≫ s)) : facePt s W r x ∈ MY (rowEps s W) r := by
  refine ⟨?_, fun a b => ?_⟩
  · cases r with
    | zero => trivial
    | succ p =>
      intro i j hij
      apply Subtype.ext
      let g : Over.mk (x.1 ≫ (MO W (p + 1)).hom) ⟶ MO W (p + 1) := Over.homMk x.1 rfl
      have h : CoskFace.faceTuple (p + 1) W g j.succ ≫ W.map (SimplexCategory.δ i).op =
          CoskFace.faceTuple (p + 1) W g i.castSucc ≫ W.map (SimplexCategory.δ j).op :=
        CoskFace.fCompat_faceTuple (p + 1) W g i j hij
      exact congrArg CommaMorphism.left h
  · apply Subtype.ext
    change (x.1 ≫ (CoskFace.faceLeg r W a).left) ≫ (W.obj (op ⦋r⦌)).hom =
      (x.1 ≫ (CoskFace.faceLeg r W b).left) ≫ (W.obj (op ⦋r⦌)).hom
    rw [Category.assoc, Over.w, Category.assoc, Over.w]

/-- The common base point of a compatible tuple. -/
noncomputable def baseOf (w : MY (rowEps s W) r) : SpecC ⟶ X := (w.1 0).1 ≫ (W.obj (op ⦋r⦌)).hom

lemma baseOf_spec (w : MY (rowEps s W) r) (a : Fin (r + 2)) :
    (w.1 a).1 ≫ (W.obj (op ⦋r⦌)).hom = baseOf s W r w :=
  congrArg Subtype.val (w.2.2 a 0)

/-- The tuple as `Over X`-points. -/
noncomputable def faceOver (w : MY (rowEps s W) r) (a : Fin (r + 2)) :
    Over.mk (baseOf s W r w) ⟶ W.obj (op ⦋r⦌) :=
  Over.homMk (w.1 a).1 (baseOf_spec s W r w a)

lemma fCompat_faceOver (w : MY (rowEps s W) r) : CoskFace.FCompat W r (faceOver s W r w) := by
  cases r with
  | zero => trivial
  | succ p =>
    intro i j hij
    apply Over.OverMorphism.ext
    exact congrArg Subtype.val (w.2.1 i j hij)

/-- The `Over X`-point of the matching object of a compatible tuple (face lemma). -/
noncomputable def liftOver (w : MY (rowEps s W) r) : Over.mk (baseOf s W r w) ⟶ MO W r :=
  CoskFace.faceLift r W (faceOver s W r w) (fCompat_faceOver s W r w)

/-- **The point of the matching object of a compatible tuple.** -/
noncomputable def facePtInv (w : MY (rowEps s W) r) : Pt ((MO W r).hom ≫ s) :=
  ⟨(liftOver s W r w).left, by
    rw [← Category.assoc, Over.w]
    change ((w.1 0).1 ≫ (W.obj (op ⦋r⦌)).hom) ≫ s = 𝟙 _
    rw [Category.assoc]
    exact (w.1 0).2⟩

theorem facePt_facePtInv (w : MY (rowEps s W) r) : facePt s W r (facePtInv s W r w) = w.1 := by
  funext i
  apply Subtype.ext
  have h := congrFun (CoskFace.faceTuple_faceLift r W (faceOver s W r w) (fCompat_faceOver s W r w)) i
  exact congrArg CommaMorphism.left h

theorem facePtInv_facePt (x : Pt ((MO W r).hom ≫ s)) :
    facePtInv s W r ⟨facePt s W r x, facePt_mem s W r x⟩ = x := by
  apply Subtype.ext
  let w : MY (rowEps s W) r := ⟨facePt s W r x, facePt_mem s W r x⟩
  have hb : x.1 ≫ (MO W r).hom = baseOf s W r w := by
    change _ = (x.1 ≫ (CoskFace.faceLeg r W 0).left) ≫ (W.obj (op ⦋r⦌)).hom
    rw [Category.assoc, Over.w]
  let g : Over.mk (baseOf s W r w) ⟶ MO W r := Over.homMk x.1 hb
  have : liftOver s W r w = g := by
    refine CoskFace.faceTuple_injective r W (funext fun i => ?_)
    rw [liftOver, CoskFace.faceTuple_faceLift]
    apply Over.OverMorphism.ext
    rfl
  exact congrArg CommaMorphism.left this

/-! ### The immersion into the wide fibre power -/

/-- The face map `M ⟶ W_r ×_X ⋯ ×_X W_r` (`r + 2` factors). -/
noncomputable def faceWide : (MO W r).left ⟶ wPow (W.obj (op ⦋r⦌)).hom (r + 1) :=
  WidePullback.lift (MO W r).hom (fun i => (CoskFace.faceLeg r W i).left) fun i => Over.w _

lemma faceWide_π (i : Fin (r + 2)) :
    faceWide W r ≫ WidePullback.π _ i = (CoskFace.faceLeg r W i).left :=
  WidePullback.lift_π _ _ _ _ i

lemma faceWide_base : faceWide W r ≫ WidePullback.base _ = (MO W r).hom :=
  WidePullback.lift_base _ _ _ _

/-- The face-compatibility pairs. -/
abbrev Pairs (p : ℕ) : Type := {q : Fin (p + 2) × Fin (p + 2) // q.1 ≤ q.2}

/-- The two face-compatibility maps out of the wide fibre power. -/
noncomputable def compU (p : ℕ) :
    wPow (W.obj (op ⦋p + 1⦌)).hom (p + 2) ⟶ ∏ᶜ fun _ : Pairs p => (W.obj (op ⦋p⦌)).left :=
  Pi.lift fun q => WidePullback.π _ q.1.2.succ ≫ (W.map (SimplexCategory.δ q.1.1).op).left

noncomputable def compV (p : ℕ) :
    wPow (W.obj (op ⦋p + 1⦌)).hom (p + 2) ⟶ ∏ᶜ fun _ : Pairs p => (W.obj (op ⦋p⦌)).left :=
  Pi.lift fun q => WidePullback.π _ q.1.1.castSucc ≫ (W.map (SimplexCategory.δ q.1.2).op).left

lemma faceWide_comp (p : ℕ) : faceWide W (p + 1) ≫ compU W p = faceWide W (p + 1) ≫ compV W p := by
  refine Pi.hom_ext _ _ fun q => ?_
  have h := CoskFace.fCompat_faceTuple (p + 1) W (𝟙 (MO W (p + 1))) q.1.1 q.1.2 q.2
  have h' := congrArg CommaMorphism.left h
  simp only [CoskFace.faceTuple, Category.id_comp, Over.comp_left] at h'
  rw [Category.assoc, Category.assoc, compU, compV, Pi.lift_comp_π, Pi.lift_comp_π, ← Category.assoc, ← Category.assoc,
    faceWide_π, faceWide_π]
  exact h'

/-- The face tuple of the equalizer. -/
noncomputable def eqFaces (p : ℕ) (a : Fin (p + 3)) :
    Over.mk (equalizer.ι (compU W p) (compV W p) ≫ WidePullback.base _) ⟶ W.obj (op ⦋p + 1⦌) :=
  Over.homMk (equalizer.ι (compU W p) (compV W p) ≫ WidePullback.π _ a)
    (by rw [Category.assoc, WidePullback.π_arrow]; rfl)

lemma fCompat_eqFaces (p : ℕ) : CoskFace.FCompat W (p + 1) (eqFaces W p) := by
  intro i j hij
  apply Over.OverMorphism.ext
  have := congrArg (· ≫ Pi.π (fun _ : Pairs p => (W.obj (op ⦋p⦌)).left) ⟨(i, j), hij⟩)
    (equalizer.condition (compU W p) (compV W p))
  simp only [Category.assoc, compU, compV, Pi.lift_comp_π] at this
  change (equalizer.ι (compU W p) (compV W p) ≫ WidePullback.π _ j.succ) ≫ _ =
    (equalizer.ι (compU W p) (compV W p) ≫ WidePullback.π _ i.castSucc) ≫ _
  rw [Category.assoc, Category.assoc]
  exact this

/-- The inverse of the comparison to the equalizer. -/
noncomputable def eqInvOver (p : ℕ) :
    Over.mk (equalizer.ι (compU W p) (compV W p) ≫ WidePullback.base _) ⟶ MO W (p + 1) :=
  CoskFace.faceLift (p + 1) W (eqFaces W p) (fCompat_eqFaces W p)

lemma eqInvOver_face (p : ℕ) (a : Fin (p + 3)) :
    (eqInvOver W p).left ≫ (CoskFace.faceLeg (p + 1) W a).left =
      equalizer.ι (compU W p) (compV W p) ≫ WidePullback.π _ a :=
  congrArg CommaMorphism.left (congrFun (CoskFace.faceTuple_faceLift (p + 1) W (eqFaces W p) (fCompat_eqFaces W p)) a)

/-- The face tuple of the fibre square (`r = 0`). -/
noncomputable def wideFaces (a : Fin 2) :
    Over.mk (WidePullback.base (fun _ : Fin 2 => (W.obj (op ⦋0⦌)).hom)) ⟶ W.obj (op ⦋0⦌) :=
  Over.homMk (WidePullback.π _ a) (WidePullback.π_arrow _ _)

/-- The inverse of the comparison to the fibre power for `r = 0`. -/
noncomputable def wideInvOver :
    Over.mk (WidePullback.base (fun _ : Fin 2 => (W.obj (op ⦋0⦌)).hom)) ⟶ MO W 0 :=
  CoskFace.faceLift 0 W (wideFaces W) trivial

lemma wideInvOver_face (a : Fin 2) :
    (wideInvOver W).left ≫ (CoskFace.faceLeg 0 W a).left = WidePullback.π _ a :=
  congrArg CommaMorphism.left (congrFun (CoskFace.faceTuple_faceLift 0 W (wideFaces W) trivial) a)

/-- A map into `M` is determined by its face composites and its base. -/
lemma MO_ext {T : Scheme.{0}} (g g' : T ⟶ (MO W r).left) (hb : g ≫ (MO W r).hom = g' ≫ (MO W r).hom)
    (h : ∀ i, g ≫ (CoskFace.faceLeg r W i).left = g' ≫ (CoskFace.faceLeg r W i).left) : g = g' := by
  let G : Over.mk (g' ≫ (MO W r).hom) ⟶ MO W r := Over.homMk g hb
  let G' : Over.mk (g' ≫ (MO W r).hom) ⟶ MO W r := Over.homMk g' rfl
  have : G = G' := CoskFace.faceTuple_injective r W (funext fun i => Over.OverMorphism.ext (h i))
  exact congrArg CommaMorphism.left this

/-- **The face map is an immersion.** -/
theorem isImmersion_faceWide : IsImmersion (faceWide W r) := by
  cases r with
  | zero =>
    have h1 : faceWide W 0 ≫ (wideInvOver W).left = 𝟙 _ := by
      refine MO_ext W 0 _ _ ?_ fun i => ?_
      · rw [Category.assoc, Over.w, Category.id_comp]
        exact faceWide_base W 0
      · rw [Category.assoc, wideInvOver_face, faceWide_π, Category.id_comp]
    have h2 : (wideInvOver W).left ≫ faceWide W 0 = 𝟙 _ := by
      refine WidePullback.hom_ext _ _ _ (fun i => ?_) ?_
      · rw [Category.assoc, faceWide_π, wideInvOver_face, Category.id_comp]
      · rw [Category.assoc, faceWide_base, Over.w, Category.id_comp]
        rfl
    haveI : IsIso (faceWide W 0) := ⟨⟨_, h1, h2⟩⟩
    infer_instance
  | succ p =>
    let e := equalizer.lift (faceWide W (p + 1)) (faceWide_comp W p)
    have he : e ≫ equalizer.ι (compU W p) (compV W p) = faceWide W (p + 1) := equalizer.lift_ι _ _
    have h1 : e ≫ (eqInvOver W p).left = 𝟙 _ := by
      refine MO_ext W (p + 1) _ _ ?_ fun i => ?_
      · rw [Category.assoc, Over.w, Category.id_comp]
        change e ≫ (equalizer.ι (compU W p) (compV W p) ≫ WidePullback.base _) = _
        rw [← Category.assoc, he]
        exact faceWide_base W (p + 1)
      · rw [Category.assoc, eqInvOver_face, ← Category.assoc, he, faceWide_π, Category.id_comp]
    have h2 : (eqInvOver W p).left ≫ e = 𝟙 _ := by
      refine equalizer.hom_ext ?_
      rw [Category.assoc, he, Category.id_comp]
      refine WidePullback.hom_ext _ _ _ (fun i => ?_) ?_
      · rw [Category.assoc, faceWide_π, eqInvOver_face]
      · rw [Category.assoc, faceWide_base, Over.w]
        rfl
    haveI : IsIso e := ⟨⟨_, h1, h2⟩⟩
    rw [← he]
    infer_instance

lemma faceWide_str : faceWide W r ≫ wStr s (W.obj (op ⦋r⦌)).hom (r + 1) = (MO W r).hom ≫ s := by
  rw [wStr, ← Category.assoc, faceWide_base]

lemma facePt_eq : facePt s W r = widePt s (W.obj (op ⦋r⦌)).hom (r + 1) ∘
    Pt.map _ (faceWide W r) (faceWide_str s W r) := by
  funext x i
  apply Subtype.ext
  change x.1 ≫ (CoskFace.faceLeg r W i).left = (x.1 ≫ faceWide W r) ≫ WidePullback.π _ i
  rw [Category.assoc, faceWide_π]

theorem isInducing_facePt : IsInducing (facePt s W r) := by
  haveI := isImmersion_faceWide W r
  rw [facePt_eq]
  exact (isInducing_widePt s _ (r + 1)).comp
    (isEmbedding_Pt_map_of_isImmersion (wStr s _ (r + 1)) (faceWide W r) _ (faceWide_str s W r)).isInducing

/-- **The analytic points of the matching object are the topological matching space** of the analytic row
(subspace of the product topology). -/
noncomputable def matchPtHomeo : Pt ((MO W r).hom ≫ s) ≃ₜ MY (rowEps s W) r :=
  Equiv.toHomeomorphOfIsInducing
    { toFun := fun x => ⟨facePt s W r x, facePt_mem s W r x⟩
      invFun := facePtInv s W r
      left_inv := facePtInv_facePt s W r
      right_inv := fun w => Subtype.ext (facePt_facePtInv s W r w) }
    (IsInducing.of_comp ((continuous_facePt s W r).subtype_mk _) continuous_subtype_val (isInducing_facePt s W r))

lemma matchPtHomeo_coe (x : Pt ((MO W r).hom ≫ s)) : (matchPtHomeo s W r x).1 = facePt s W r x := rfl

lemma matchingHom_str :
    StableAdams.EtaleHomotopyType.matchingHom W r ≫ (MO W r).hom ≫ s = (W.obj (op ⦋r + 1⦌)).hom ≫ s := by
  rw [← Category.assoc, Over.w]
  rfl

/-- **The scheme matching map is the topological matching map.** -/
theorem matchPtHomeo_matchingHom (y : Lv (rowY s W) (r + 1)) :
    matchPtHomeo s W r (Pt.map _ (StableAdams.EtaleHomotopyType.matchingHom W r) (matchingHom_str s W r) y) =
      μY (rowEps s W) r y := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  have h := congrArg CommaMorphism.left (congrFun (CoskFace.faceTuple_matchMap r W) i)
  change (y.1 ≫ StableAdams.EtaleHomotopyType.matchingHom W r) ≫ (CoskFace.faceLeg r W i).left =
    y.1 ≫ (W.map (SimplexCategory.δ i).op).left
  rw [Category.assoc]
  exact congrArg (y.1 ≫ ·) h

end matching

end AnRow

end StableAdams.AlgebraicPermutativeCategories
