module

public import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.Basic
public import Mathlib.Algebra.Group.End
public import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.Reversal
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# Left horn lifting for relative nerves

The last-vertex evaluation `ev t β = y_{β([m'])}(β) ∈ Y(b(β(m')))` determines a simplex `t` of the
relative nerve: `y_J(β) = Y(b(β(m') → max J)) ev t β`. Conversely a family of values satisfying the
last-vertex naturality equation defines a simplex. With this, a left horn `Λ^i[q] → R_B Y` over a base
chain `b` gives a horn `Λ^i[q] → Y(b(q))`; a Kan filler supplies the full top simplex, hence a lift.
So `R_B Y → N B` is a left fibration when every `Y(b)` is Kan, hence a coCartesian fibration with all
edges coCartesian; the canonical lift of `α : b → c` from `y` is the constant edge at `Y(α) y`.
-/

open CategoryTheory Simplicial Opposite SSet

namespace StableAdams.SectionedFibrationClassification

universe u

namespace RelNerve

variable {B : Type u} [SmallCategory B] {Y : B ⥤ SSet.{u}}

/-! ### The last-vertex evaluation -/

/-- The simplex `β` of `Δ[J]`. -/
def fs {m m' : ℕ} (J : Finset (Fin (m + 1))) (β₀ : ⦋m'⦌ ⟶ ⦋m⦌) (h : ∀ k, β₀.toOrderHom k ∈ J) :
    (stdSimplex.face.{u} J : SSet.{u}).obj (op ⦋m'⦌) :=
  ⟨stdSimplex.objEquiv.symm β₀, (stdSimplex.mem_face_iff J _).2 h⟩

variable (Y) in
/-- The transport `Y(b(k)) → Y(b(k'))` along `k ≤ k'`. -/
abbrev tr {m : ℕ} (b : ComposableArrows B m) {k k' : Fin (m + 1)} (h : k ≤ k') :
    Y.obj (b.obj k) ⟶ Y.obj (b.obj k') :=
  Y.map (b.map (homOfLE h))

lemma tr_refl {m : ℕ} (b : ComposableArrows B m) (k : Fin (m + 1)) (h : k ≤ k) : tr Y b h = 𝟙 _ := by
  rw [tr, show homOfLE h = 𝟙 k from Subsingleton.elim _ _, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]

lemma tr_comp {m : ℕ} (b : ComposableArrows B m) {k k' k'' : Fin (m + 1)} (h : k ≤ k') (h' : k' ≤ k'')
    (h'' : k ≤ k'') : tr Y b h ≫ tr Y b h' = tr Y b h'' := by
  rw [tr, tr, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  rfl

lemma eqToHom_tr {m : ℕ} (b : ComposableArrows B m) {k k' : Fin (m + 1)} (e : k = k') :
    eqToHom (congrArg (fun k => Y.obj (b.obj k)) e) = tr Y b e.le := by
  subst e
  rw [tr_refl, eqToHom_refl]

/-- The top value `y_{[m]}(id) ∈ Y(b(m))_m`. -/
noncomputable def topv {m : ℕ} (t : Simp Y m) : (Y.obj (t.b.obj (Fin.last m))).obj (op ⦋m⦌) :=
  (tr Y t.b (Fin.le_last _)).app _
    ((t.y Finset.univ Finset.univ_nonempty).app _ (fs _ (𝟙 _) (fun _ => Finset.mem_univ _)))

/-- **The last-vertex evaluation** `ev t β = y_{β([m'])}(β) ∈ Y(b(β(m')))_{m'}`. -/
noncomputable def ev {m : ℕ} (t : Simp Y m) {m' : ℕ} (β₀ : ⦋m'⦌ ⟶ ⦋m⦌) :
    (Y.obj (t.b.obj (β₀.toOrderHom (Fin.last m')))).obj (op ⦋m'⦌) :=
  topv (mapSimp Y β₀ t)

/-- **Reconstruction**: `y_J(β) = Y(b(β(m') → max J)) ev t β`. -/
lemma y_app_fs {m : ℕ} (t : Simp Y m) (J : Finset (Fin (m + 1))) (hJ : J.Nonempty) {m' : ℕ}
    (β₀ : ⦋m'⦌ ⟶ ⦋m⦌) (h : ∀ k, β₀.toOrderHom k ∈ J) :
    (t.y J hJ).app _ (fs J β₀ h) = (tr Y t.b (J.le_max' _ (h _))).app _ (ev t β₀) := by
  set K := Finset.univ.image β₀.toOrderHom with hK
  have hKne : K.Nonempty := Finset.univ_nonempty.image _
  have hKJ : K ⊆ J := by
    intro k hk
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hk
    exact h a
  have hc := congrArg (fun φ => φ.app (op ⦋m'⦌) (fs K β₀ (fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k))))
    (t.compat K J hKne hJ hKJ)
  change (t.y J hJ).app _ (fs J β₀ h) = _ at hc
  rw [hc]
  have e2 : (restr β₀ Finset.univ).app (op ⦋m'⦌) (fs Finset.univ (𝟙 _) (fun _ => Finset.mem_univ _)) =
      fs K β₀ (fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)) :=
    Subtype.ext ((stdSimplex.objEquiv_symm_comp (m := op ⦋m'⦌) (𝟙 _) β₀).symm.trans
      (congrArg stdSimplex.objEquiv.symm (Category.id_comp β₀)))
  have e3 : ev t β₀ = (tr Y (mapSimp Y β₀ t).b (Fin.le_last _)).app _
      ((eqToHom (congrArg (fun k => Y.obj (t.b.obj k)) (max'_image_eq β₀ Finset.univ Finset.univ_nonempty))).app _
        ((t.y K hKne).app _ (fs K β₀ (fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k))))) := by
    rw [← e2]; rfl
  rw [e3]
  change _ = ((t.y K hKne) ≫ eqToHom (congrArg (fun k => Y.obj (t.b.obj k)) (max'_image_eq β₀ Finset.univ _)) ≫
      tr Y (mapSimp Y β₀ t).b (Fin.le_last _) ≫ tr Y t.b _).app _
        (fs K β₀ (fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  refine congrArg (fun φ : (stdSimplex.face.{u} K : SSet.{u}) ⟶ Y.obj (t.b.obj (J.max' hJ)) => φ.app (op ⦋m'⦌)
    (fs K β₀ (fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)))) ?_
  rw [eqToHom_tr]
  simp only [tr]
  erw [← Y.map_comp, ← Y.map_comp]
  refine congrArg (fun f => t.y K hKne ≫ Y.map f) ?_
  change _ = t.b.map _ ≫ t.b.map _ ≫ t.b.map _
  erw [← t.b.map_comp, ← t.b.map_comp]
  exact congrArg t.b.map (Subsingleton.elim _ _)
  all_goals exact max'_image_eq β₀ Finset.univ Finset.univ_nonempty

lemma eqToHom_app_heq {X X' : SSet.{u}} (e : X = X') {U : SimplexCategoryᵒᵖ} (x : X.obj U) :
    HEq ((eqToHom e).app U x) x := by
  subst e; rfl

lemma topv_heq {m : ℕ} {t₁ t₂ : Simp Y m} (e : t₁ = t₂) : HEq (topv t₁) (topv t₂) := by
  subst e; rfl

lemma ev_comp {m m' m'' : ℕ} (t : Simp Y m) (β₀ : ⦋m'⦌ ⟶ ⦋m⦌) (θ : ⦋m''⦌ ⟶ ⦋m'⦌) :
    ev (mapSimp Y β₀ t) θ = ev t (θ ≫ β₀) :=
  eq_of_heq (topv_heq (mapSimp_comp θ β₀ t).symm)

lemma fs_map {m m' m'' : ℕ} (J : Finset (Fin (m + 1))) (β₀ : ⦋m'⦌ ⟶ ⦋m⦌) (h : ∀ k, β₀.toOrderHom k ∈ J)
    (θ : ⦋m''⦌ ⟶ ⦋m'⦌) :
    (stdSimplex.face.{u} J : SSet.{u}).map θ.op (fs J β₀ h) = fs J (θ ≫ β₀) (fun k => h _) := rfl

lemma fs_map_id {m m' : ℕ} (J : Finset (Fin (m + 1))) (h : ∀ k, (𝟙 ⦋m⦌ : ⦋m⦌ ⟶ ⦋m⦌).toOrderHom k ∈ J)
    (θ : ⦋m'⦌ ⟶ ⦋m⦌) (h' : ∀ k, θ.toOrderHom k ∈ J) :
    (stdSimplex.face.{u} J : SSet.{u}).map θ.op (fs J (𝟙 _) h) = fs J θ h' :=
  Subtype.ext ((stdSimplex.objEquiv_symm_comp (m := op ⦋m'⦌) θ (𝟙 _)).symm.trans
    (congrArg stdSimplex.objEquiv.symm (Category.comp_id θ)))

/-- **Last-vertex naturality**: `θ^* ev t β = Y(b(β θ (m'') → β (m'))) ev t (β θ)`. -/
lemma ev_map {m m' m'' : ℕ} (t : Simp Y m) (β₀ : ⦋m'⦌ ⟶ ⦋m⦌) (θ : ⦋m''⦌ ⟶ ⦋m'⦌) :
    (Y.obj (t.b.obj (β₀.toOrderHom (Fin.last m')))).map θ.op (ev t β₀) =
      (tr Y t.b (β₀.toOrderHom.monotone (Fin.le_last (θ.toOrderHom (Fin.last m''))))).app _ (ev t (θ ≫ β₀)) := by
  have h2 := y_app_fs (mapSimp Y β₀ t) Finset.univ Finset.univ_nonempty θ (fun _ => Finset.mem_univ _)
  rw [ev_comp] at h2
  change (Y.obj ((mapSimp Y β₀ t).b.obj (Fin.last m'))).map θ.op
    ((tr Y (mapSimp Y β₀ t).b (Fin.le_last _)).app _
      (((mapSimp Y β₀ t).y Finset.univ Finset.univ_nonempty).app _ (fs _ (𝟙 _) (fun _ => Finset.mem_univ _)))) = _
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
  change (tr Y (mapSimp Y β₀ t).b _).app _ (((mapSimp Y β₀ t).y Finset.univ Finset.univ_nonempty).app _
    (fs Finset.univ θ (fun _ => Finset.mem_univ _))) = _
  rw [h2]
  change ((tr Y (mapSimp Y β₀ t).b _ ≫ tr Y (mapSimp Y β₀ t).b (Fin.le_last _)).app _ _) = _
  rw [tr_comp _ _ _ (Fin.le_last _)]
  rfl

/-- **A simplex is determined by its chain and its last-vertex evaluations.** -/
lemma ext_ev {m : ℕ} {t t' : Simp Y m} (hb : t.b = t'.b)
    (hev : ∀ (m' : ℕ) (β₀ : ⦋m'⦌ ⟶ ⦋m⦌), HEq (ev t β₀) (ev t' β₀)) : t = t' := by
  rcases t with ⟨b, y, c⟩
  rcases t' with ⟨b', y', c'⟩
  change b = b' at hb
  subst hb
  refine Simp.ext' rfl fun J hJ => ?_
  change y J hJ = y' J hJ ≫ 𝟙 _
  rw [Category.comp_id]
  ext ⟨⟨m'⟩⟩ x
  obtain ⟨x, hx⟩ := x
  have hx' : ∀ k, (stdSimplex.objEquiv x).toOrderHom k ∈ J := (stdSimplex.mem_face_iff J _).1 hx
  have e : (⟨x, hx⟩ : (stdSimplex.face.{u} J : SSet.{u}).obj (op ⦋m'⦌)) = fs J (stdSimplex.objEquiv x) hx' :=
    Subtype.ext (stdSimplex.objEquiv.symm_apply_apply x).symm
  rw [e]
  have h1 := y_app_fs (⟨b, y, c⟩ : Simp Y m) J hJ (stdSimplex.objEquiv x) hx'
  have h2 := y_app_fs (⟨b, y', c'⟩ : Simp Y m) J hJ (stdSimplex.objEquiv x) hx'
  refine h1.trans (h2.trans ?_).symm
  rw [eq_of_heq (hev m' (stdSimplex.objEquiv x))]

/-! ### Simplices from last-vertex families -/

variable (Y) in
/-- A family of last-vertex values `z_β ∈ Y(b(β(m')))_{m'}` satisfying last-vertex naturality. -/
structure LVFam {q : ℕ} (b : ComposableArrows B q) where
  /-- the values -/
  z : ∀ {m' : ℕ} (β₀ : ⦋m'⦌ ⟶ ⦋q⦌), (Y.obj (b.obj (β₀.toOrderHom (Fin.last m')))).obj (op ⦋m'⦌)
  nat : ∀ {m' m'' : ℕ} (β₀ : ⦋m'⦌ ⟶ ⦋q⦌) (θ : ⦋m''⦌ ⟶ ⦋m'⦌),
    (Y.obj (b.obj (β₀.toOrderHom (Fin.last m')))).map θ.op (z β₀) =
      (tr Y b (β₀.toOrderHom.monotone (Fin.le_last (θ.toOrderHom (Fin.last m''))))).app _ (z (θ ≫ β₀))

lemma tr_app_injective {m : ℕ} (b : ComposableArrows B m) {k k' : Fin (m + 1)} (e : k = k') (h : k ≤ k')
    (U : SimplexCategoryᵒᵖ) : Function.Injective ((tr Y b h).app U) := by
  subst e
  rw [tr_refl]
  exact fun _ _ h => h

namespace LVFam

variable {q : ℕ} {b : ComposableArrows B q} (F : LVFam Y b)

lemma mem_of_face {J : Finset (Fin (q + 1))} {U : SimplexCategoryᵒᵖ}
    (x : (stdSimplex.face.{u} J : SSet.{u}).obj U) :
    ∀ k, (stdSimplex.objEquiv x.1).toOrderHom k ∈ J :=
  (stdSimplex.mem_face_iff (d := U.unop.len) J x.1).1 x.2

/-- The simplex `y_J` of the family. -/
noncomputable def yJ (J : Finset (Fin (q + 1))) (hJ : J.Nonempty) :
    (stdSimplex.face.{u} J : SSet.{u}) ⟶ Y.obj (b.obj (J.max' hJ)) where
  app U := ↾fun x => (tr Y b (J.le_max' _ (mem_of_face x (Fin.last _)))).app U (F.z (stdSimplex.objEquiv x.1))
  naturality U V f := by
    ext x
    change (tr Y b _).app V (F.z (f.unop ≫ stdSimplex.objEquiv x.1)) =
      (Y.obj (b.obj (J.max' hJ))).map f ((tr Y b _).app U (F.z (stdSimplex.objEquiv x.1)))
    rw [← NatTrans.naturality_apply]
    have hn := F.nat (m' := U.unop.len) (m'' := V.unop.len) (stdSimplex.objEquiv x.1) f.unop
    change _ = (tr Y b _).app V ((Y.obj (b.obj _)).map f (F.z (stdSimplex.objEquiv x.1)))
    erw [hn]
    change _ = ((tr Y b _ ≫ tr Y b _).app V _)
    rw [tr_comp _ _ _ (J.le_max' _ (mem_of_face x _))]
    rfl

/-- **The simplex of `R_B Y` determined by a last-vertex family.** -/
noncomputable def toSimp : Simp Y q where
  b := b
  y := F.yJ
  compat I J hI hJ h := by
    ext U x
    change (tr Y b _).app U (F.z (stdSimplex.objEquiv x.1)) =
      ((tr Y b _ ≫ tr Y b _).app U (F.z (stdSimplex.objEquiv x.1)))
    rw [tr_comp _ _ _ (J.le_max' _ (h (mem_of_face x (Fin.last _))))]

/-- **Its last-vertex evaluations are the given values.** -/
lemma ev_toSimp {m' : ℕ} (β₀ : ⦋m'⦌ ⟶ ⦋q⦌) : ev F.toSimp β₀ = F.z β₀ := by
  have hK : (Finset.univ.image β₀.toOrderHom).Nonempty := Finset.univ_nonempty.image _
  have h1 := y_app_fs F.toSimp _ hK β₀ (fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k))
  refine tr_app_injective b ?_ _ _ (h1.symm.trans ?_)
  · exact ((max'_image_eq β₀ Finset.univ Finset.univ_nonempty).trans
      (congrArg β₀.toOrderHom (Fin.le_antisymm (Fin.le_last _) (Finset.le_max' _ _ (Finset.mem_univ _))))).symm
  · rfl

end LVFam

/-! ### Transport of top values -/

/-- `θ^* (top value) = Y(b(θ(m') → m)) (top value of θ^* t)`. -/
lemma topv_map {m m' : ℕ} (t : Simp Y m) (θ : ⦋m'⦌ ⟶ ⦋m⦌) :
    (Y.obj (t.b.obj (Fin.last m))).map θ.op (topv t) =
      (tr Y t.b (Fin.le_last (θ.toOrderHom (Fin.last m')))).app _ (topv (mapSimp Y θ t)) := by
  have h2 := y_app_fs t Finset.univ Finset.univ_nonempty θ (fun _ => Finset.mem_univ _)
  change (Y.obj (t.b.obj (Fin.last m))).map θ.op
    ((tr Y t.b (Fin.le_last _)).app _
      ((t.y Finset.univ Finset.univ_nonempty).app _ (fs _ (𝟙 _) (fun _ => Finset.mem_univ _)))) = _
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, fs_map_id _ _ _ (fun _ => Finset.mem_univ _), h2]
  change ((tr Y t.b _ ≫ tr Y t.b (Fin.le_last _)).app _ _) = _
  rw [tr_comp _ _ _ (Fin.le_last _)]
  rfl

lemma topv_transport {m m' : ℕ} (t : Simp Y m) (c : ComposableArrows B m) (eb : t.b = c)
    (θ : ⦋m'⦌ ⟶ ⦋m⦌) (t' : Simp Y m') (e1 : t' = mapSimp Y θ t) (c' : ComposableArrows B m')
    (hc' : c' = c.whiskerLeft (SimplexCategory.toCat.map θ).toFunctor) (eb' : t'.b = c') :
    (Y.obj (c.obj (Fin.last m))).map θ.op
        ((eqToHom (congrArg (fun c : ComposableArrows B m => Y.obj (c.obj (Fin.last m))) eb)).app _ (topv t)) =
      (tr Y c (Fin.le_last (θ.toOrderHom (Fin.last m')))).app _
        ((eqToHom (show Y.obj (t'.b.obj (Fin.last m')) = Y.obj (c.obj (θ.toOrderHom (Fin.last m'))) by
          rw [eb', hc']; rfl)).app _ (topv t')) := by
  subst e1 hc'
  rcases t with ⟨b, y, cp⟩
  change b = c at eb
  subst eb
  exact topv_map (Y := Y) (⟨b, y, cp⟩ : Simp Y m) θ

/-! ### Horn filling -/

section Horn

/-- The base chain of a simplex of `N B`. -/
abbrev bch {n : ℕ} (σ : Δ[n] ⟶ nerve B) : ComposableArrows B n := yonedaEquiv σ

variable {n : ℕ} {i : Fin (n + 2)} (h : (Λ[n + 1, i] : SSet.{u}) ⟶ RN Y) (σ : Δ[n + 1] ⟶ nerve B)
  (w : h ≫ proj Y = Λ[n + 1, i].ι ≫ σ)

include w in
lemma hbx {m : ℕ} (x : (Λ[n + 1, i] : SSet.{u}).obj (op ⦋m⦌)) :
    (h.app _ x : Simp Y m).b = (nerve B).map (stdSimplex.objEquiv x.1).op (bch σ) := by
  have e := congrArg (fun φ => φ.app (op ⦋m⦌) x) w
  refine e.trans ?_
  change _ = (nerve B).map (stdSimplex.objEquiv x.1).op (yonedaEquiv σ)
  rw [yonedaEquiv_naturality]
  change σ.app _ x.1 = σ.app _ ((SSet.stdSimplex.map (stdSimplex.objEquiv x.1)).app _ (stdSimplex.objEquiv.symm (𝟙 _)))
  rw [← stdSimplex.objEquiv_symm_comp, Category.id_comp, Equiv.symm_apply_apply]

/-- The value of the horn at `x`, transported into `Y(b(x(m)))`. -/
noncomputable def Zx {m : ℕ} (x : (Λ[n + 1, i] : SSet.{u}).obj (op ⦋m⦌)) :
    (Y.obj ((bch σ).obj ((stdSimplex.objEquiv x.1).toOrderHom (Fin.last m)))).obj (op ⦋m⦌) :=
  (eqToHom (congrArg (fun c : ComposableArrows B m => Y.obj (c.obj (Fin.last m))) (hbx h σ w x))).app _
    (topv (h.app _ x))

lemma Zx_nat {m m' : ℕ} (x : (Λ[n + 1, i] : SSet.{u}).obj (op ⦋m⦌)) (θ : ⦋m'⦌ ⟶ ⦋m⦌) :
    (Y.obj ((bch σ).obj ((stdSimplex.objEquiv x.1).toOrderHom (Fin.last m)))).map θ.op (Zx h σ w x) =
      (tr Y (bch σ) ((stdSimplex.objEquiv x.1).toOrderHom.monotone (Fin.le_last _))).app _
        (Zx h σ w ((Λ[n + 1, i] : SSet.{u}).map θ.op x)) :=
  topv_transport (h.app _ x) ((nerve B).map (stdSimplex.objEquiv x.1).op (bch σ)) (hbx h σ w x) θ
    (h.app _ ((Λ[n + 1, i] : SSet.{u}).map θ.op x)) (NatTrans.naturality_apply h θ.op x)
    ((nerve B).map (stdSimplex.objEquiv ((Λ[n + 1, i] : SSet.{u}).map θ.op x).1).op (bch σ)) rfl (hbx h σ w _)

/-- **The induced horn** `Λ^i[q] → Y(b(q))`. -/
noncomputable def hornY : (Λ[n + 1, i] : SSet.{u}) ⟶ Y.obj ((bch σ).obj (Fin.last (n + 1))) where
  app U := ↾fun x => (tr Y (bch σ) (Fin.le_last _)).app U (Zx h σ w (m := U.unop.len) x)
  naturality U V f := by
    ext x
    change (tr Y (bch σ) (Fin.le_last _)).app V (Zx h σ w ((Λ[n + 1, i] : SSet.{u}).map f x)) =
      (Y.obj _).map f ((tr Y (bch σ) (Fin.le_last _)).app U (Zx h σ w (m := U.unop.len) x))
    rw [← NatTrans.naturality_apply]
    erw [Zx_nat h σ w (m := U.unop.len) (m' := V.unop.len) x f.unop]
    change _ = ((tr Y _ _ ≫ tr Y _ _).app V _)
    rw [tr_comp _ _ _ (Fin.le_last _)]
    rfl

omit [SmallCategory B] in
lemma last_of_not_mem_horn (hi : i < Fin.last (n + 1)) {m : ℕ} (β₀ : ⦋m⦌ ⟶ ⦋n + 1⦌)
    (hβ : stdSimplex.objEquiv.symm β₀ ∉ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋m⦌)) :
    β₀.toOrderHom (Fin.last m) = Fin.last (n + 1) := by
  rw [mem_horn_iff, not_not] at hβ
  have hl : Fin.last (n + 1) ∈ Set.range (stdSimplex.asOrderHom (stdSimplex.objEquiv.{u}.symm β₀)) ∪ {i} :=
    hβ ▸ Set.mem_univ _
  rcases hl with ⟨k, hk⟩ | hk
  · exact le_antisymm (Fin.le_last _) (hk ▸ β₀.toOrderHom.monotone (Fin.le_last k))
  · exact absurd (Set.mem_singleton_iff.1 hk) (ne_of_gt hi)

variable (hi : i < Fin.last (n + 1)) (w' : Δ[n + 1] ⟶ Y.obj ((bch σ).obj (Fin.last (n + 1))))
  (hw : hornY h σ w = Λ[n + 1, i].ι ≫ w')

open scoped Classical in
/-- The values of the lift: from the horn where defined, else from the filler. -/
noncomputable def zfill {m : ℕ} (β₀ : ⦋m⦌ ⟶ ⦋n + 1⦌) :
    (Y.obj ((bch σ).obj (β₀.toOrderHom (Fin.last m)))).obj (op ⦋m⦌) :=
  if hβ : stdSimplex.objEquiv.symm β₀ ∈ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) then
    Zx h σ w ⟨_, hβ⟩
  else (tr Y (bch σ) (le_of_eq (last_of_not_mem_horn hi β₀ hβ).symm)).app _ (w'.app _ (stdSimplex.objEquiv.symm β₀))

lemma zfill_pos {m : ℕ} (β₀ : ⦋m⦌ ⟶ ⦋n + 1⦌)
    (hβ : stdSimplex.objEquiv.symm β₀ ∈ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋m⦌)) :
    zfill h σ w hi w' β₀ = Zx h σ w ⟨_, hβ⟩ := dite_eq_left hβ

lemma zfill_neg {m : ℕ} (β₀ : ⦋m⦌ ⟶ ⦋n + 1⦌)
    (hβ : stdSimplex.objEquiv.symm β₀ ∉ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋m⦌)) :
    zfill h σ w hi w' β₀ =
      (tr Y (bch σ) (le_of_eq (last_of_not_mem_horn hi β₀ hβ).symm)).app _ (w'.app _ (stdSimplex.objEquiv.symm β₀)) :=
  dite_eq_right hβ

include hw in
lemma w'_horn {m : ℕ} (x : (Λ[n + 1, i] : SSet.{u}).obj (op ⦋m⦌)) :
    w'.app _ x.1 = (tr Y (bch σ) (Fin.le_last _)).app _ (Zx h σ w x) :=
  (congrArg (fun φ => φ.app (op ⦋m⦌) x) hw).symm

lemma mem_horn_comp {m m' : ℕ} (β₀ : ⦋m⦌ ⟶ ⦋n + 1⦌) (θ : ⦋m'⦌ ⟶ ⦋m⦌)
    (hβ : stdSimplex.objEquiv.symm β₀ ∈ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋m⦌)) :
    stdSimplex.objEquiv.symm (θ ≫ β₀) ∈ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋m'⦌) :=
  ((Λ[n + 1, i] : SSet.{u}).map θ.op ⟨_, hβ⟩).2

/-- **The values of the lift are last-vertex natural.** -/
noncomputable def famFill (hw' : hornY h σ w = Λ[n + 1, i].ι ≫ w') : LVFam Y (bch σ) where
  z β₀ := zfill h σ w hi w' β₀
  nat {m' m''} β₀ θ := by
    by_cases hβ : stdSimplex.objEquiv.symm β₀ ∈ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋m'⦌)
    · have hθ := mem_horn_comp β₀ θ hβ
      change (Y.obj _).map θ.op (zfill h σ w hi w' β₀) = (tr Y _ _).app _ (zfill h σ w hi w' (θ ≫ β₀))
      rw [zfill_pos h σ w hi w' β₀ hβ, zfill_pos h σ w hi w' _ hθ]
      exact Zx_nat h σ w ⟨_, hβ⟩ θ
    · change (Y.obj _).map θ.op (zfill h σ w hi w' β₀) = (tr Y _ _).app _ (zfill h σ w hi w' (θ ≫ β₀))
      rw [zfill_neg h σ w hi w' β₀ hβ, ← NatTrans.naturality_apply]
      erw [← NatTrans.naturality_apply w']
      change (tr Y (bch σ) _).app _ (w'.app _ (stdSimplex.objEquiv.symm (θ ≫ β₀))) = _
      by_cases hθ : stdSimplex.objEquiv.symm (θ ≫ β₀) ∈ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋m''⦌)
      · rw [zfill_pos h σ w hi w' _ hθ, w'_horn h σ w w' hw' ⟨_, hθ⟩]
        change ((tr Y _ _ ≫ tr Y _ _).app _ _) = _
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (tr_comp _ _ _ _) _) _
      · rw [zfill_neg h σ w hi w' _ hθ]
        change _ = ((tr Y _ _ ≫ tr Y _ _).app _ _)
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (tr_comp _ _ _ _) _) _).symm

/-- **The lift.** -/
noncomputable def lift (hw : hornY h σ w = Λ[n + 1, i].ι ≫ w') : Δ[n + 1] ⟶ RN Y :=
  SSet.yonedaEquiv.symm (show (RN Y).obj (op ⦋n + 1⦌) from (famFill h σ w hi w' hw).toSimp)

lemma lift_proj : lift h σ w hi w' hw ≫ proj Y = σ := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, lift, Equiv.apply_symm_apply]
  rfl

lemma horn_lift : Λ[n + 1, i].ι ≫ lift h σ w hi w' hw = h := by
  ext ⟨⟨m⟩⟩ x
  change (RN Y).map (stdSimplex.objEquiv x.1).op ((famFill h σ w hi w' hw).toSimp) = h.app _ x
  refine ext_ev (hbx h σ w x).symm fun m' θ => ?_
  have hθ := mem_horn_comp (stdSimplex.objEquiv x.1) θ (by rw [Equiv.symm_apply_apply]; exact x.2)
  have e1 : ev (mapSimp Y (stdSimplex.objEquiv x.1) (famFill h σ w hi w' hw).toSimp) θ =
      Zx h σ w ⟨_, hθ⟩ := by
    rw [ev_comp, LVFam.ev_toSimp]
    exact zfill_pos h σ w hi w' _ hθ
  exact (heq_of_eq e1).trans ((eqToHom_app_heq _ _).trans (topv_heq (NatTrans.naturality_apply h θ.op x)))

end Horn

/-! ### The bar simplices `y_J = Y(b(0 → max J)) x|_J` -/

variable (Y) in
/-- The last-vertex family `z_β = Y(b(0 → β(m'))) β^* x` of `x ∈ Y(b 0)_q`. -/
noncomputable def barFam {q : ℕ} (b : ComposableArrows B q) (x : (Y.obj (b.obj 0)).obj (op ⦋q⦌)) : LVFam Y b where
  z β₀ := (tr Y b (Fin.zero_le _)).app _ ((Y.obj (b.obj 0)).map β₀.op x)
  nat β₀ θ := by
    rw [← NatTrans.naturality_apply, ← CategoryTheory.Functor.map_comp_apply]
    change (tr Y b _).app _ ((Y.obj (b.obj 0)).map (θ ≫ β₀).op x) = ((tr Y b _ ≫ tr Y b _).app _ _)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (tr_comp _ _ _ _) _) _).symm

variable (Y) in
/-- **The bar simplex** of `x ∈ Y(b 0)_q`: `y_J = Y(b(0 → max J)) x|_{Δ[J]}`. -/
noncomputable def barSimp {q : ℕ} (b : ComposableArrows B q) (x : (Y.obj (b.obj 0)).obj (op ⦋q⦌)) : Simp Y q :=
  (barFam Y b x).toSimp

lemma ev_barSimp {q : ℕ} (b : ComposableArrows B q) (x : (Y.obj (b.obj 0)).obj (op ⦋q⦌)) {m' : ℕ}
    (β₀ : ⦋m'⦌ ⟶ ⦋q⦌) :
    ev (barSimp Y b x) β₀ = (tr Y b (Fin.zero_le _)).app _ ((Y.obj (b.obj 0)).map β₀.op x) :=
  LVFam.ev_toSimp _ _

lemma barSimp_b {q : ℕ} (b : ComposableArrows B q) (x : (Y.obj (b.obj 0)).obj (op ⦋q⦌)) :
    (barSimp Y b x).b = b := rfl

lemma barSimp_congr {q : ℕ} {b b' : ComposableArrows B q} (e : b = b') (x : (Y.obj (b.obj 0)).obj (op ⦋q⦌))
    (x' : (Y.obj (b'.obj 0)).obj (op ⦋q⦌)) (hx : HEq x x') : barSimp Y b x = barSimp Y b' x' := by
  subst e
  rw [eq_of_heq hx]

/-- **Operators on bar simplices**: `θ^* β(b, x) = β(b θ, Y(b(0 → θ 0)) θ^* x)`. -/
lemma mapSimp_barSimp {p q : ℕ} (b : ComposableArrows B q) (x : (Y.obj (b.obj 0)).obj (op ⦋q⦌))
    (θ : ⦋p⦌ ⟶ ⦋q⦌) :
    mapSimp Y θ (barSimp Y b x) = barSimp Y (b.whiskerLeft (SimplexCategory.toCat.map θ).toFunctor)
      ((tr Y b (Fin.zero_le (θ.toOrderHom 0))).app _ ((Y.obj (b.obj 0)).map θ.op x)) := by
  refine ext_ev rfl fun m' β₀ => heq_of_eq ?_
  refine (ev_comp _ _ _).trans ((ev_barSimp b x (β₀ ≫ θ)).trans (Eq.trans ?_ (ev_barSimp (b.whiskerLeft (SimplexCategory.toCat.map θ).toFunctor)
    ((tr Y b (Fin.zero_le (θ.toOrderHom 0))).app _ ((Y.obj (b.obj 0)).map θ.op x)) β₀).symm))
  change _ = (tr Y b _).app _ ((Y.obj (b.obj (θ.toOrderHom 0))).map β₀.op ((tr Y b _).app _ _))
  rw [← NatTrans.naturality_apply, ← CategoryTheory.Functor.map_comp_apply]
  change _ = ((tr Y b _ ≫ tr Y b _).app _ _)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (tr_comp _ _ _ _) _) _).symm

lemma tr_const (b : B) {m : ℕ} {k k' : Fin (m + 1)} (h : k ≤ k') :
    tr Y ((Functor.const (Fin (m + 1))).obj b) h = 𝟙 _ := by
  rw [tr, Functor.const_obj_map]
  exact Y.map_id b

/-- **The fiber simplices are the bar simplices of constant chains.** -/
lemma fiberSimp_eq_barSimp (b : B) {q : ℕ} (x : (Y.obj b).obj (op ⦋q⦌)) :
    fiberSimp Y b x = barSimp Y ((Functor.const (Fin (q + 1))).obj b) x := by
  refine ext_ev rfl fun m' β₀ => heq_of_eq ?_
  rw [ev_barSimp, tr_const]
  have hK : (Finset.univ.image β₀.toOrderHom).Nonempty := Finset.univ_nonempty.image _
  have h1 := y_app_fs (fiberSimp Y b x) _ hK β₀ (fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k))
  erw [tr_const] at h1
  exact h1.symm.trans (yonedaEquiv_symm_app x _)

/-! ### The canonical lift of an arrow -/

/-! ### The left fibration -/

/-- **If every `Y(b)` is Kan, `R_B Y → N B` is a left fibration.** -/
theorem proj_leftFibration [∀ b, KanComplex (Y.obj b)] : leftFibrations (proj Y) := by
  rintro _ _ _ ⟨i, hi⟩
  refine ⟨fun {h σ} sq => ?_⟩
  obtain ⟨w', hw⟩ := KanComplex.hornFilling (hornY h σ sq.w)
  exact ⟨⟨⟨lift h σ sq.w hi w' hw, horn_lift h σ sq.w hi w' hw, lift_proj h σ sq.w hi w' hw⟩⟩⟩

end RelNerve

end StableAdams.SectionedFibrationClassification
