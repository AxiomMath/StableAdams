module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.IteratedComparison
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Coordinates on May's category

A May object can be transported along any family of isomorphisms `u_S : b_S → c_S` that is the
identity on the empty part: the comparisons become `u_{S∪T} ≫ i_{S,T} ≫ (u_S⁻¹ ⊗ u_T⁻¹)`.
Every May object is the transport of the ordered-tensor object `J(P a)` along the components of
May's iterated comparison `γ_a`. This gives coordinates on objects: the singleton family together
with the forward comparisons `γ_T`.
-/

open CategoryTheory MonoidalCategory

namespace StableAdams.SectionedFibrationClassification

universe u w

open RigidSubset Shuffle PermCat

variable {P : PermCat.{u}} {A : Type w} [DecidableEq A] {a₀ : A}

namespace PermCat

lemma tensorMor_ident_left_of_eq_unit {X : P.Ob} (hX : X = P.unit) (m : P.Mor) :
    P.tensorMor (P.ident X) m = m := by subst hX; exact P.unit_tensorMor m

lemma tensorMor_ident_right_of_eq_unit {X : P.Ob} (hX : X = P.unit) (m : P.Mor) :
    P.tensorMor m (P.ident X) = m := by subst hX; exact P.tensorMor_unit m

end PermCat

namespace MayObj

omit [DecidableEq A] in
lemma val_congr_family {b c : RigidSubset A a₀ → P.Obj} (u : ∀ S, b S ⟶ c S)
    {S S' : RigidSubset A a₀} (h : S = S') :
    ((u S : _ ⟶ _) : ArrowCat.Hom _ _ _).val = ((u S' : _ ⟶ _) : ArrowCat.Hom _ _ _).val := by
  subst h; rfl

lemma hom_inv_val {X Y : P.Obj} (f : X ⟶ Y) [IsIso f] (e) :
    P.comp ((f : _ ⟶ _) : ArrowCat.Hom _ _ _).val ((inv f : _ ⟶ _) : ArrowCat.Hom _ _ _).val e =
      P.ident X :=
  congrArg (fun k => ((k : _ ⟶ _) : ArrowCat.Hom _ _ _).val) (IsIso.hom_inv_id f)

omit [DecidableEq A] in
lemma eqToHom_comp_family {b c : RigidSubset A a₀ → P.Obj} (u : ∀ S, b S ⟶ c S)
    {S S' : RigidSubset A a₀} (h : S = S') :
    eqToHom (congrArg b h) ≫ u S' = u S ≫ eqToHom (congrArg c h) := by
  subst h; simp

/-- Transport of a May object along a family of isomorphisms into it. -/
noncomputable def transport (c : MayObj P A a₀) (b : RigidSubset A a₀ → P.Obj) (hb : b ⊥ = P.unit)
    (u : ∀ S, b S ⟶ c.ob S) [∀ S, IsIso (u S)]
    (hu : u ⊥ = eqToHom (hb.trans c.ob_bot.symm)) : MayObj P A a₀ where
  ob := b
  ob_bot := hb
  cmp S T h := u (S ⊔ T) ≫ c.cmp S T h ≫ (inv (u S) ⊗ₘ inv (u T))
  isIso_cmp S T h := by have := c.isIso_cmp S T h; infer_instance
  cmp_bot_left T h := by
    apply ArrowCat.hom_ext
    rw [c.cmp_bot_left]
    simp only [hu, inv_eqToHom, ArrowCat.comp_val, PermCat.tensorHom_val, ArrowCat.eqToHom_val,
      PermCat.tensorMor_ident_left_of_eq_unit c.ob_bot, ArrowCat.ident_comp',
      val_congr_family u (bot_sup T), hom_inv_val]
    rw [bot_sup]
  cmp_bot_right S h := by
    apply ArrowCat.hom_ext
    rw [c.cmp_bot_right]
    simp only [hu, inv_eqToHom, ArrowCat.comp_val, PermCat.tensorHom_val, ArrowCat.eqToHom_val,
      PermCat.tensorMor_ident_right_of_eq_unit c.ob_bot, ArrowCat.ident_comp',
      val_congr_family u (sup_bot S), hom_inv_val]
    rw [sup_bot]
  cmp_assoc R S T hRS hST h₁ h₂ := by
    rw [← cancel_mono ((u R ⊗ₘ u S) ⊗ₘ u T)]
    simp only [Category.assoc, whiskerRight_comp_tensorHom, tensorHom_comp_tensorHom,
      IsIso.inv_hom_id, IsIso.inv_hom_id_assoc]
    rw [← associator_inv_naturality, whiskerLeft_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
    simp only [Category.assoc, tensorHom_comp_tensorHom, IsIso.inv_hom_id, IsIso.inv_hom_id_assoc,
      tensorHom_id, id_tensorHom, id_whiskerRight, Category.comp_id]
    rw [c.cmp_assoc R S T hRS hST h₁ h₂, ← reassoc_of% (eqToHom_comp_family u (sup_assoc R S T))]
  cmp_sym S T h h' := by
    rw [← cancel_mono (u T ⊗ₘ u S)]
    simp only [Category.assoc, BraidedCategory.braiding_naturality, tensorHom_comp_tensorHom,
      IsIso.inv_hom_id, id_tensorHom_id, Category.comp_id]
    rw [c.cmp_sym S T h h', ← reassoc_of% (eqToHom_comp_family u (sup_comm S T))]

section Transport

variable (c : MayObj P A a₀) (b : RigidSubset A a₀ → P.Obj) (hb : b ⊥ = P.unit)
  (u : ∀ S, b S ⟶ c.ob S) [∀ S, IsIso (u S)] (hu : u ⊥ = eqToHom (hb.trans c.ob_bot.symm))

/-- The transported object maps isomorphically to the original one by `u`. -/
noncomputable def transportHom : Hom (transport c b hb u hu) c where
  app := u
  app_bot := hu
  naturality S T h := by
    change (u (S ⊔ T) ≫ c.cmp S T h ≫ (inv (u S) ⊗ₘ inv (u T))) ≫ (u S ⊗ₘ u T) = _
    simp only [Category.assoc, tensorHom_comp_tensorHom, IsIso.inv_hom_id, id_tensorHom_id,
      Category.comp_id]
    rfl

lemma transport_cmpVal (S T : RigidSubset A a₀) (h : Disj S T) :
    (transport c b hb u hu).cmpVal S T h =
      ((u (S ⊔ T) ≫ c.cmp S T h ≫ (inv (u S) ⊗ₘ inv (u T)) : _ ⟶ _) : ArrowCat.Hom _ _ _).val :=
  rfl

end Transport

/-- **Every May object is the transport of its target along a componentwise isomorphism.** -/
theorem eq_transport {a c : MayObj P A a₀} (f : Hom a c) [∀ S, IsIso (f.app S)] :
    a = transport c a.ob a.ob_bot f.app f.app_bot := by
  refine ext' (fun _ => rfl) fun S T h => ?_
  change a.cmp S T h = 𝟙 _ ≫ (f.app (S ⊔ T) ≫ c.cmp S T h ≫ (inv (f.app S) ⊗ₘ inv (f.app T))) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id, ← reassoc_of% (f.naturality S T h), tensorHom_comp_tensorHom]
  simp

/-- Transport depends only on the underlying arrows of the isomorphisms. -/
theorem transport_congr (c : MayObj P A a₀) {b b' : RigidSubset A a₀ → P.Obj} {hb : b ⊥ = P.unit}
    {hb' : b' ⊥ = P.unit} {u : ∀ S, b S ⟶ c.ob S} {u' : ∀ S, b' S ⟶ c.ob S}
    [iu : ∀ S, IsIso (u S)] [iu' : ∀ S, IsIso (u' S)] {hu} {hu'} (hbb : ∀ S, b S = b' S)
    (huu : ∀ S, ((u S : _ ⟶ _) : ArrowCat.Hom _ _ _).val = ((u' S : _ ⟶ _) : ArrowCat.Hom _ _ _).val) :
    transport c b hb u hu = transport c b' hb' u' hu' := by
  obtain rfl : b = b' := funext hbb
  obtain rfl : u = u' := funext fun S => ArrowCat.hom_ext (huu S)
  rfl

end MayObj

/-! ### May's comparison `γ` on low-degree parts, on ordered tensors and on transports -/

section Gamma

variable [LinearOrder A]

lemma length_ordList (T : RigidSubset A a₀) : (ordList T).length = T.deg := by
  unfold ordList deg
  rw [Finset.length_sort, Finset.card_subtype, Finset.filter_ne']

omit [LinearOrder A] in
lemma itVal_of_length_le_one (a : MayObj P A a₀) :
    ∀ (l : List {s : A // s ≠ a₀}) (hl : l.Nodup), l.length ≤ 1 →
      itVal a l hl = P.ident (a.ob (ofList l))
  | [], hl, _ => itVal_nil a hl
  | [s], hl, _ => itVal_singleton a s hl
  | _ :: _ :: _, _, h => by simp at h

omit [LinearOrder A] in
lemma tensorFam_singles_of_length_le_one (a : MayObj P A a₀) :
    ∀ l : List {s : A // s ≠ a₀}, l.length ≤ 1 → (tensorFam (singles a) l : P.Ob) = a.ob (ofList l)
  | [], _ => by rw [ofList_nil, a.ob_bot]; rfl
  | [s], _ => by rw [tensorFam_singleton, ofList_singleton]
  | _ :: _ :: _, h => by simp at h

/-- On parts with at most one non-basepoint, `γ` is an identity arrow. -/
lemma gammaApp_val_of_deg_le_one (a : MayObj P A a₀) (T : RigidSubset A a₀) (h : T.deg ≤ 1) :
    ((gammaApp a T : _ ⟶ _) : ArrowCat.Hom _ _ _).val = P.ident (a.ob T) := by
  rw [gammaApp_val, itVal_of_length_le_one a _ _ (by rw [length_ordList]; exact h), ofList_ordList]

/-- On parts with at most one non-basepoint, the ordered tensor of the singletons is the part. -/
lemma sectionObj_restriction_ob_of_deg_le_one (a : MayObj P A a₀) (T : RigidSubset A a₀)
    (h : T.deg ≤ 1) : (sectionObj ((restriction P A a₀).obj a)).ob T = a.ob T := by
  change (tensorFam (singles a) (ordList T) : P.Ob) = a.ob T
  rw [tensorFam_singles_of_length_le_one a _ (by rw [length_ordList]; exact h), ofList_ordList]

lemma mapVal_of_ident {ι : Type*} {y z : ι → P.Obj} (φ : ∀ k, y k ⟶ z k)
    (hφ : ∀ k, ((φ k : _ ⟶ _) : ArrowCat.Hom _ _ _).val = P.ident (y k)) :
    ∀ l : List ι, mapVal φ l = P.ident (tensorFam y l)
  | [] => rfl
  | k :: l => by rw [mapVal_cons, hφ, mapVal_of_ident φ hφ l, P.tensor_ident]; rfl

/-- **`γ` is the identity on ordered-tensor objects.** -/
theorem gammaApp_sectionObj_val (x : {s : A // s ≠ a₀} → P.Obj) (S : RigidSubset A a₀) :
    ((gammaApp (sectionObj x) S : _ ⟶ _) : ArrowCat.Hom _ _ _).val =
      P.ident ((sectionObj x).ob S) := by
  have hPJ : (restriction P A a₀).obj (sectionObj x) = x :=
    funext fun s => sectionObj_ob_single (x := x) s
  let φ : sectionObj x ⟶ sectionObj x :=
    gammaHom (sectionObj x) ≫ eqToHom (congrArg (maySection P A a₀).obj hPJ)
  have hφ : φ = 𝟙 _ := by
    apply (mayEquivalence P A a₀).fullyFaithfulFunctor.map_injective
    funext s
    apply ArrowCat.hom_ext
    change P.comp ((gammaApp (sectionObj x) (single s) : _ ⟶ _) : ArrowCat.Hom _ _ _).val
      (((eqToHom (congrArg (maySection P A a₀).obj hPJ) : MayObj.Hom _ _).app (single s) :
        _ ⟶ _) : ArrowCat.Hom _ _ _).val _ = P.ident _
    have hv : (((eqToHom (congrArg (maySection P A a₀).obj hPJ) : MayObj.Hom _ _).app (single s) :
        _ ⟶ _) : ArrowCat.Hom _ _ _).val =
        P.ident ((sectionObj ((restriction P A a₀).obj (sectionObj x))).ob (single s)) := by
      rw [MayObj.eqToHom_app, ArrowCat.eqToHom_val]; rfl
    refine (ArrowCat.comp_congr P.toArrowCat rfl hv _).trans
      ((ArrowCat.comp_ident' P.toArrowCat _ _ _).trans ?_)
    exact gammaApp_val_of_deg_le_one _ _ (by
      rw [← length_ordList, ordList_single]; simp)
  have := congrArg (fun f => (((f : MayObj.Hom _ _).app S : _ ⟶ _) : ArrowCat.Hom _ _ _).val) hφ
  change P.comp ((gammaApp (sectionObj x) S : _ ⟶ _) : ArrowCat.Hom _ _ _).val
    (((eqToHom (congrArg (maySection P A a₀).obj hPJ) : MayObj.Hom _ _).app S :
      _ ⟶ _) : ArrowCat.Hom _ _ _).val _ = P.ident _ at this
  have hv : (((eqToHom (congrArg (maySection P A a₀).obj hPJ) : MayObj.Hom _ _).app S :
      _ ⟶ _) : ArrowCat.Hom _ _ _).val =
      P.ident ((sectionObj ((restriction P A a₀).obj (sectionObj x))).ob S) := by
    rw [MayObj.eqToHom_app, ArrowCat.eqToHom_val]; rfl
  exact ((ArrowCat.comp_ident' P.toArrowCat _ _ _).symm.trans
    (ArrowCat.comp_congr P.toArrowCat rfl hv _).symm).trans this

/-- **`γ` of a transported ordered tensor is the transporting isomorphism**, provided the
transport is the identity on singletons. -/
theorem gammaApp_transport_val (x : {s : A // s ≠ a₀} → P.Obj) (b : RigidSubset A a₀ → P.Obj)
    (hb : b ⊥ = P.unit) (u : ∀ S, b S ⟶ (sectionObj x).ob S) [∀ S, IsIso (u S)] (hu)
    (hs : ∀ s, ((u (single s) : _ ⟶ _) : ArrowCat.Hom _ _ _).val = P.ident (b (single s)))
    (S : RigidSubset A a₀) :
    ((gammaApp (MayObj.transport (sectionObj x) b hb u hu) S : _ ⟶ _) : ArrowCat.Hom _ _ _).val =
      ((u S : _ ⟶ _) : ArrowCat.Hom _ _ _).val := by
  have hn := itVal_natural (MayObj.transport (sectionObj x) b hb u hu)
    (MayObj.transportHom (sectionObj x) b hb u hu) (ordList S) (ordList_nodup S)
    (by rw [src_itVal]; exact ((u _ : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq)
    (by rw [tgt_itVal, src_mapVal])
  have hJ : itVal (sectionObj x) (ordList S) (ordList_nodup S) =
      P.ident ((sectionObj x).ob (ofList (ordList S))) := by
    rw [← gammaApp_val, gammaApp_sectionObj_val, ofList_ordList]
  rw [gammaApp_val]
  refine (ArrowCat.comp_ident' P.toArrowCat _ (tensorFam (fun s => b (single s)) (ordList S))
    (by rw [tgt_itVal, ArrowCat.src_ident]; rfl)).symm.trans ?_
  refine (ArrowCat.comp_congr P.toArrowCat rfl
    (mapVal_of_ident _ hs (ordList S)).symm _).trans ?_
  refine hn.symm.trans ?_
  refine (ArrowCat.comp_congr P.toArrowCat rfl hJ _).trans ?_
  refine (ArrowCat.comp_ident' P.toArrowCat _ _ _).trans ?_
  exact MayObj.val_congr_family u (ofList_ordList S)

lemma deg_bot : (⊥ : RigidSubset A a₀).deg = 0 := by rw [← length_ordList, ordList_bot]; rfl

lemma deg_single (s : {s : A // s ≠ a₀}) : (single s).deg = 1 := by
  rw [← length_ordList, ordList_single]; rfl

end Gamma

/-! ### Coordinates on objects -/

/-- An arrow with a two-sided inverse arrow. -/
def IsInvVal (m : P.Mor) : Prop :=
  ∃ (m' : P.Mor) (h₁ : P.tgt m = P.src m') (h₂ : P.tgt m' = P.src m),
    P.comp m m' h₁ = P.ident (P.src m) ∧ P.comp m' m h₂ = P.ident (P.tgt m)

lemma isInvVal_of_isIso {X Y : P.Obj} (f : X ⟶ Y) [IsIso f] :
    IsInvVal ((f : _ ⟶ _) : ArrowCat.Hom _ _ _).val := by
  refine ⟨((inv f : _ ⟶ _) : ArrowCat.Hom _ _ _).val, ?_, ?_, ?_, ?_⟩
  · rw [ArrowCat.Hom.tgt_eq, ArrowCat.Hom.src_eq]
  · rw [ArrowCat.Hom.tgt_eq, ArrowCat.Hom.src_eq]
  · rw [MayObj.hom_inv_val f, ArrowCat.Hom.src_eq]
  · have := congrArg (fun k => ((k : _ ⟶ _) : ArrowCat.Hom _ _ _).val) (IsIso.inv_hom_id f)
    exact this.trans (by rw [ArrowCat.Hom.tgt_eq]; rfl)

lemma isIso_of_isInvVal (m : P.Mor) (hm : IsInvVal m) {Y : P.Obj} (h : P.tgt m = Y) :
    IsIso (show (P.src m : P.Obj) ⟶ Y from ⟨m, rfl, h⟩) := by
  obtain ⟨m', h₁, h₂, e₁, e₂⟩ := hm
  refine ⟨⟨⟨m', h₁ ▸ h ▸ rfl, h₂⟩, ArrowCat.hom_ext e₁, ArrowCat.hom_ext ?_⟩⟩
  exact e₂.trans (by rw [h]; rfl)

lemma isInvVal_ident (X : P.Ob) : IsInvVal (P.ident X) :=
  ⟨P.ident X, by rw [P.tgt_ident, P.src_ident], by rw [P.tgt_ident, P.src_ident],
    ArrowCat.comp_ident' P.toArrowCat _ _ _ |>.trans (by rw [P.src_ident]),
    ArrowCat.comp_ident' P.toArrowCat _ _ _ |>.trans (by rw [P.tgt_ident])⟩

variable [LinearOrder A]

variable (P A a₀) in
/-- Coordinates of May objects: a singleton family `x` and, for every part with at least two
non-basepoints, an invertible arrow into the ordered tensor `(J x)_T`. -/
def MayCoord : Type _ :=
  {p : ({s : A // s ≠ a₀} → P.Ob) × ({T : RigidSubset A a₀ // 2 ≤ T.deg} → P.Mor) //
    ∀ T, P.tgt (p.2 T) = (sectionObj (P := P) p.1).ob T.1 ∧ IsInvVal (p.2 T)}

namespace MayCoord

/-- The coordinates of a May object: its singletons and the comparisons `γ_T`. -/
noncomputable def ofObj (a : MayObj P A a₀) : MayCoord P A a₀ :=
  ⟨((restriction P A a₀).obj a, fun T => ((gammaApp a T.1 : _ ⟶ _) : ArrowCat.Hom _ _ _).val),
    fun T => ⟨((gammaApp a T.1 : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq,
      @isInvVal_of_isIso _ _ _ _ (isIso_gammaApp a T.1)⟩⟩

variable (c : MayCoord P A a₀)

/-- The arrow of the coordinate data at a part (an identity on low-degree parts). -/
noncomputable def mor (T : RigidSubset A a₀) : P.Mor :=
  if h : 2 ≤ T.deg then c.1.2 ⟨T, h⟩ else P.ident ((sectionObj (P := P) c.1.1).ob T)

lemma tgt_mor (T : RigidSubset A a₀) : P.tgt (c.mor T) = (sectionObj (P := P) c.1.1).ob T := by
  unfold mor; split_ifs with h
  · exact (c.2 ⟨T, h⟩).1
  · exact P.tgt_ident _

lemma isInvVal_mor (T : RigidSubset A a₀) : IsInvVal (c.mor T) := by
  unfold mor; split_ifs with h
  · exact (c.2 ⟨T, h⟩).2
  · exact isInvVal_ident _

lemma mor_of_lt {T : RigidSubset A a₀} (h : ¬ 2 ≤ T.deg) :
    c.mor T = P.ident ((sectionObj (P := P) c.1.1).ob T) := by
  simp [mor, h]

lemma mor_of_le {T : RigidSubset A a₀} (h : 2 ≤ T.deg) : c.mor T = c.1.2 ⟨T, h⟩ := by
  simp [mor, h]

/-- The isomorphism of the coordinate data at a part. -/
noncomputable def hom (T : RigidSubset A a₀) : (P.src (c.mor T) : P.Obj) ⟶ (sectionObj (P := P) c.1.1).ob T :=
  ⟨c.mor T, rfl, c.tgt_mor T⟩

instance isIso_hom (T : RigidSubset A a₀) : IsIso (c.hom T) :=
  isIso_of_isInvVal _ (c.isInvVal_mor T) _

lemma src_mor_bot : P.src (c.mor ⊥) = P.unit := by
  rw [c.mor_of_lt (by rw [deg_bot]; omega), P.src_ident]; exact (sectionObj _).ob_bot

lemma hom_bot : c.hom ⊥ = eqToHom (c.src_mor_bot.trans (sectionObj (P := P) c.1.1).ob_bot.symm) := by
  apply ArrowCat.hom_ext
  rw [ArrowCat.eqToHom_val]
  change c.mor ⊥ = _
  rw [c.mor_of_lt (by rw [deg_bot]; omega), P.src_ident]

/-- The May object with the given coordinates: the ordered tensor transported along the
coordinate isomorphisms. -/
noncomputable def toObj : MayObj P A a₀ :=
  MayObj.transport (sectionObj (P := P) c.1.1) (fun T => P.src (c.mor T)) c.src_mor_bot c.hom
    c.hom_bot

end MayCoord

open MayCoord in
/-- **Coordinates on the objects of May's category.** A May object is equivalently its family of
singleton objects together with invertible arrows `γ_T : a_T → (J x)_T` for the parts with at
least two non-basepoints. -/
noncomputable def mayObjCoordEquiv : MayObj P A a₀ ≃ MayCoord P A a₀ where
  toFun := ofObj
  invFun := toObj
  left_inv a := by
    let g : MayObj.Hom a (sectionObj ((restriction P A a₀).obj a)) := gammaHom a
    have hI : ∀ S, IsIso (g.app S) := fun S => isIso_gammaApp a S
    have e₁ : ∀ S, P.src ((ofObj a).mor S) = a.ob S := fun S => by
      by_cases h : 2 ≤ S.deg
      · rw [(ofObj a).mor_of_le h]; exact ((gammaApp a S : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq
      · rw [(ofObj a).mor_of_lt h, P.src_ident]
        exact sectionObj_restriction_ob_of_deg_le_one a S (by omega)
    have e₂ : ∀ S, (((ofObj a).hom S : _ ⟶ _) : ArrowCat.Hom _ _ _).val =
        ((g.app S : _ ⟶ _) : ArrowCat.Hom _ _ _).val := fun S => by
      change (ofObj a).mor S = _
      by_cases h : 2 ≤ S.deg
      · rw [(ofObj a).mor_of_le h]; rfl
      · rw [(ofObj a).mor_of_lt h]
        refine Eq.trans ?_ (gammaApp_val_of_deg_le_one a S (by omega)).symm
        exact congrArg P.ident (sectionObj_restriction_ob_of_deg_le_one a S (by omega))
    exact (MayObj.transport_congr _ (iu := (ofObj a).isIso_hom) (iu' := hI) e₁ e₂).trans
      (@MayObj.eq_transport _ _ _ _ _ _ g hI).symm
  right_inv c := by
    refine Subtype.ext (Prod.ext (funext fun s => ?_) (funext fun T => ?_))
    · change P.src (c.mor (single s)) = c.1.1 s
      rw [c.mor_of_lt (by rw [deg_single]; omega), P.src_ident]
      exact sectionObj_ob_single (x := c.1.1) s
    · change ((gammaApp (toObj c) T.1 : _ ⟶ _) : ArrowCat.Hom _ _ _).val = c.1.2 T
      rw [toObj, gammaApp_transport_val]
      · change c.mor T.1 = _
        exact c.mor_of_le T.2
      · intro s
        change c.mor (single s) = P.ident (P.src (c.mor (single s)))
        rw [c.mor_of_lt (by rw [deg_single]; omega), P.src_ident]

/-! ### Coordinates on total arrows -/

end StableAdams.SectionedFibrationClassification
