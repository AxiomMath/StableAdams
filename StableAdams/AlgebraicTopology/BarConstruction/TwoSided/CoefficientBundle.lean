module

public import StableAdams.AlgebraicTopology.BarConstruction.Principal.Charts
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Latching.WellPointedMonoidBar
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.Topology.Compactness.CompactlyGenerated.OpenSubspace
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The coefficient principal bundle `E ×ₖ X → E ×_H X`

Let `P : E → B` be a locally trivial principal right `H`-bundle in the CGWH model
(`StableAdams.ArithmeticFractureSquare.Bar.PrincipalBundle`) and `β` a CGWH left action of `H` on `X`.

* `opAct P.α`, `leftAct β`: the actions as `Hᵐᵒᵖ`/`H`-`MulAction`s, so that `Bal P β` is
  **literally** the conventions' balanced product `StableAdams.ArithmeticFractureSquare.TopJoin.Balanced E H X`, the
  ordinary quotient of `E ×ₖ X` by `(e h, x) ∼ (e, h x)`.
* `balProj : E ×_H X → B`, `[e, x] ↦ π e`.
* `locHomeo c : (E ×_H X)|_U ≃ₜ U ×ₖ X`, `[e, x] ↦ (π e, τ(e) x)`, inverse `(b, y) ↦ [σ b, y]`,
  for every principal chart `c` of `P`.
* `diagAct P β`: the diagonal right action `(e, x) · h = (e h, h⁻¹ x)` on `E ×ₖ X`
  (`KSpace (E × X)`), and `coefBundle P β : PrincipalBundle (KSpace (E × X)) (Bal P β) H`, the
  locally trivial principal bundle `E ×ₖ X → E ×_H X` with principal charts over `(E ×_H X)|_U`.
-/

open CategoryTheory Opposite Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest MulOpposite

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.DerivedBar

open StableAdams.ArithmeticFractureSquare.Bar

/-! ### Descending along a restricted quotient -/

section Descend

variable {A : Type*} [TopologicalSpace A] {r : A → A → Prop} {Z : Type*} [TopologicalSpace Z]

/-- The restricted quotient map `Quot.mk⁻¹(S) → S`. -/
def restrMk (S : Set (Quot r)) : C(Quot.mk r ⁻¹' S, S) :=
  ⟨S.restrictPreimage (Quot.mk r), continuous_quot_mk.restrictPreimage⟩

theorem isQuotientMap_restrMk {S : Set (Quot r)} (hS : IsOpen S) :
    IsQuotientMap (restrMk (r := r) S) :=
  isQuotientMap_quot_mk.restrictPreimage_isOpen hS

theorem descend_factors {S : Set (Quot r)} (g : C(Quot.mk r ⁻¹' S, Z))
    (hg : ∀ a b (ha : Quot.mk r a ∈ S) (hb : Quot.mk r b ∈ S), r a b → g ⟨a, ha⟩ = g ⟨b, hb⟩) :
    Function.FactorsThrough g (restrMk (r := r) S) := fun a b hab => by
  have hab' : Quot.mk r a.1 = Quot.mk r b.1 := congrArg Subtype.val hab
  have key : ∀ x y, Relation.EqvGen r x y → ∀ (hx : Quot.mk r x ∈ S) (hy : Quot.mk r y ∈ S),
      g ⟨x, hx⟩ = g ⟨y, hy⟩ := by
    intro x y h
    induction h with
    | rel x y hxy => exact fun hx hy => hg x y hx hy hxy
    | refl x => exact fun _ _ => rfl
    | symm x y _ ih => exact fun hx hy => (ih hy hx).symm
    | trans x y z hxy _ ih1 ih2 =>
      intro hx hz
      have hy : Quot.mk r y ∈ S := by rw [← Quot.eqvGen_sound hxy]; exact hx
      exact (ih1 hx hy).trans (ih2 hy hz)
  exact key a.1 b.1 (Quot.eqvGen_exact hab') a.2 b.2

/-- A continuous map on the preimage of an open set `S` of `Quot r`, invariant under `r`,
descends to a continuous map on `S`. -/
def descend {S : Set (Quot r)} (hS : IsOpen S) (g : C(Quot.mk r ⁻¹' S, Z))
    (hg : ∀ a b (ha : Quot.mk r a ∈ S) (hb : Quot.mk r b ∈ S), r a b → g ⟨a, ha⟩ = g ⟨b, hb⟩) :
    C(S, Z) :=
  (isQuotientMap_restrMk hS).lift g (descend_factors g hg)

theorem descend_mk {S : Set (Quot r)} (hS : IsOpen S) (g : C(Quot.mk r ⁻¹' S, Z)) (hg)
    (a : A) (ha : Quot.mk r a ∈ S) : descend hS g hg ⟨Quot.mk r a, ha⟩ = g ⟨a, ha⟩ :=
  congrArg (fun f : C(Quot.mk r ⁻¹' S, Z) => f ⟨a, ha⟩)
    ((isQuotientMap_restrMk hS).lift_comp g (descend_factors g hg))

end Descend

variable {E B H X : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace H] [Group H]
  [TopologicalSpace X]

/-! ### The actions as `MulAction`s and the balanced product -/

variable (P : PrincipalBundle E B H) (β : ContLeftAction H X)

/-- The balanced relation `(e h, x) ∼ (e, h x)` on `E ×ₖ X`. -/
def balRel : kProd.{u} E X → kProd.{u} E X → Prop := fun a b =>
  ∃ (e : E) (h : H) (x : X), a = WithGeneratedByTopology.equiv.symm (P.α.act e h, x) ∧
    b = WithGeneratedByTopology.equiv.symm (e, β.act h x)

/-- **`Y = E ×_H X`**, the ordinary quotient of `E ×ₖ X` by `(e h, x) ∼ (e, h x)`. -/
abbrev Bal : Type u := Quot (balRel P β)

variable {P β}

/-- The class `[e, x]`. -/
def bmk (e : E) (x : X) : Bal P β := Quot.mk _ (WithGeneratedByTopology.equiv.symm (e, x))

theorem bmk_act (e : E) (h : H) (x : X) : bmk (P := P) (β := β) (P.α.act e h) x = bmk e (β.act h x) :=
  Quot.sound ⟨e, h, x, rfl, rfl⟩

instance : IsGeneratedBy tests.{u} (Bal P β) := isQuotientMap_quot_mk.isGeneratedBy

variable (P β)

/-- `E ×_H X → B`, `[e, x] ↦ π e`. -/
def balProj : C(Bal P β, B) where
  toFun := Quot.lift (fun q : kProd.{u} E X => P.π (WithGeneratedByTopology.equiv q).1) fun a b h => by
    obtain ⟨e, g, x, rfl, rfl⟩ := h
    exact P.π_act e g
  continuous_toFun := continuous_quot_lift _ (P.π.continuous.comp continuous_kProd_fst)

@[simp] theorem balProj_bmk (e : E) (x : X) : balProj P β (bmk e x) = P.π e := rfl

variable {P β}

/-! ### Local charts of `E ×_H X` -/

section Chart

variable (c : PrincipalChart P.π P.α)

/-- `(E ×_H X)|_U`. -/
def UB : Set (Bal P β) := balProj P β ⁻¹' c.U

theorem isOpen_UB : IsOpen (UB (β := β) c) := c.isOpen_U.preimage (balProj P β).continuous

theorem mem_UB_bmk {e : E} {x : X} : bmk e x ∈ UB (β := β) c ↔ P.π e ∈ c.U := Iff.rfl

/-- The open preimage in `E ×ₖ X`. -/
abbrev WB : Set (kProd.{u} E X) := Quot.mk _ ⁻¹' UB (β := β) c

instance : IsGeneratedBy tests.{u} (WB (β := β) c) :=
  isGeneratedBy_of_isOpen ((isOpen_UB c).preimage continuous_quot_mk)

instance : UCompactlyGeneratedSpace.{u} (WB (β := β) c) :=
  (isGeneratedBy_iff_uCompactlyGeneratedSpace _).1 inferInstance

theorem continuous_WB_fst : Continuous fun w : WB (β := β) c => (WithGeneratedByTopology.equiv w.1).1 :=
  continuous_kProd_fst.comp continuous_subtype_val

theorem continuous_WB_snd : Continuous fun w : WB (β := β) c => (WithGeneratedByTopology.equiv w.1).2 :=
  continuous_kProd_snd.comp continuous_subtype_val

theorem continuous_WB_coord :
    Continuous fun w : WB (β := β) c => c.coord (WithGeneratedByTopology.equiv w.1).1 :=
  c.continuousOn_coord.comp_continuous (continuous_WB_fst c) fun w => w.2

/-- `(e, x) ↦ τ(e) x` on the preimage. -/
theorem continuous_WB_act :
    Continuous fun w : WB (β := β) c =>
      β.act (c.coord (WithGeneratedByTopology.equiv w.1).1) (WithGeneratedByTopology.equiv w.1).2 := by
  have hk : Continuous fun w : WB (β := β) c => (show KSpace (H × X) from
      (c.coord (WithGeneratedByTopology.equiv w.1).1, (WithGeneratedByTopology.equiv w.1).2)) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (H × X) _).1
      ((continuous_WB_coord c).prodMk (continuous_WB_snd c))
  exact β.continuous_act.comp hk

/-- The chart map upstairs, `(e, x) ↦ (π e, τ(e) x)`. -/
def locUp : C(WB (β := β) c, kProd.{u} c.U X) :=
  kProdLift ⟨fun w => ⟨P.π (WithGeneratedByTopology.equiv w.1).1, w.2⟩,
      ((P.π.continuous.comp (continuous_WB_fst c))).subtype_mk _⟩
    ⟨_, continuous_WB_act c⟩

theorem locUp_inv (a b : kProd.{u} E X) (ha : a ∈ WB (β := β) c) (hb : b ∈ WB (β := β) c)
    (h : balRel P β a b) :
    locUp (β := β) c ⟨a, ha⟩ = locUp c ⟨b, hb⟩ := by
  obtain ⟨e, g, x, rfl, rfl⟩ := h
  have he : P.π e ∈ c.U := by
    have : P.π (P.α.act e g) ∈ c.U := ha
    rwa [P.π_act] at this
  apply WithGeneratedByTopology.equiv.injective
  change ((⟨P.π (P.α.act e g), _⟩ : c.U), β.act (c.coord (P.α.act e g)) x) =
    ((⟨P.π e, _⟩ : c.U), β.act (c.coord e) (β.act g x))
  refine Prod.ext (Subtype.ext (P.π_act e g)) ?_
  change β.act (c.coord (P.α.act e g)) x = β.act (c.coord e) (β.act g x)
  rw [c.coord_act he, β.mul_act]

theorem sec_mem_UB (b : c.U) (y : X) : bmk (β := β) (c.sec b) y ∈ UB (β := β) c := by
  show P.π (c.sec b) ∈ c.U
  rw [c.π_sec]; exact b.2

/-- `(b, y) ↦ [σ b, y]`. -/
def locInvFun : C(kProd.{u} c.U X, UB (β := β) c) :=
  ⟨fun q => ⟨bmk (c.sec (WithGeneratedByTopology.equiv q).1) (WithGeneratedByTopology.equiv q).2,
      sec_mem_UB c _ _⟩,
    (continuous_quot_mk.comp (kifyMap.{u} ⟨Prod.map c.sec id,
      c.continuous_sec.prodMap continuous_id⟩).continuous).subtype_mk _⟩

theorem coord_sec (b : c.U) : c.coord (c.sec b) = 1 := by
  have := c.coord_sec_act b 1
  rwa [P.α.act_one] at this

/-- **The local form** `(E ×_H X)|_U ≃ₜ U ×ₖ X`. -/
def locHomeo : UB (β := β) c ≃ₜ kProd.{u} c.U X where
  toFun := descend (isOpen_UB c) (locUp c) (locUp_inv c)
  invFun := locInvFun c
  left_inv y := by
    obtain ⟨y, hy⟩ := y
    obtain ⟨q, rfl⟩ := Quot.exists_rep y
    rw [descend_mk]
    apply Subtype.ext
    change bmk (c.sec ⟨P.π (WithGeneratedByTopology.equiv q).1, hy⟩)
        (β.act (c.coord (WithGeneratedByTopology.equiv q).1) (WithGeneratedByTopology.equiv q).2) =
      Quot.mk _ q
    rw [← bmk_act, c.sec_act_coord _ hy]
    rfl
  right_inv q := by
    refine (descend_mk (isOpen_UB c) (locUp c) (locUp_inv c) _ (sec_mem_UB c _ _)).trans ?_
    apply WithGeneratedByTopology.equiv.injective
    change ((⟨P.π (c.sec (WithGeneratedByTopology.equiv q).1), _⟩ : c.U),
      β.act (c.coord (c.sec (WithGeneratedByTopology.equiv q).1)) (WithGeneratedByTopology.equiv q).2) = _
    rw [coord_sec, β.one_act]
    exact Prod.ext (Subtype.ext (c.π_sec _)) rfl
  continuous_toFun := (descend _ _ _).continuous
  continuous_invFun := (locInvFun c).continuous

theorem locHomeo_mk (q : kProd.{u} E X) (hq : Quot.mk _ q ∈ UB (β := β) c) :
    locHomeo c ⟨Quot.mk _ q, hq⟩ = locUp c ⟨q, hq⟩ :=
  descend_mk (isOpen_UB c) (locUp c) (locUp_inv c) q hq

theorem locHomeo_symm_apply (q : kProd.{u} c.U X) :
    ((locHomeo (β := β) c).symm q : Bal P β) =
      bmk (c.sec (WithGeneratedByTopology.equiv q).1) (WithGeneratedByTopology.equiv q).2 := rfl

end Chart

/-! ### The diagonal action and the coefficient principal bundle -/

section Diag

variable (P β) [ContinuousInv H]

/-- **The diagonal right action** `(e, x) · h = (e h, h⁻¹ x)` on `E ×ₖ X`. -/
def diagAct : ContRightAction (KSpace (E × X)) H where
  act p h := show E × X from (P.α.act (show E × X from p).1 h, β.act h⁻¹ (show E × X from p).2)
  act_one p := by
    change ((P.α.act _ 1, β.act 1⁻¹ _) : E × X) = p
    rw [P.α.act_one, inv_one, β.one_act]
    rfl
  act_mul p g h := by
    change ((P.α.act _ (g * h), β.act (g * h)⁻¹ _) : E × X) =
      (P.α.act (P.α.act _ g) h, β.act h⁻¹ (β.act g⁻¹ _))
    rw [P.α.act_mul, mul_inv_rev, β.mul_act]
  cgX := inferInstance
  cgG := P.α.cgG
  whX := (P.α.whX.prod β.whY).kification
  whG := P.α.whG
  continuous_mul := P.α.continuous_mul
  continuous_act := by
    refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (E × X) _).1 ?_
    have hq : Continuous fun q : KSpace (KSpace (E × X) × H) =>
        (show KSpace (E × X) × H from q) := continuous_kspace_val
    have hp : Continuous fun q : KSpace (KSpace (E × X) × H) =>
        (show E × X from (show KSpace (E × X) × H from q).1) :=
      continuous_kspace_val.comp (continuous_fst.comp hq)
    have hh : Continuous fun q : KSpace (KSpace (E × X) × H) =>
        (show KSpace (E × X) × H from q).2 := continuous_snd.comp hq
    have hEH : Continuous fun q : KSpace (KSpace (E × X) × H) => (show KSpace (E × H) from
        ((show E × X from (show KSpace (E × X) × H from q).1).1,
          (show KSpace (E × X) × H from q).2)) :=
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (E × H) _).1
        ((continuous_fst.comp hp).prodMk hh)
    have hHX : Continuous fun q : KSpace (KSpace (E × X) × H) => (show KSpace (H × X) from
        ((show KSpace (E × X) × H from q).2⁻¹,
          (show E × X from (show KSpace (E × X) × H from q).1).2)) :=
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (H × X) _).1
        (hh.inv.prodMk (continuous_snd.comp hp))
    exact (P.α.continuous_act.comp hEH).prodMk (β.continuous_act.comp hHX)

theorem diagAct_act (p : KSpace (E × X)) (h : H) :
    (show E × X from (diagAct P β).act p h) =
      (P.α.act (show E × X from p).1 h, β.act h⁻¹ (show E × X from p).2) := rfl

/-- The projection `E ×ₖ X → E ×_H X`. -/
def coefProj : C(KSpace (E × X), Bal P β) :=
  ⟨fun p => bmk (show E × X from p).1 (show E × X from p).2,
    continuous_quot_mk.comp (StableAdams.SimplicialSpaceRealization.BarLatch.kspaceKifyHomeo (E × X)).continuous⟩

variable {P β}

theorem sec_act_aux (c : PrincipalChart P.π P.α) (e : E) (x : X) (he : P.π e ∈ c.U) :
    ((P.α.act (c.sec ⟨P.π e, he⟩) (c.coord e), β.act (c.coord e)⁻¹ (β.act (c.coord e) x)) : E × X) =
      (e, x) := by
  rw [c.sec_act_coord _ he, ← β.mul_act, inv_mul_cancel, β.one_act]

/-- The principal chart of `E ×ₖ X → E ×_H X` over `(E ×_H X)|_U`. -/
def coefChart (c : PrincipalChart P.π P.α) : PrincipalChart (coefProj P β) (diagAct P β) where
  U := UB c
  isOpen_U := isOpen_UB c
  sec := fun y => (StableAdams.SimplicialSpaceRealization.BarLatch.kspaceKifyHomeo (E × X)).symm
    (kifyMap.{u} ⟨Prod.map c.sec id, c.continuous_sec.prodMap continuous_id⟩ (locHomeo c y))
  continuous_sec := (StableAdams.SimplicialSpaceRealization.BarLatch.kspaceKifyHomeo (E × X)).symm.continuous.comp
    ((kifyMap.{u} _).continuous.comp (locHomeo c).continuous)
  π_sec y := congrArg Subtype.val ((locHomeo c).symm_apply_apply y)
  coord p := c.coord (show E × X from p).1
  continuousOn_coord := c.continuousOn_coord.comp
    (continuous_fst.comp continuous_kspace_val).continuousOn fun _ hp => hp
  sec_act_coord p hp := by
    have hl : locHomeo c ⟨coefProj P β p, hp⟩ =
        locUp c ⟨WithGeneratedByTopology.equiv.symm (show E × X from p), hp⟩ :=
      locHomeo_mk (β := β) c (WithGeneratedByTopology.equiv.symm (show E × X from p)) hp
    change (show E × X from (diagAct P β).act _ _) = show E × X from p
    rw [diagAct_act]
    change (P.α.act (c.sec (WithGeneratedByTopology.equiv (locHomeo c ⟨_, hp⟩)).1) _,
      β.act _ (WithGeneratedByTopology.equiv (locHomeo c ⟨_, hp⟩)).2) = _
    rw [hl]
    exact sec_act_aux c _ _ hp
  coord_sec_act b h := c.coord_sec_act _ h

variable (P β)

/-- **The coefficient principal bundle** `E ×ₖ X → E ×_H X` (diagonal action), locally trivial
over the charts `(E ×_H X)|_U` of the principal charts of `P`. -/
def coefBundle : PrincipalBundle (KSpace (E × X)) (Bal P β) H where
  π := coefProj P β
  α := diagAct P β
  π_act p h := by
    change bmk (P.α.act (show E × X from p).1 h) (β.act h⁻¹ (show E × X from p).2) =
      bmk (show E × X from p).1 (show E × X from p).2
    rw [bmk_act, ← β.mul_act, mul_inv_cancel, β.one_act]
  exists_chart y := by
    obtain ⟨c, hc⟩ := P.exists_chart (balProj P β y)
    exact ⟨coefChart c, hc⟩

end Diag

end StableAdams.ArithmeticFractureSquare.DerivedBar
