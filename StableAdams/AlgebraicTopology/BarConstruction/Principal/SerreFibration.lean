module

public import StableAdams.AlgebraicTopology.BarConstruction.Principal.Charts
public import StableAdams.Topology.Homotopy.SerreFibration.HomotopySequence
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Homotopy.SerreFibration.LocallyTrivial
import StableAdams.Topology.Homotopy.SerreFibration.FiberwiseComparison
import StableAdams.Topology.Compactness.CompactlyGenerated.OpenSubspace

@[expose] public section

/-!
# The augmentation is a Serre fibration and a weak homotopy equivalence

For a lifting problem with base map `β : Q → B` from a locally compact Hausdorff `Q` (a cube),
the ordinary pullback `Q ×_B |B(E, H, *)|` has, over each `β⁻¹(U)`, the chart obtained from
`aug⁻¹(U) ≃ₜ U ×ₖ V_H`. Only here, on the locally compact Hausdorff `β⁻¹(U) ⊆ Q`, is a `k`-product
identified with an ordinary product: `β⁻¹(U) × V_H` is a `k`-space, so its map into `U ×ₖ V_H` is
continuous. These charts are Mathlib `Trivialization`s covering `Q` (`pbTriv`), so the pullback
projection is a Serre fibration (`isSerreFibration_of_locallyTrivial`), and lifting the identity
of `Q` solves the original cube problem (`isSerreFibration_aug`). The strict fibers are `V_H`
(`fiberHomeomorph`), contractible and nonempty, so the fiberwise comparison makes `aug` a cubical
weak homotopy equivalence (`isCubicalWeakEquivalence_aug`). No numerability is used.
-/

open CategoryTheory Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
open scoped unitInterval

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.Bar

namespace PrincipalBundle

variable {E B H : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace H] [Group H]
  (P : PrincipalBundle E B H)

instance : ContractibleSpace P.VH := contractibleSpace_fiberBar

instance : Nonempty P.VH := nonempty_fiberBar

theorem aug_surjective : Function.Surjective P.aug := fun b => by
  obtain ⟨c, hc⟩ := P.exists_chart b
  refine ⟨((P.barChart c).symm
    (WithGeneratedByTopology.equiv.symm (⟨b, hc⟩, Classical.arbitrary P.VH))).1, ?_⟩
  exact aug_barChart_symm c _

/-! ### Pullbacks along test maps -/

variable {Q : Type} [TopologicalSpace Q] (β : C(Q, B))

/-- The ordinary pullback `Q ×_B |B(E, H, *)|`. -/
def Pb : Type u := {p : Q × P.Tot // β p.1 = P.aug p.2}

instance : TopologicalSpace (P.Pb β) := inferInstanceAs (TopologicalSpace {p : Q × P.Tot // β p.1 = P.aug p.2})

/-- Its projection to `Q`. -/
def pbProj : C(P.Pb β, Q) :=
  ⟨fun p => (show {p : Q × P.Tot // β p.1 = P.aug p.2} from p).1.1,
    continuous_fst.comp continuous_subtype_val⟩

variable {P β}

/-- A point of the pullback. -/
def Pb.mk (q : Q) (z : P.Tot) (h : β q = P.aug z) : P.Pb β := ⟨(q, z), h⟩

/-- The second coordinate. -/
def Pb.tot (p : P.Pb β) : P.Tot := (show {p : Q × P.Tot // β p.1 = P.aug p.2} from p).1.2

theorem Pb.spec (p : P.Pb β) : β (P.pbProj β p) = P.aug p.tot :=
  (show {p : Q × P.Tot // β p.1 = P.aug p.2} from p).2

theorem continuous_pb_tot : Continuous fun p : P.Pb β => p.tot :=
  continuous_snd.comp continuous_subtype_val

theorem Pb.ext {p p' : P.Pb β} (h₁ : P.pbProj β p = P.pbProj β p') (h₂ : p.tot = p'.tot) :
    p = p' := Subtype.ext (Prod.ext h₁ h₂)

variable (c : PrincipalChart P.π P.α)

open Classical in
/-- The fiber coordinate on the pullback (junk off the chart). -/
def pbCoord (z : P.Tot) : P.VH :=
  if h : P.aug z ∈ c.U then (WithGeneratedByTopology.equiv (P.barChart c ⟨z, h⟩)).2
  else Classical.arbitrary P.VH

open Classical in
/-- The inverse chart point (junk off the chart). -/
def pbInv (q : Q) (v : P.VH) : P.Tot :=
  if h : β q ∈ c.U then ((P.barChart c).symm (WithGeneratedByTopology.equiv.symm (⟨β q, h⟩, v))).1
  else Classical.choose (P.aug_surjective (β q))

theorem aug_pbInv (q : Q) (v : P.VH) : β q = P.aug (pbInv (β := β) c q v) := by
  unfold pbInv
  split_ifs with h
  · rw [aug_barChart_symm c, Equiv.apply_symm_apply]
  · exact (Classical.choose_spec (P.aug_surjective (β q))).symm

theorem barChart_symm_eq (z : P.Tot) (h : P.aug z ∈ c.U) (h' : P.aug z ∈ c.U) :
    (P.barChart c).symm (WithGeneratedByTopology.equiv.symm (⟨P.aug z, h'⟩,
      (WithGeneratedByTopology.equiv (P.barChart c ⟨z, h⟩)).2)) = ⟨z, h⟩ := by
  have : (WithGeneratedByTopology.equiv.symm (⟨P.aug z, h'⟩,
      (WithGeneratedByTopology.equiv (P.barChart c ⟨z, h⟩)).2) : kProd.{u} c.U P.VH) =
      P.barChart c ⟨z, h⟩ := by
    apply WithGeneratedByTopology.equiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [this, Homeomorph.symm_apply_apply]

variable [LocallyCompactSpace Q] [T2Space Q]

/-- **The pulled-back chart over `β⁻¹(U)`**, an ordinary Mathlib trivialization with fiber
`V_H`. -/
def pbTriv : Bundle.Trivialization P.VH (P.pbProj β) where
  toFun p := (P.pbProj β p, pbCoord c p.tot)
  invFun q := Pb.mk q.1 (pbInv c q.1 q.2) (aug_pbInv c q.1 q.2)
  source := P.pbProj β ⁻¹' (β ⁻¹' c.U)
  target := (β ⁻¹' c.U) ×ˢ Set.univ
  map_source' _ hp := ⟨hp, Set.mem_univ _⟩
  map_target' _ hq := hq.1
  left_inv' p hp := by
    have h : P.aug p.tot ∈ c.U := by rw [← p.spec]; exact hp
    refine Pb.ext rfl ?_
    show pbInv c (P.pbProj β p) (pbCoord c p.tot) = p.tot
    have hb : β (P.pbProj β p) ∈ c.U := hp
    rw [pbInv, dite_eq_left hb, pbCoord, dite_eq_left h]
    have := barChart_symm_eq c p.tot h (p.spec ▸ hb)
    simp only [p.spec]
    rw [this]
  right_inv' q hq := by
    obtain ⟨q, v⟩ := q
    have hb : β q ∈ c.U := hq.1
    have h : P.aug (pbInv (β := β) c q v) ∈ c.U := by rw [← aug_pbInv]; exact hb
    refine Prod.ext rfl ?_
    show pbCoord c (pbInv (β := β) c q v) = v
    rw [pbCoord, dite_eq_left h]
    have e1 : (⟨pbInv (β := β) c q v, h⟩ : P.aug ⁻¹' c.U) =
        (P.barChart c).symm (WithGeneratedByTopology.equiv.symm (⟨β q, hb⟩, v)) := by
      apply Subtype.ext
      show pbInv c q v = _
      rw [pbInv, dite_eq_left hb]
    rw [e1, Homeomorph.apply_symm_apply, Equiv.apply_symm_apply]
  open_source := (c.isOpen_U.preimage β.continuous).preimage (P.pbProj β).continuous
  open_target := (c.isOpen_U.preimage β.continuous).prod isOpen_univ
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hmem : ∀ p : P.pbProj β ⁻¹' (β ⁻¹' c.U), P.aug p.1.tot ∈ c.U := fun p => by
      rw [← p.1.spec]; exact p.2
    have hz : Continuous fun p : P.pbProj β ⁻¹' (β ⁻¹' c.U) =>
        (⟨p.1.tot, hmem p⟩ : P.aug ⁻¹' c.U) :=
      (continuous_pb_tot.comp continuous_subtype_val).subtype_mk _
    refine (((P.pbProj β).continuous.comp continuous_subtype_val).prodMk
      (continuous_snd.comp (WithGeneratedByTopology.continuous_equiv.comp
        ((P.barChart c).continuous.comp hz)))).congr fun p => ?_
    show _ = (P.pbProj β p.1, pbCoord c p.1.tot)
    rw [pbCoord, dite_eq_left (hmem p)]
    rfl
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : IsGeneratedBy tests.{u} (Q × P.VH) := isGeneratedBy_prod_any_left Q
    have : IsGeneratedBy tests.{u} ((β ⁻¹' c.U) ×ˢ (Set.univ : Set P.VH)) :=
      isGeneratedBy_of_isOpen ((c.isOpen_U.preimage β.continuous).prod isOpen_univ)
    have hk : Continuous fun q : ((β ⁻¹' c.U) ×ˢ (Set.univ : Set P.VH)) =>
        (WithGeneratedByTopology.equiv.symm (⟨β q.1.1, q.2.1⟩, q.1.2) : kProd.{u} c.U P.VH) :=
      (kProdLift (A := c.U) (T := P.VH)
        ⟨fun q : ((β ⁻¹' c.U) ×ˢ (Set.univ : Set P.VH)) => (⟨β q.1.1, q.2.1⟩ : c.U),
          ((β.continuous.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _)⟩
        ⟨fun q => q.1.2, continuous_snd.comp continuous_subtype_val⟩).continuous
    have hz := continuous_subtype_val.comp ((P.barChart c).symm.continuous.comp hk)
    refine (((continuous_fst.comp continuous_subtype_val).prodMk hz).subtype_mk
      (fun q => ?_) |>.congr fun q => ?_)
    · show β q.1.1 = P.aug ((P.barChart c).symm _).1
      rw [aug_barChart_symm c]
      rfl
    · refine Pb.ext rfl ?_
      show _ = pbInv c q.1.1 q.1.2
      have hq : β q.1.1 ∈ c.U := (Set.mem_prod.1 q.2).1
      rw [pbInv, dite_eq_left hq]
      rfl
  baseSet := β ⁻¹' c.U
  open_baseSet := c.isOpen_U.preimage β.continuous
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The pullback projection along any map from a locally compact Hausdorff space is a Serre
fibration. -/
theorem isSerreFibration_pbProj : IsSerreFibration (P.pbProj β) :=
  isSerreFibration_of_locallyTrivial (F := P.VH) fun q => by
    obtain ⟨c, hc⟩ := P.exists_chart (β q)
    exact ⟨pbTriv c, hc⟩

variable (P)

/-- **The augmentation is an ordinary Serre fibration.** Each cube lifting problem is pulled back
into the charts. -/
theorem isSerreFibration_aug : IsSerreFibration P.aug := by
  intro m g H hgH
  let g' : C(Cube m, P.Pb H) :=
    ⟨fun x => Pb.mk (x, 0) (g x) (hgH x), (((continuous_id.prodMk continuous_const)).prodMk
      g.continuous).subtype_mk _⟩
  obtain ⟨L, hL, hpL⟩ := isSerreFibration_pbProj (P := P) (β := H) m g' (ContinuousMap.id _)
    fun x => rfl
  refine ⟨⟨fun y => (L y).tot, continuous_pb_tot.comp L.continuous⟩, fun x => ?_, ?_⟩
  · show (L (x, 0)).tot = g x
    rw [hL x]; rfl
  · ext y
    show P.aug (L y).tot = H y
    rw [← (L y).spec]
    exact congrArg H (congrArg (fun f : C(Cube m × I, Cube m × I) => f y) hpL)

/-! ### Fibers and the weak equivalence -/

/-- **The strict fibers of the augmentation are `V_H`.** -/
def fiberHomeomorph (b : B) : fiber P.aug b ≃ₜ P.VH :=
  let c := Classical.choose (P.exists_chart b)
  have hc : b ∈ c.U := Classical.choose_spec (P.exists_chart b)
  have hz : ∀ z : fiber P.aug b, P.aug z.1 ∈ c.U := fun z => by
    have : P.aug z.1 = b := z.2
    rw [this]; exact hc
  { toFun := fun z => (WithGeneratedByTopology.equiv (P.barChart c ⟨z.1, hz z⟩)).2
    invFun := fun v => ⟨((P.barChart c).symm (WithGeneratedByTopology.equiv.symm (⟨b, hc⟩, v))).1,
      aug_barChart_symm c _⟩
    left_inv := fun z => by
      apply Subtype.ext
      have hb : (⟨b, hc⟩ : c.U) = ⟨P.aug z.1, hz z⟩ := Subtype.ext z.2.symm
      show ((P.barChart c).symm (WithGeneratedByTopology.equiv.symm (⟨b, hc⟩, _))).1 = z.1
      rw [hb, barChart_symm_eq c z.1 (hz z) (hz z)]
    right_inv := fun v => by
      have e1 : (⟨((P.barChart c).symm (WithGeneratedByTopology.equiv.symm (⟨b, hc⟩, v))).1,
          hz ⟨_, aug_barChart_symm c _⟩⟩ : P.aug ⁻¹' c.U) =
          (P.barChart c).symm (WithGeneratedByTopology.equiv.symm (⟨b, hc⟩, v)) := Subtype.ext rfl
      show (WithGeneratedByTopology.equiv (P.barChart c ⟨_, _⟩)).2 = v
      rw [e1, Homeomorph.apply_symm_apply, Equiv.apply_symm_apply]
    continuous_toFun := continuous_snd.comp (WithGeneratedByTopology.continuous_equiv.comp
      ((P.barChart c).continuous.comp ((continuous_subtype_val).subtype_mk _)))
    continuous_invFun := by
      have hk := (kProdLift (A := c.U) (T := P.VH) (ContinuousMap.const _ ⟨b, hc⟩)
        (ContinuousMap.id _)).continuous
      exact (continuous_subtype_val.comp ((P.barChart c).symm.continuous.comp hk)).subtype_mk _ }

theorem nonempty_fiber (b : B) : Nonempty (fiber P.aug b) :=
  ⟨(P.fiberHomeomorph b).symm (Classical.arbitrary _)⟩

theorem contractibleSpace_fiber (b : B) : ContractibleSpace (fiber P.aug b) :=
  (P.fiberHomeomorph b).contractibleSpace

/-- **The augmentation is a weak homotopy equivalence** (cubical form: bijective on path
components and on all homotopy groups at all basepoints). -/
theorem isCubicalWeakEquivalence_aug : IsCubicalWeakEquivalence P.aug :=
  isCubicalWeakEquivalence_of_weaklyContractible_fibers (P.isSerreFibration_aug)
    P.nonempty_fiber fun b =>
      haveI := P.contractibleSpace_fiber b
      isCubicalWeakEquivalence_toUnit_of_contractible _

end PrincipalBundle

end StableAdams.ArithmeticFractureSquare.Bar
