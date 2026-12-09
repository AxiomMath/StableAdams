module

public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.MayerVietoris
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.CollapseQuotient.Basic
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.WeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Local positive-degree homology of the rigid collapse quotient

For a Γ-space with rigid sections `X : RigS G`, a block `U` and pointed `d`, if every rigid
section `E^V`, `V ⊆ U`, is connected with `S`-local positive-degree integral homology, then the
actual retractive quotient `rQuot X d I U = E^U ⊔_L B` has `S`-local positive-degree integral
homology (**`posLocal_rQuot`**): the collapse union `L` is a finite union of sections whose
intersections are sections (`rUnion_eq_sup`, `inf_piece`), and `rQuot` is a pushout along `L ↪ E^U`
(Mayer–Vietoris, `isLocal_homology_pushout_of_connected`). Degree zero is not claimed.
-/

open CategoryTheory Limits AlgebraicTopology Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
  StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreLocal

variable (S : Submonoid ℤ)

/-- Positive-degree locality transfers along isomorphisms of simplicial sets. -/
theorem isLocal_HZ_of_iso {X Y : SSet.{u}} (e : X ≅ Y) {n : ℕ} (h : LocalizationCalculus.IsLocal S (HZ X n)) :
    LocalizationCalculus.IsLocal S (HZ Y n) :=
  isLocal_of_addEquiv ((SSet.homologyFunctor Zl.{u} n).mapIso e).toLinearEquiv.toAddEquiv h

/-- Connectivity transfers along isomorphisms of simplicial sets. -/
theorem isConnected_of_iso {X Y : SSet.{u}} (e : X ≅ Y) [X.IsConnected] : Y.IsConnected := by
  rw [SSet.isConnected_iff]
  refine ⟨⟨fun a b => ?_⟩, ?_⟩
  · obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
    have h := congrArg (SSet.mapπ₀ e.hom) (Subsingleton.elim (SSet.π₀.mk (e.inv.app _ a)) (SSet.π₀.mk (e.inv.app _ b)))
    have ha : e.hom.app _ (e.inv.app _ a) = a := congrArg (fun φ => φ.app _ a) e.inv_hom_id
    have hb : e.hom.app _ (e.inv.app _ b) = b := congrArg (fun φ => φ.app _ b) e.inv_hom_id
    change SSet.π₀.mk (e.hom.app _ (e.inv.app _ a)) = SSet.π₀.mk (e.hom.app _ (e.inv.app _ b)) at h
    rwa [ha, hb] at h
  · obtain ⟨x⟩ := (inferInstance : X.Nonempty)
    exact ⟨e.hom.app _ x⟩

/-- The range of a monomorphism is isomorphic to its source. -/
def rangeIso {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] : X ≅ (SSet.Subcomplex.range f : SSet.{u}) :=
  asIso (SSet.Subcomplex.toRange f)

variable {G : GradedGamma.{u}} (X : RigS G) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)

/-- Sections over `U` connected with `S`-local positive-degree homology. -/
def SecGood : Prop :=
  ∀ V : RS m, V.carrier ⊆ U.carrier → ((X.sec m I).obj V).IsConnected ∧
    ∀ k, LocalizationCalculus.IsLocal S (HZ ((X.sec m I).obj V) (k + 1))

/-- **The collapse union is connected with local positive-degree homology.** -/
theorem posLocal_rUnion (hS : ∀ s ∈ S, s ≠ 0) (hX : SecGood S X I U) :
    ((rUnion X d I U : ((X.sec m I).obj U).Subcomplex) : SSet.{u}).IsConnected ∧
      PosLocal S (rUnion X d I U) := by
  classical
  rw [rUnion_eq_sup d I U X, Finset.sup_eq_iSup]
  refine posLocal_biSup S hS (collapseIdx d I U) (piece (X.sec m I) U) (fun T hT hne => ?_)
    ⟨(zeroRS m).carrier, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (zeroRS_le m U),
      (zeroRS m).base_mem, Or.inl rfl⟩⟩
  have hall : ∀ c ∈ T, (0 : Fin (m + 1)) ∈ c ∧ c ⊆ U.carrier := fun c hc => mem_collapseIdx d I U (hT hc)
  rw [← Finset.inf_eq_iInf, inf_piece _ U hne hall]
  have h0 := inf_mem_zero (t := T) fun c hc => (hall c hc).1
  have hU := inf_sub U hne fun c hc => (hall c hc).2
  rw [piece_of _ U _ h0 hU]
  obtain ⟨hc, hl⟩ := hX ⟨T.inf id, h0⟩ hU
  have e := rangeIso ((X.sec m I).map (incl (S := (⟨T.inf id, h0⟩ : RS m)) (T := U) hU))
  exact ⟨isConnected_of_iso e, fun k => isLocal_HZ_of_iso S e (hl k)⟩

/-- **The rigid quotient has local positive-degree homology.** -/
theorem posLocal_rQuot (hS : ∀ s ∈ S, s ≠ 0) (hX : SecGood S X I U) :
    ∀ k, LocalizationCalculus.IsLocal S (HZ (rQuot X d I U) (k + 1)) := by
  obtain ⟨hc, hl⟩ := posLocal_rUnion S X d I U hS hX
  obtain ⟨hcU, hlU⟩ := hX U subset_rfl
  obtain ⟨-, hlB⟩ := hX (zeroRS m) (zeroRS_le m U)
  exact isLocal_homology_pushout_of_connected S (IsPushout.of_hasPushout _ _) hS hl hlU hlB

end StableAdams.ArithmeticFractureSquare.SerreLocal
