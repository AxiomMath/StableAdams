module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.StructureMaps
import all Mathlib.Basic.Real.Basic
import all Mathlib.Topology.Compactness.CompactlyCoherentSpace
import all StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ComplexPoints.Realization
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.Topological.Basic
public import StableAdams.Topology.Homotopy.MappingCone.IntervalConeHEP
public import StableAdams.Topology.Category.CGWH.Smash.FatWedge
public import StableAdams.Topology.Compactness.CompactlyGenerated.Sigma
public import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# The realized graded topological permutative data

For a block-presented `P : GradedPermCat (Over SpecC)` whose analytic groups are Hausdorff, locally
compact, with closed-cofibration units, `BlockPres.toData` is the `GradedTopData` with
`Xⁱ = |Xⁱ(ℂ)^{an}|`, `G_i = G_i(ℂ)^{an}` and the realized actions, tensors and symmetry lifts
(`actR`, `tXR`, `sigR`, the analytic `tGAn`). Every axiom is the realization of the corresponding
pointwise axiom; the closed HEP of each realized basepoint comes from the delivered mapping-cone smash
(`kSmash_base_pointHEP` through `kSmashBridge` and `mconeHomeo`) and is transported to the
k-ified HEP `HasHEPk` (`hasHEPk_of_pointHEP`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.SectionedFibrationClassification

namespace StableAdams.AlgebraicPermutativeCategories

noncomputable section

/-! ### HEP transport -/

/-- A closed point cofibration (HEP against all spaces) has the k-ified HEP. -/
theorem hasHEPk_of_pointHEP {X : Type} [TopologicalSpace X] {x : X} (h : PointHEP.{0} X x) :
    HasHEPk ({x} : Set X) := by
  intro Y _ _ f H hf hH h0
  let H' : C(unitInterval, Y) := ⟨fun t => H (⟨x, rfl⟩, t), @Continuous.comp _ _ _ _
    (TopologicalSpace.compactlyGenerated.{0} (({x} : Set X) × unitInterval)) _ _ _ hH
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_test_lift unitInterval _ _ (continuous_const.prodMk continuous_id))⟩
  obtain ⟨G, hG0, hGx⟩ := h.2 Y ⟨f, hf⟩ H' (h0 ⟨x, rfl⟩)
  refine ⟨G, continuous_le_dom (KTest.cg_le_self _) G.continuous, fun y => hG0 y, fun a t => ?_⟩
  obtain ⟨a, ha⟩ := a
  rw [Set.mem_singleton_iff] at ha
  subst ha
  exact hGx t

theorem pointHEP_of_subsingleton {X : Type} [TopologicalSpace X] [Subsingleton X] (x : X) :
    PointHEP.{0} X x := by
  refine ⟨?_, fun Y _ f H _ => ⟨⟨fun p => H p.2, H.continuous.comp continuous_snd⟩, fun y => ?_, fun t => rfl⟩⟩
  · rw [show ({x} : Set X) = Set.univ from Set.eq_univ_of_forall fun y => Subsingleton.elim y x]
    exact isClosed_univ
  · show H 0 = f y
    rw [Subsingleton.elim y x]; assumption

/-- Continuity into a test-generated product out of a k-ified product. -/
lemma kspace_to_kify {S T : Type} [TopologicalSpace S] [TopologicalSpace T] (f : S → T) (hf : Continuous f) :
    Continuous fun p : KSpace S => (WithGeneratedByTopology.equiv.symm (f p) : kify.{0} T) :=
  (kspaceKify T).continuous.comp
    ((StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace S) T f).1 (hf.comp KTest.continuous_kspace_val'))

namespace BlockPres

open GradedPermCat

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P)

/-! ### Rank zero -/

lemma subsingleton_XP_zero (s : SimplexCategoryᵒᵖ) : Subsingleton (P.XP 0 s) :=
  ⟨fun x y => (ptE _).injective ((P.X_zero s).hom_ext _ _)⟩

lemma subsingleton_GP_zero : Subsingleton (P.GP 0) :=
  ⟨fun x y => (ptE _).injective (P.G_zero.hom_ext _ _)⟩

lemma subsingleton_Xr_zero : Subsingleton (B.Xr 0) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨s, t, x, y, rfl, rfl⟩ := common2 (B := B) a b
  haveI := subsingleton_XP_zero (P := P) (op s)
  rw [Subsingleton.elim x y]

/-! ### Separation and basepoints -/

/-- `|Xⁱ| ≃ₜ ⋀ M(fⁱ)`, sending the realized basepoint to the smash basepoint. -/
def toMSmash (i : ℕ) : B.Xr i ≃ₜ StableAdams.SimplicialSpaceRealization.MSmash (B.f i) :=
  (B.qe i).trans (StableAdams.SimplicialSpaceRealization.smashHomeoAnyK (B.f i))

lemma toMSmash_ptR (i : ℕ) : B.toMSmash i (B.ptR i) = StableAdams.SimplicialSpaceRealization.smashBase _ _ := by
  show StableAdams.SimplicialSpaceRealization.smashHomeoAnyK (B.f i) (WithGeneratedByTopology.equiv.symm
    (StableAdams.SimplicialSpaceRealization.mk _ ((B.e i).hom.app (op (SimplexCategory.mk 0)) (P.ptAn i _)) StableAdams.SimplicialSpaceRealization.pt0)) = _
  rw [B.e_pt i]
  rfl

instance t2Space_Xr (i : ℕ) : T2Space (B.Xr i) :=
  haveI := StableAdams.SimplicialSpaceRealization.t2Space_MSmash_any (B.f i)
  (B.toMSmash i).isEmbedding.t2Space

theorem pointHEP_ptR (i : ℕ) : PointHEP.{0} (B.Xr i) (B.ptR i) := by
  refine PointHEP.of_homeomorph (B.toMSmash i) ?_
  rw [toMSmash_ptR]
  rcases isEmpty_or_nonempty (B.κ i) with h | h
  · haveI := StableAdams.SimplicialSpaceRealization.subsingleton_MSmash_of_isEmpty (B.f i)
    exact pointHEP_of_subsingleton _
  · haveI : ∀ j, T2Space (Cone (B.f i j)) := fun j => ConeTop.t2Space_cone _
    let e := (rSmashCongr (b := fun _ => StableAdams.SimplicialSpaceRealization.mcBase) (b' := fun j => Cone.tip _)
      (fun j => mconeHomeo (B.f i j)) fun _ => rfl).trans
      (kSmashBridge (fun j => Cone (B.f i j)) fun j => Cone.tip _)
    refine PointHEP.of_homeomorph e ?_
    exact kSmash_base_pointHEP (fun j => ConeTop.tip_pointHEP (B.f i j))

/-! ### Continuity -/

theorem continuous_actR (i : ℕ) :
    Continuous fun p : KSpace (B.Xr i × P.GP i) => B.actR i (show B.Xr i × P.GP i from p).1 (show B.Xr i × P.GP i from p).2 := by
  have h1 := B.continuous_opR (r := r1 i) (K := P.GP i) (B.actMap i)
  have h2 := kspace_to_kify (S := B.Xr i × P.GP i) (T := P.GP i × ∀ b : Unit, B.Xr (r1 i b))
    (fun p => (p.2, fun _ => p.1)) (continuous_snd.prodMk (continuous_pi fun _ => continuous_fst))
  refine (h1.comp h2).congr fun p => ?_
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  rfl

lemma continuous_pr {i j : ℕ} :
    Continuous fun p : B.Xr i × B.Xr j => (pr (T := B.Xr) p.1 p.2 : ∀ b, B.Xr (r2 i j b)) :=
  continuous_pi fun b => by cases b <;> [exact continuous_snd; exact continuous_fst]

theorem continuous_tXR (i j : ℕ) :
    Continuous fun p : KSpace (B.Xr i × B.Xr j) => B.tXR i j (show B.Xr i × B.Xr j from p).1 (show B.Xr i × B.Xr j from p).2 := by
  have h1 := B.continuous_opR (r := r2 i j) (K := Unit) (B.tXMap i j)
  have h2 := kspace_to_kify (S := B.Xr i × B.Xr j) (T := Unit × ∀ b : Bool, B.Xr (r2 i j b))
    (fun p => ((), pr (T := B.Xr) p.1 p.2)) (continuous_const.prodMk B.continuous_pr)
  refine (h1.comp h2).congr fun p => ?_
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  rfl

theorem continuous_sigR (i j : ℕ) :
    Continuous fun p : KSpace (B.Xr i × B.Xr j) => B.sigR i j (show B.Xr i × B.Xr j from p).1 (show B.Xr i × B.Xr j from p).2 := by
  have h1 := B.continuous_opRc (r := r2 i j) (K := Unit) (B.sigMap i j)
  have h2 := kspace_to_kify (S := B.Xr i × B.Xr j) (T := Unit × ∀ b : Bool, B.Xr (r2 i j b))
    (fun p => ((), pr (T := B.Xr) p.1 p.2)) (continuous_const.prodMk B.continuous_pr)
  refine (h1.comp h2).congr fun p => ?_
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  rfl

/-! ### Realized axioms -/

variable {B}

theorem actR_one (i : ℕ) (x : B.Xr i) : B.actR i x 1 = x := by
  obtain ⟨s, t, x, rfl⟩ := common1 (B := B) x
  rw [actR_mk, actAn_one]

theorem actR_mul (i : ℕ) (x : B.Xr i) (g h : P.GP i) : B.actR i x (g * h) = B.actR i (B.actR i x g) h := by
  obtain ⟨s, t, x, rfl⟩ := common1 (B := B) x
  rw [actR_mk, actR_mk, actR_mk, actAn_mul]

theorem tXR_act (i j : ℕ) (x : B.Xr i) (y : B.Xr j) (g : P.GP i) (h : P.GP j) :
    B.tXR i j (B.actR i x g) (B.actR j y h) = B.actR (i + j) (B.tXR i j x y) (tGAn g h) := by
  obtain ⟨s, t, x, y, rfl, rfl⟩ := common2 (B := B) x y
  rw [actR_mk, actR_mk, tXR_mk, tXR_mk, actR_mk, tXAn_act]

theorem collapseR_left (i j : ℕ) (y : B.Xr j) (hi : 0 < i) (hj : 0 < j) :
    B.tXR i j (B.ptR i) y = B.ptR (i + j) := by
  obtain ⟨s, t, y, rfl⟩ := common1 (B := B) y
  rw [ptR_eq i s t, tXR_mk, collapseA_left hi hj, ← ptR_eq]

theorem collapseR_right (i j : ℕ) (x : B.Xr i) (hi : 0 < i) (hj : 0 < j) :
    B.tXR i j x (B.ptR j) = B.ptR (i + j) := by
  obtain ⟨s, t, x, rfl⟩ := common1 (B := B) x
  rw [ptR_eq j s t, tXR_mk, collapseA_right hi hj, ← ptR_eq]

theorem tXR_unit_left (j : ℕ) (u : B.Xr 0) (y : B.Xr j) : B.tXR 0 j u y = (Nat.zero_add j).symm ▸ y := by
  obtain ⟨s, t, u, y, rfl, rfl⟩ := common2 (B := B) u y
  rw [tXR_mk, tXAn_unit_left, cast_mkR]

theorem tXR_unit_right (i : ℕ) (x : B.Xr i) (u : B.Xr 0) : B.tXR i 0 x u = x := by
  obtain ⟨s, t, x, u, rfl, rfl⟩ := common2 (B := B) x u
  rw [tXR_mk, tXAn_unit_right]

theorem tXR_assoc (i j k : ℕ) (x : B.Xr i) (y : B.Xr j) (z : B.Xr k) :
    (Nat.add_assoc i j k ▸ B.tXR (i + j) k (B.tXR i j x y) z : B.Xr (i + (j + k))) =
      B.tXR i (j + k) x (B.tXR j k y z) := by
  obtain ⟨s, t, x, y, z, rfl, rfl, rfl⟩ := common3 (B := B) x y z
  rw [tXR_mk, tXR_mk, tXR_mk, tXR_mk, cast_mkR, tXAn_assoc]

theorem sigR_tgt (i j : ℕ) (x : B.Xr i) (y : B.Xr j) :
    B.actR (i + j) (B.tXR i j x y) (B.sigR i j x y) = (Nat.add_comm j i ▸ B.tXR j i y x : B.Xr (i + j)) := by
  obtain ⟨s, t, x, y, rfl, rfl⟩ := common2 (B := B) x y
  rw [tXR_mk, sigR_mk, actR_mk, tXR_mk, cast_mkR, sigAn_tgt]

theorem sigR_natural (i j : ℕ) (x : B.Xr i) (y : B.Xr j) (g : P.GP i) (h : P.GP j) :
    tGAn g h * B.sigR i j (B.actR i x g) (B.actR j y h) = B.sigR i j x y * (Nat.add_comm j i ▸ tGAn h g : P.GP (i + j)) := by
  obtain ⟨s, t, x, y, rfl, rfl⟩ := common2 (B := B) x y
  rw [actR_mk, actR_mk, sigR_mk, sigR_mk, sigAn_natural]

theorem sigR_unit_left (j : ℕ) (u : B.Xr 0) (y : B.Xr j) : B.sigR 0 j u y = 1 := by
  obtain ⟨s, t, u, y, rfl, rfl⟩ := common2 (B := B) u y
  rw [sigR_mk, sigAn_unit_left]

theorem sigR_unit_right (i : ℕ) (x : B.Xr i) (u : B.Xr 0) : B.sigR i 0 x u = 1 := by
  obtain ⟨s, t, x, u, rfl, rfl⟩ := common2 (B := B) x u
  rw [sigR_mk, sigAn_unit_right]

theorem sigR_sig (i j : ℕ) (x : B.Xr i) (y : B.Xr j) :
    B.sigR i j x y * (Nat.add_comm j i ▸ B.sigR j i y x : P.GP (i + j)) = 1 := by
  obtain ⟨s, t, x, y, rfl, rfl⟩ := common2 (B := B) x y
  rw [sigR_mk, sigR_mk, sigAn_sig]

theorem hexagonR (i j k : ℕ) (x : B.Xr i) (y : B.Xr j) (z : B.Xr k) :
    (Nat.add_assoc i j k ▸ B.sigR (i + j) k (B.tXR i j x y) z : P.GP (i + (j + k))) =
      tGAn 1 (B.sigR j k y z) * (rankHex i j k ▸ tGAn (B.sigR i k x z) 1 : P.GP (i + (j + k))) := by
  obtain ⟨s, t, x, y, z, rfl, rfl, rfl⟩ := common3 (B := B) x y z
  rw [tXR_mk, sigR_mk, sigR_mk, sigR_mk, hexagonA]

variable (B)

/-- The realized graded topological
permutative data of a block-presented graded algebraic permutative category over `ℂ` whose analytic
groups are Hausdorff and locally compact with closed-cofibration units. -/
def toData [∀ i, T2Space (P.GP i)] [∀ i, LocallyCompactSpace (P.GP i)] (hone : ∀ i, PointHEP.{0} (P.GP i) 1) :
    GradedTopData where
  X := B.Xr
  G := P.GP
  cgX _ := inferInstance
  cgG i := haveI := isGeneratedBy_of_locallyCompact (P.GP i); inferInstance
  t2X := B.t2Space_Xr
  t2G _ := inferInstance
  pt := B.ptR
  hep_pt i := hasHEPk_of_pointHEP (B.pointHEP_ptR i)
  hep_one i := hasHEPk_of_pointHEP (hone i)
  subsingleton_X_zero := B.subsingleton_Xr_zero
  subsingleton_G_zero := subsingleton_GP_zero
  continuous_mul _ := continuous_mul.comp KTest.continuous_kspace_val'
  continuous_inv _ := continuous_inv
  act := B.actR
  act_one := actR_one
  act_mul := actR_mul
  continuous_act := B.continuous_actR
  tX := B.tXR
  tG _ _ := tGAn
  sig := B.sigR
  continuous_tX := B.continuous_tXR
  continuous_tG i j := (continuous_tGAn i j).comp KTest.continuous_kspace_val'
  continuous_sig := B.continuous_sigR
  tG_one := tGAn_one
  tG_mul _ _ := tGAn_mul
  tX_act := tXR_act
  collapse_left := collapseR_left
  collapse_right := collapseR_right
  tX_unit_left := tXR_unit_left
  tX_unit_right := tXR_unit_right
  tG_unit_left _ := tGAn_unit_left
  tG_unit_right _ := tGAn_unit_right
  tX_assoc := tXR_assoc
  tG_assoc _ _ _ := tGAn_assoc
  sig_tgt := sigR_tgt
  sig_natural := sigR_natural
  sig_unit_left := sigR_unit_left
  sig_unit_right := sigR_unit_right
  sig_sig := sigR_sig
  hexagon := hexagonR

end BlockPres

end

end StableAdams.AlgebraicPermutativeCategories
