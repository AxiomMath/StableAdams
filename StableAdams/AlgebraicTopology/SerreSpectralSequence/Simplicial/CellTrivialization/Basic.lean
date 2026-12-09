module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.CellTrivialization.CellPair
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

/-!
# Cell trivializations

For a morphism of simplicial sets `f : X ⟶ Y` and a simplicial set `F`, a `CellTriv f F` is, for
every nondegenerate `d`-simplex `σ` of `Y`, an isomorphism `Φ̂ σ : Δ[d] ⊗ F ≅ Yσ` over `Δ[d]`
(`Yσ` the pullback of `f` along the characteristic map of `σ`), strictly compatible with the faces
`δ i`, `i ≠ 0`, and compatible with the face `δ 0` up to a homotopy over `Δ[d + 1]`, together with
maps `ι v : F ⟶ X` for the vertices `v` of `Y` such that `Φ̂ σ` followed by the projection to `X`
is homotopic to the projection to `F` followed by `ι` of the first vertex of `σ`.

This is the abstract form of the fibre trivialization of
`StableAdams/AlgebraicTopology/SerreSpectralSequence/FiberTransport/SimplexTrivializationFaces.lean`, in which all fibres are modelled on the single simplicial set `F` and the transport along
an edge is the identity.  The relative homology of the cells is then `H_{m+d}(Yσ, ∂Yσ) ≅ H_m(F)`
(`CellTriv.cellHomologyIso`), and the connecting maps of the cells are computed by the Künneth
connecting maps for every face (`CellTriv.kunnethIso_inv_comp_excision_comp_phiHornPair`).
-/

@[expose] public section

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.FiberTriv

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

/-- The first vertex of a simplex. -/
def firstVertex {Y : SSet.{u}} {d : ℕ} (y : Y _⦋d⦌) : Y _⦋0⦌ :=
  Y.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op y

/-- **Cell trivializations** of a simplicial map `f : X ⟶ Y` with model fibre `F`. -/
structure CellTriv {X Y : SSet.{u}} (f : X ⟶ Y) (F : SSet.{u}) where
  /-- The trivialization `Φ̂ σ : Δ[d] ⊗ F ⟶ Yσ`. -/
  phi : ∀ {d : ℕ} (σ : Y.nonDegenerate d), (Δ[d] : SSet.{u}) ⊗ F ⟶ fibre f σ
  /-- Its inverse. -/
  psi : ∀ {d : ℕ} (σ : Y.nonDegenerate d), fibre f σ ⟶ (Δ[d] : SSet.{u}) ⊗ F
  phi_psi : ∀ {d : ℕ} (σ : Y.nonDegenerate d), phi σ ≫ psi σ = 𝟙 _
  psi_phi : ∀ {d : ℕ} (σ : Y.nonDegenerate d), psi σ ≫ phi σ = 𝟙 _
  /-- `Φ̂ σ` lies over `Δ[d]`. -/
  phi_snd : ∀ {d : ℕ} (σ : Y.nonDegenerate d), phi σ ≫ sndMap f σ = fst _ _
  /-- Strict compatibility with the faces `δ i`, `i ≠ 0`. -/
  face : ∀ {d : ℕ} (σ : Y.nonDegenerate (d + 1)) (τ : Y.nonDegenerate d) (i : Fin (d + 2))
    (hτ : τ.1 = Y.δ i σ.1), i ≠ 0 →
      SSet.stdSimplex.δ i ▷ F ≫ phi σ = phi τ ≫ fibreFaceMap f σ τ i hτ
  /-- Compatibility with the face `δ 0` up to a homotopy over `Δ[d + 1]`. -/
  face_zero : ∀ {d : ℕ} (σ : Y.nonDegenerate (d + 1)) (τ : Y.nonDegenerate d)
    (hτ : τ.1 = Y.δ 0 σ.1),
      Nonempty (OverHomotopy (sndMap f σ) (fst _ _ ≫ SSet.stdSimplex.δ 0)
        (SSet.stdSimplex.δ 0 ▷ F ≫ phi σ) (phi τ ≫ fibreFaceMap f σ τ 0 hτ))
  /-- The inclusions of the fibres over the vertices. -/
  incl : Y _⦋0⦌ → (F ⟶ X)
  /-- The trivialization followed by the projection to `X` is homotopic to the inclusion of the
  fibre over the first vertex. -/
  edge : ∀ {d : ℕ} (σ : Y.nonDegenerate d),
    Nonempty (SSet.Homotopy (snd (Δ[d] : SSet.{u}) F ≫ incl (firstVertex σ.1))
      (phi σ ≫ fstMap f σ))

namespace CellTriv

variable {X Y : SSet.{u}} {f : X ⟶ Y} {F : SSet.{u}} (T : CellTriv f F)

theorem psi_fst {d : ℕ} (σ : Y.nonDegenerate d) : T.psi σ ≫ fst _ _ = sndMap f σ := by
  rw [← T.phi_snd σ, ← Category.assoc, T.psi_phi, Category.id_comp]

section Boundary

variable {d : ℕ} (σ : Y.nonDegenerate d)

/-- The map `∂Yσ ⟶ ∂Δ[d]` induced by the second projection `Yσ ⟶ Δ[d]`. -/
def fibreBoundaryToBoundary :
    ((fibreBoundary f σ : (fibre f σ).Subcomplex) : SSet.{u}) ⟶
      ((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) :=
  SSet.Subcomplex.lift ((fibreBoundary f σ).ι ≫ sndMap _ σ)
    (by
      rintro n _ ⟨⟨x, hx⟩, rfl⟩
      exact hx)

omit T in
theorem fibreBoundaryToBoundary_ι :
    fibreBoundaryToBoundary (f := f) σ ≫ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι =
      (fibreBoundary f σ).ι ≫ sndMap _ σ :=
  SSet.Subcomplex.lift_ι _ _

/-- `Φ̂` restricted to the boundaries: `∂Δ[d] ⊗ F ⟶ ∂Yσ`. -/
def phiBoundary :
    ((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ F ⟶
      ((fibreBoundary f σ : (fibre f σ).Subcomplex) : SSet.{u}) :=
  SSet.Subcomplex.lift ((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι ▷ F ≫ T.phi σ)
    (range_le_preimage (sndMap _ σ) ∂Δ[d] _ (fst _ _) (by
      rw [Category.assoc, T.phi_snd, whiskerRight_fst]))

theorem phiBoundary_ι :
    T.phiBoundary σ ≫ (fibreBoundary f σ).ι =
      (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι ▷ F ≫ T.phi σ :=
  SSet.Subcomplex.lift_ι _ _

/-- `Ψ̂` restricted to the boundaries: `∂Yσ ⟶ ∂Δ[d] ⊗ F`. -/
def psiBoundary :
    ((fibreBoundary f σ : (fibre f σ).Subcomplex) : SSet.{u}) ⟶
      ((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ F :=
  lift (fibreBoundaryToBoundary σ) ((fibreBoundary f σ).ι ≫ T.psi σ ≫ snd _ _)

theorem psiBoundary_ι :
    T.psiBoundary σ ≫ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι ▷ F =
      (fibreBoundary f σ).ι ≫ T.psi σ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, psiBoundary, lift_fst,
      fibreBoundaryToBoundary_ι, Category.assoc, T.psi_fst]
  · rw [Category.assoc, whiskerRight_snd, psiBoundary, lift_snd, Category.assoc]

theorem phiBoundary_psiBoundary : T.phiBoundary σ ≫ T.psiBoundary σ = 𝟙 _ := by
  rw [← cancel_mono ((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι ▷ F), Category.assoc,
    psiBoundary_ι, ← Category.assoc, phiBoundary_ι, Category.assoc, T.phi_psi, Category.comp_id,
    Category.id_comp]

theorem psiBoundary_phiBoundary : T.psiBoundary σ ≫ T.phiBoundary σ = 𝟙 _ := by
  rw [← cancel_mono (fibreBoundary f σ).ι, Category.assoc, phiBoundary_ι, ← Category.assoc,
    psiBoundary_ι, Category.assoc, T.psi_phi, Category.comp_id, Category.id_comp]

/-- The morphism of pairs `Φ̂ σ : (∂Δ[d] ⊗ F ⊆ Δ[d] ⊗ F) ⟶ (∂Yσ ⊆ Yσ)`. -/
def phiPair : kunnethPair d F ⟶ cellPair f σ :=
  SSetPair.homMk (T.phiBoundary σ) (T.phi σ) (T.phiBoundary_ι σ)

/-- The morphism of pairs `Ψ̂ σ : (∂Yσ ⊆ Yσ) ⟶ (∂Δ[d] ⊗ F ⊆ Δ[d] ⊗ F)`. -/
def psiPair : cellPair f σ ⟶ kunnethPair d F :=
  SSetPair.homMk (T.psiBoundary σ) (T.psi σ) (T.psiBoundary_ι σ)

@[simp] theorem phiPair_left : (T.phiPair σ).left = T.phiBoundary σ := rfl
@[simp] theorem phiPair_right : (T.phiPair σ).right = T.phi σ := rfl

theorem phiPair_psiPair : T.phiPair σ ≫ T.psiPair σ = 𝟙 _ :=
  MorphismProperty.Arrow.Hom.ext (T.phiBoundary_psiBoundary σ) (T.phi_psi σ)

theorem psiPair_phiPair : T.psiPair σ ≫ T.phiPair σ = 𝟙 _ :=
  MorphismProperty.Arrow.Hom.ext (T.psiBoundary_phiBoundary σ) (T.psi_phi σ)

end Boundary

section HomologyIso

variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)
  {d : ℕ} (σ : Y.nonDegenerate d)

/-- The isomorphism of relative homology `H_n(Yσ, ∂Yσ) ≅ H_n(Δ[d] ⊗ F, ∂Δ[d] ⊗ F)`. -/
def cellPairIsoKunneth (n : ℕ) :
    (cellPair f σ).homology R n ≅ (kunnethPair d F).homology R n where
  hom := SSetPair.homologyMap (T.psiPair σ) R n
  inv := SSetPair.homologyMap (T.phiPair σ) R n
  hom_inv_id := by rw [← SSetPair.homologyMap_comp, T.psiPair_phiPair, SSetPair.homologyMap_id]
  inv_hom_id := by rw [← SSetPair.homologyMap_comp, T.phiPair_psiPair, SSetPair.homologyMap_id]

/-- The isomorphism `H_{m+d}(Yσ, ∂Yσ) ≅ H_m(F)`. -/
def cellHomologyIso (m : ℕ) : (cellPair f σ).homology R (m + d) ≅ F.homology R m :=
  T.cellPairIsoKunneth R σ (m + d) ≪≫ kunnethIso R d m F

end HomologyIso

section PhiHorn

variable {d : ℕ} (σ : Y.nonDegenerate (d + 1)) (i : Fin (d + 2))

/-- `Φ̂ σ` restricted to the horn: `Λ[d + 1, i] ⊗ F ⟶ Y_{Λ_i}`. -/
def phiHorn :
    ((Λ[d + 1, i] : (Δ[d + 1] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ F ⟶
      ((fibreHorn f σ i : (fibre f σ).Subcomplex) : SSet.{u}) :=
  SSet.Subcomplex.lift
    ((Λ[d + 1, i] : (Δ[d + 1] : SSet.{u}).Subcomplex).ι ▷ F ≫ T.phi σ)
    (range_le_preimage (sndMap _ σ) Λ[d + 1, i] _ (fst _ _) (by
      rw [Category.assoc, T.phi_snd, whiskerRight_fst]))

theorem phiHorn_ι :
    T.phiHorn σ i ≫ (fibreHorn f σ i).ι =
      (Λ[d + 1, i] : (Δ[d + 1] : SSet.{u}).Subcomplex).ι ▷ F ≫ T.phi σ :=
  SSet.Subcomplex.lift_ι _ _

/-- The morphism of pairs `Φ̂ σ : (Λ[d + 1, i] ⊗ F ⊆ ∂Δ[d + 1] ⊗ F) ⟶ (Y_{Λ_i} ⊆ ∂Yσ)`. -/
def phiHornPair : kunnethHornPair d i F ⟶ fibreHornPair f σ i :=
  SSetPair.homMk (T.phiHorn σ i) (T.phiBoundary σ) (by
    refine (cancel_mono (fibreBoundary f σ).ι).1 ?_
    change (T.phiHorn σ i ≫ SSet.Subcomplex.homOfLE
        (fibreHorn_le_fibreBoundary f σ i)) ≫ (fibreBoundary f σ).ι =
      (Kunneth.hornToBoundary d i ▷ F ≫ T.phiBoundary σ) ≫ (fibreBoundary f σ).ι
    rw [Category.assoc, Category.assoc, SSet.Subcomplex.homOfLE_ι, phiHorn_ι,
      phiBoundary_ι, ← Category.assoc (Kunneth.hornToBoundary d i ▷ _),
      ← comp_whiskerRight, hornToBoundary_comp_ι])

end PhiHorn

section Relations

variable {d : ℕ} (σ : Y.nonDegenerate (d + 1)) (τ : Y.nonDegenerate d) (i : Fin (d + 2))
  (hτ : τ.1 = Y.δ i σ.1)

theorem whiskerRight_δ_phi_comp_snd :
    (SSet.stdSimplex.δ i ▷ F ≫ T.phi σ) ≫ sndMap f σ = fst _ _ ≫ SSet.stdSimplex.δ i := by
  rw [Category.assoc, T.phi_snd, whiskerRight_fst]

theorem phi_comp_fibreFaceMap_comp_snd :
    (T.phi τ ≫ fibreFaceMap f σ τ i hτ) ≫ sndMap f σ = fst _ _ ≫ SSet.stdSimplex.δ i := by
  rw [Category.assoc, fibreFaceMap_comp_snd, ← Category.assoc, T.phi_snd]

theorem kunnethExcisionMap_comp_phiHornPair :
    kunnethExcisionMap d i F ≫ T.phiHornPair σ i =
      overPair f σ i (SSet.stdSimplex.δ i ▷ F ≫ T.phi σ) (T.whiskerRight_δ_phi_comp_snd σ i) := by
  apply MorphismProperty.Arrow.Hom.ext
  · show Kunneth.boundaryToHorn d i ▷ F ≫ T.phiHorn σ i =
      overPairLeft f σ i (SSet.stdSimplex.δ i ▷ F ≫ T.phi σ) (T.whiskerRight_δ_phi_comp_snd σ i)
    refine (cancel_mono (fibreHorn f σ i).ι).1 ?_
    rw [Category.assoc, phiHorn_ι, overPairLeft_ι, ← Category.assoc,
      ← comp_whiskerRight, boundaryToHorn_comp_ι, comp_whiskerRight, Category.assoc]
  · show SSet.boundary.ι i ▷ F ≫ T.phiBoundary σ =
      overPairRight f σ i (SSet.stdSimplex.δ i ▷ F ≫ T.phi σ) (T.whiskerRight_δ_phi_comp_snd σ i)
    refine (cancel_mono (fibreBoundary f σ).ι).1 ?_
    rw [Category.assoc, phiBoundary_ι, overPairRight_ι, ← Category.assoc,
      ← comp_whiskerRight, SSet.boundary.ι_ι]

theorem phiPair_comp_fibreExcisionPair :
    T.phiPair τ ≫ fibreExcisionPair f σ τ i hτ =
      overPair f σ i (T.phi τ ≫ fibreFaceMap f σ τ i hτ)
        (T.phi_comp_fibreFaceMap_comp_snd σ τ i hτ) := by
  apply MorphismProperty.Arrow.Hom.ext
  · show T.phiBoundary τ ≫ fibreExcisionLeft f σ τ i hτ =
      overPairLeft f σ i (T.phi τ ≫ fibreFaceMap f σ τ i hτ)
        (T.phi_comp_fibreFaceMap_comp_snd σ τ i hτ)
    refine (cancel_mono (fibreHorn f σ i).ι).1 ?_
    rw [Category.assoc, fibreExcisionLeft_ι, overPairLeft_ι, ← Category.assoc,
      phiBoundary_ι, Category.assoc]
  · show T.phi τ ≫ fibreExcisionRight f σ τ i hτ =
      overPairRight f σ i (T.phi τ ≫ fibreFaceMap f σ τ i hτ)
        (T.phi_comp_fibreFaceMap_comp_snd σ τ i hτ)
    refine (cancel_mono (fibreBoundary f σ).ι).1 ?_
    rw [Category.assoc, fibreExcisionRight_ι, overPairRight_ι]

end Relations

section HomologyFaces

variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)
  {d : ℕ} (σ : Y.nonDegenerate (d + 1)) (τ : Y.nonDegenerate d)

/-- **Compatibility of `Φ̂` with every face on relative homology.** -/
theorem homologyMap_phiPair_face (i : Fin (d + 2)) (hτ : τ.1 = Y.δ i σ.1) (n : ℕ) :
    SSetPair.homologyMap (kunnethExcisionMap d i F) R n ≫
        SSetPair.homologyMap (T.phiHornPair σ i) R n =
      SSetPair.homologyMap (T.phiPair τ) R n ≫
        SSetPair.homologyMap (fibreExcisionPair f σ τ i hτ) R n := by
  rw [← SSetPair.homologyMap_comp, ← SSetPair.homologyMap_comp,
    kunnethExcisionMap_comp_phiHornPair, phiPair_comp_fibreExcisionPair]
  by_cases hi : i = 0
  · subst hi
    obtain ⟨H⟩ := T.face_zero σ τ hτ
    exact homologyMap_overPair_eq_of_overHomotopy R f σ 0 _ _ _ _ H n
  · exact congrArg (fun φ => SSetPair.homologyMap φ R n)
      (overPair_congr _ σ i _ _ (T.face σ τ i hτ hi))

end HomologyFaces

section Connecting

variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)
  {d : ℕ} (σ : Y.nonDegenerate (d + 1)) (i : Fin (d + 2))

theorem homologyMap_phiPair_comp_homologyδ_comp_homologyπ (n : ℕ) :
    SSetPair.homologyMap (T.phiPair σ) R (n + 1) ≫
        (cellPair f σ).homologyδ R (n + 1) n ≫ (fibreHornPair f σ i).homologyπ R n =
      kunnethTripleδ R d i n F ≫ SSetPair.homologyMap (T.phiHornPair σ i) R n := by
  have h1 := pair_homologyδ_naturality R (T.phiPair σ) (n + 1) n rfl
  have h2 := pair_homologyπ_naturality R (T.phiHornPair σ i) n
  have e1 := Category.assoc (SSetPair.homologyMap (T.phiPair σ) R (n + 1))
    ((cellPair f σ).homologyδ R (n + 1) n) ((fibreHornPair f σ i).homologyπ R n)
  rw [← e1, ← h1]
  exact ((Category.assoc _ _ _).trans
    (congrArg (fun x => (kunnethPair (d + 1) F).homologyδ R (n + 1) n ≫ x) h2)).trans
    (Category.assoc _ _ _).symm

end Connecting

section Assembled

variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)
  {d : ℕ} (σ : Y.nonDegenerate (d + 1)) (τ : Y.nonDegenerate d)

theorem cellHomologyIso_inv_comp_homologyδ_comp_homologyπ (i : Fin (d + 2)) (m : ℕ) :
    (T.cellHomologyIso R σ m).inv ≫
        (cellPair f σ).homologyδ R (m + (d + 1)) (m + d) ≫
          (fibreHornPair f σ i).homologyπ R (m + d) =
      (kunnethIso R (d + 1) m F).inv ≫ kunnethTripleδ R d i (m + d) F ≫
        SSetPair.homologyMap (T.phiHornPair σ i) R (m + d) := by
  have h := T.homologyMap_phiPair_comp_homologyδ_comp_homologyπ R σ i (m + d)
  simp only [cellHomologyIso, cellPairIsoKunneth, Iso.trans_inv, Category.assoc]
  exact congrArg (fun t => (kunnethIso R (d + 1) m F).inv ≫ t) h

theorem kunnethIso_inv_comp_excision_comp_phiHornPair (i : Fin (d + 2))
    (hτ : τ.1 = Y.δ i σ.1) (m : ℕ) :
    (kunnethIso R d m F).inv ≫
        SSetPair.homologyMap (kunnethExcisionMap d i F) R (m + d) ≫
          SSetPair.homologyMap (T.phiHornPair σ i) R (m + d) =
      (T.cellHomologyIso R τ m).inv ≫
        SSetPair.homologyMap (fibreExcisionPair f σ τ i hτ) R (m + d) := by
  have h := T.homologyMap_phiPair_face R σ τ i hτ (m + d)
  simp only [cellHomologyIso, cellPairIsoKunneth, Iso.trans_inv, Category.assoc]
  exact congrArg (fun t => (kunnethIso R d m F).inv ≫ t) h

end Assembled

end CellTriv

end StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre
