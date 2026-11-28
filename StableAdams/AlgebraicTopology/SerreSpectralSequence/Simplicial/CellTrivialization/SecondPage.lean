module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.CellTrivialization.FirstPage
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.EdgeMap.SkeletalCouple
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.EdgeMap.IdentityCellMap
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.Naturality.SecondPageMap
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.TypeStar

/-!
# The `E²` page of a cell-trivialized map

For `f : X ⟶ Y` with a cell trivialization `T : CellTriv f F`:

* `CellTriv.d1_comp_e1Iso_hom`: under `e1Iso`, `d¹` is the cellular boundary `nondegBoundary` of
  the nondegenerate simplices of `Y` with coefficients `H_q(F)`;
* `CellTriv.e2IsoHomology`: `E²_{d,q} ≅ H_d(Y; H_q(F))`, by comparison with the skeletal filtration
  of `Y` (the identity map with its cell trivialization `idCellTriv`);
* `CellTriv.row0Iso`, `CellTriv.edgeBase_comp_row0Iso_hom`: if `F` has `H_0(F) ≅ H_0(pt)`, then
  `E²_{d,0} ≅ H_d(Y)` and the base edge map is `f_*`.
-/

@[expose] public section

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.FiberTriv StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.Row0

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

section Boundary

variable {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{u} C]

open scoped Classical in
/-- The cellular boundary of the nondegenerate simplices of `Y` with coefficients in `N`. -/
def nondegBoundary (Y : SSet.{u}) (N : C) (d : ℕ) :
    (∐ fun _ : Y.nonDegenerate (d + 1) => N) ⟶ ∐ fun _ : Y.nonDegenerate d => N :=
  Sigma.desc fun τ => ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) •
    (if h : Y.δ i τ.1 ∈ Y.nonDegenerate d then
      Sigma.ι (fun _ : Y.nonDegenerate d => N) ⟨Y.δ i τ.1, h⟩ else 0)

theorem nondegBoundary_naturality (Y : SSet.{u}) {M N : C} (φ : M ⟶ N) (d : ℕ) :
    Limits.Sigma.map (fun _ : Y.nonDegenerate (d + 1) => φ) ≫ nondegBoundary Y N d =
      nondegBoundary Y M d ≫ Limits.Sigma.map (fun _ : Y.nonDegenerate d => φ) := by
  refine Sigma.hom_ext _ _ fun τ => ?_
  classical
  simp only [nondegBoundary, Sigma.ι_map_assoc, Sigma.ι_desc_assoc, Sigma.ι_desc,
    Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : Y.δ i τ.1 ∈ Y.nonDegenerate d
  · simp only [dite_eq_left hi, Sigma.ι_map]
  · simp only [dite_eq_right hi, zero_comp, comp_zero]

end Boundary

namespace CellTriv

variable {X Y : SSet.{u}} {f : X ⟶ Y} {F : SSet.{u}} (T : CellTriv f F)

section Trivial

variable {R : Type u} [Ring R] (A : ModuleCat.{u} R)

open scoped Classical in
/-- **`d¹` is the cellular boundary**, under `e1Iso`. -/
theorem d1_comp_e1Iso_hom (d q : ℕ) :
    d1 A (fil f) (fil_mono f) d q ≫ (T.e1Iso A d q).hom =
      (T.e1Iso A (d + 1) q).hom ≫ nondegBoundary Y (SSet.homology F A q) d := by
  refine (cancel_epi (T.e1Iso A (d + 1) q).inv).1 ?_
  refine Sigma.hom_ext _ _ fun τ => ?_
  rw [T.e1_d1_formula A τ q]
  simp [nondegBoundary]

/-- `e1Iso` followed by the direct sum of a map `φ : H_q(F) ⟶ N`. -/
def trivMap (q : ℕ) {N : ModuleCat.{u} R} (φ : SSet.homology F A q ⟶ N) (d : ℕ) :
    E1 A (fil f) (fil_mono f) d q ⟶ ∐ fun _ : Y.nonDegenerate d => N :=
  (T.e1Iso A d q).hom ≫ Limits.Sigma.map fun _ => φ

instance isIso_trivMap (q : ℕ) {N : ModuleCat.{u} R} (φ : SSet.homology F A q ⟶ N) [IsIso φ]
    (d : ℕ) : IsIso (T.trivMap A q φ d) := by
  unfold trivMap
  infer_instance

theorem d1_comp_trivMap (q : ℕ) {N : ModuleCat.{u} R} (φ : SSet.homology F A q ⟶ N) (d : ℕ) :
    d1 A (fil f) (fil_mono f) d q ≫ T.trivMap A q φ d =
      T.trivMap A q φ (d + 1) ≫ nondegBoundary Y N d := by
  unfold trivMap
  rw [← Category.assoc, d1_comp_e1Iso_hom, Category.assoc, Category.assoc,
    nondegBoundary_naturality]

end Trivial

end CellTriv

section Compare

variable {R : Type u} [Ring R] {X X' Y : SSet.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y} {F F' : SSet.{u}}
  (T : CellTriv f F) (T' : CellTriv f' F') (A A' : ModuleCat.{u} R) (q q' : ℕ)
  {N : ModuleCat.{u} R} (φ : SSet.homology F A q ⟶ N) (φ' : SSet.homology F' A' q' ⟶ N)
  [IsIso φ] [IsIso φ']

/-- Identification of the `E¹`-pages of two cell-trivialized maps over the same base. -/
def e1CompareIso (d : ℕ) :
    E1 A (fil f) (fil_mono f) d q ≅ E1 A' (fil f') (fil_mono f') d q' :=
  asIso (T.trivMap A q φ d) ≪≫ (asIso (T'.trivMap A' q' φ' d)).symm

theorem e1CompareIso_comm (d : ℕ) :
    (e1CompareIso T T' A A' q q' φ φ' (d + 1)).hom ≫ d1 A' (fil f') (fil_mono f') d q' =
      d1 A (fil f) (fil_mono f) d q ≫ (e1CompareIso T T' A A' q q' φ φ' d).hom := by
  have h1 := T.d1_comp_trivMap A q φ d
  have h2 := T'.d1_comp_trivMap A' q' φ' d
  simp only [e1CompareIso, Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv, Category.assoc]
  rw [← Category.assoc (d1 A _ _ d q), h1, Category.assoc]
  refine congrArg (T.trivMap A q φ (d + 1) ≫ ·) ?_
  rw [IsIso.inv_comp_eq, ← Category.assoc, ← h2, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

/-- The identification of the `E¹`-pages induces an isomorphism of the `E²`-complexes. -/
def e2ComplexIso (d : ℕ) :
    E2complex A (fil f) (fil_mono f) d q ≅ E2complex A' (fil f') (fil_mono f') d q' :=
  ShortComplex.isoMk (e1CompareIso T T' A A' q q' φ φ' (d + 1))
    (e1CompareIso T T' A A' q q' φ φ' d) (e1CompareIso T T' A A' q q' φ φ' (d - 1))
    (e1CompareIso_comm T T' A A' q q' φ φ' d)
    (by
      cases d with
      | zero =>
        erw [E2complex_g, E2complex_g, d1Out_zero, d1Out_zero, comp_zero, zero_comp]
      | succ d => exact e1CompareIso_comm T T' A A' q q' φ φ' d)

/-- **The `E²`-pages of two cell-trivialized maps over the same base are isomorphic.** -/
def e2CompareIso (d : ℕ) :
    E2 A (fil f) (fil_mono f) d q ≅ E2 A' (fil f') (fil_mono f') d q' :=
  ShortComplex.homologyMapIso (e2ComplexIso T T' A A' q q' φ φ' d)

end Compare

section Identity

variable (Y : SSet.{u})

theorem idCellRight_face {d : ℕ} (σ : Y.nonDegenerate (d + 1)) (τ : Y.nonDegenerate d)
    (i : Fin (d + 2)) (hτ : τ.1 = Y.δ i σ.1) (K : SSet.{u}) :
    SSet.stdSimplex.δ i ▷ K ≫ idCellRight σ K =
      idCellRight τ K ≫ fibreFaceMap (𝟙 Y) σ τ i hτ := by
  refine fibre_hom_ext (𝟙 Y) σ ?_ ?_
  · rw [Category.assoc, Category.assoc, fibreFaceMap_comp_fst]
    change SSet.stdSimplex.δ i ▷ K ≫ idCellRight σ K ≫ cellFst (𝟙 Y) σ =
      idCellRight τ K ≫ cellFst (𝟙 Y) τ
    rw [idCellRight_fst, idCellRight_fst, whiskerRight_fst_assoc, cellMap_face σ τ i hτ]
  · rw [Category.assoc, Category.assoc, fibreFaceMap_comp_snd]
    change SSet.stdSimplex.δ i ▷ K ≫ idCellRight σ K ≫ cellSnd (𝟙 Y) σ =
      (idCellRight τ K ≫ cellSnd (𝟙 Y) τ) ≫ SSet.stdSimplex.δ i
    rw [idCellRight_snd, idCellRight_snd, whiskerRight_fst]

/-- The constant homotopy of a map lying over a given map. -/
def constOverHomotopy {P Q B' : SSet.{u}} (πQ : Q ⟶ B') (b : P ⟶ B') (g : P ⟶ Q)
    (hg : g ≫ πQ = b) : OverHomotopy πQ b g g where
  homotopy := mkHomotopy (fst P (Δ[1] : SSet.{u}) ≫ g) (by rw [← Category.assoc, SSet.ι₀_fst,
    Category.id_comp]) (by rw [← Category.assoc, SSet.ι₁_fst, Category.id_comp])
  over := by simp [mkHomotopy, hg]

theorem cellMap_app_vertex {d : ℕ} (σ : Y.nonDegenerate d) :
    (cellMap σ).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = firstVertex σ.1 := by
  rfl

/-- **The cell trivialization of the identity of `Y`**, with point fibres. -/
def idCellTriv : CellTriv (𝟙 Y) (Δ[0] : SSet.{u}) where
  phi σ := idCellRight σ Δ[0]
  psi σ := @inv _ _ _ _ (idCellRight σ Δ[0]) (isIso_idCellRight σ SSet.stdSimplex.isTerminalObj₀)
  phi_psi σ := @IsIso.hom_inv_id _ _ _ _ _ (isIso_idCellRight σ SSet.stdSimplex.isTerminalObj₀)
  psi_phi σ := @IsIso.inv_hom_id _ _ _ _ _ (isIso_idCellRight σ SSet.stdSimplex.isTerminalObj₀)
  phi_snd σ := idCellRight_snd σ Δ[0]
  face σ τ i hτ _ := idCellRight_face Y σ τ i hτ Δ[0]
  face_zero σ τ hτ := by
    rw [idCellRight_face Y σ τ 0 hτ Δ[0]]
    exact ⟨constOverHomotopy _ _ _ (by
      rw [Category.assoc, fibreFaceMap_comp_snd, ← Category.assoc]
      change (idCellRight τ Δ[0] ≫ cellSnd (𝟙 Y) τ) ≫ _ = _
      rw [idCellRight_snd])⟩
  incl v := SSet.const v
  edge σ := by
    refine ⟨mkHomotopy (fst _ _ ▷ (Δ[1] : SSet.{u}) ≫ (Kunneth.coneContraction _).h ≫ cellMap σ)
      ?_ ?_⟩
    · rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, ← Category.assoc SSet.ι₀,
        (Kunneth.coneContraction _).h₀, SSet.const_comp, SSet.comp_const, SSet.comp_const]
      rfl
    · rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, ← Category.assoc SSet.ι₁,
        (Kunneth.coneContraction _).h₁, Category.id_comp]
      change _ = idCellRight σ Δ[0] ≫ cellFst (𝟙 Y) σ
      rw [idCellRight_fst]

end Identity

section E2Iso

variable {R : Type u} [Ring R] (A : ModuleCat.{u} R) {X Y : SSet.{u}} {f : X ⟶ Y}
  {F : SSet.{u}} (T : CellTriv f F) (q : ℕ)

instance isConnected_stdSimplex_zero : (Δ[0] : SSet.{u}).IsConnected := by
  rw [SSet.isConnected_iff]
  refine ⟨⟨fun a b => ?_⟩, ?_⟩
  · obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
    have : x = y := SSet.stdSimplex.ext _ _ fun i => Fin.subsingleton_one.elim _ _
    rw [this]
  · exact ⟨SSet.stdSimplex.obj₀Equiv.symm 0⟩

instance isIso_homology₀ε_stdSimplex_zero (M : ModuleCat.{u} R) :
    IsIso (SSet.homology₀ε (Δ[0] : SSet.{u}) M) :=
  inferInstance

/-- **`E²_{d,q}(f) ≅ E²_{d,0}(𝟙 Y; H_q(F))`.** -/
def CellTriv.e2IsoId (d : ℕ) :
    E2 A (fil f) (fil_mono f) d q ≅
      E2 (SSet.homology F A q) (fil (𝟙 Y)) (fil_mono (𝟙 Y)) d 0 :=
  e2CompareIso T (idCellTriv Y) A (SSet.homology F A q) q 0 (𝟙 _)
    (SSet.homology₀ε (Δ[0] : SSet.{u}) (SSet.homology F A q)) d

/-- **The `E²`-page is the homology of the base with coefficients in the homology of the fibre**:
`E²_{d,q} ≅ H_d(Y; H_q(F))`. -/
def CellTriv.e2IsoHomology (d : ℕ) :
    E2 A (fil f) (fil_mono f) d q ≅ SSet.homology Y (SSet.homology F A q) d :=
  T.e2IsoId A q d ≪≫ (skelEdgeBaseIso (SSet.homology F A q) Y d).symm

end E2Iso

section Row0

variable {X Y : SSet.{u}} {f : X ⟶ Y} {F : SSet.{u}} (T : CellTriv f F)

theorem CellTriv.phi_comp_fibreToId {d : ℕ} (σ : Y.nonDegenerate d) {K : SSet.{u}}
    (g : F ⟶ K) :
    T.phi σ ≫ fibreToId f σ = (Δ[d] : SSet.{u}) ◁ g ≫ idCellRight σ K := by
  refine fibre_hom_ext (𝟙 Y) σ ?_ ?_
  · change T.phi σ ≫ fibreToId f σ ≫ cellFst (𝟙 Y) σ =
      (Δ[d] : SSet.{u}) ◁ g ≫ idCellRight σ K ≫ cellFst (𝟙 Y) σ
    rw [fibreToId_fst, idCellRight_fst, whiskerLeft_fst_assoc]
    change T.phi σ ≫ fstMap f σ ≫ f = _
    rw [show fstMap f σ ≫ f = sndMap f σ ≫ cellMap σ from pullback.condition, ← Category.assoc,
      T.phi_snd]
  · change T.phi σ ≫ fibreToId f σ ≫ cellSnd (𝟙 Y) σ =
      (Δ[d] : SSet.{u}) ◁ g ≫ idCellRight σ K ≫ cellSnd (𝟙 Y) σ
    rw [fibreToId_snd, idCellRight_snd, whiskerLeft_fst]
    exact T.phi_snd σ

theorem CellTriv.phiBoundary_comp_fibreBoundaryToId {d : ℕ} (σ : Y.nonDegenerate d)
    {K : SSet.{u}} (g : F ⟶ K) :
    T.phiBoundary σ ≫ fibreBoundaryToId f σ =
      ((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) ◁ g ≫ idCellLeft σ K := by
  refine (cancel_mono (fibreBoundary (𝟙 _) σ).ι).1 ?_
  rw [Category.assoc, fibreBoundaryToId_ι, ← Category.assoc, T.phiBoundary_ι,
    Category.assoc, T.phi_comp_fibreToId σ g, Category.assoc, idCellLeft_ι,
    whisker_exchange_assoc]

theorem CellTriv.phiPair_comp_cellPairMap {d : ℕ} (σ : Y.nonDegenerate d) {K : SSet.{u}}
    (g : F ⟶ K) :
    T.phiPair σ ≫ cellPairMap f σ = kunnethPairMap d g ≫ idCellPair σ K :=
  MorphismProperty.Arrow.Hom.ext (T.phiBoundary_comp_fibreBoundaryToId σ g)
    (T.phi_comp_fibreToId σ g)

theorem isIso_homologyMap_kunnethPairMap {C : Type*} [Category* C] [Abelian C]
    [HasCoproducts.{u} C] (R : C) {K L : SSet.{u}} (g : K ⟶ L) (d m n : ℕ)
    (hn : m + d = n) [IsIso (SSet.homologyMap g R m)] :
    IsIso (SSetPair.homologyMap (kunnethPairMap d g) R n) := by
  subst hn
  have h := kunnethIso_naturality R d m g
  have : SSetPair.homologyMap (kunnethPairMap d g) R (m + d) = (kunnethIso R d m K).hom ≫
      SSet.homologyMap g R m ≫ (kunnethIso R d m L).inv := by
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [this]
  infer_instance

variable {R : Type u} [Ring R] (A : ModuleCat.{u} R)
  [hF : IsIso (SSet.homologyMap (SSet.stdSimplex.isTerminalObj₀.from F) A 0)]

include T hF in
theorem CellTriv.isIso_homologyMap_cellPairMap {d : ℕ} (σ : Y.nonDegenerate d) (n : ℕ)
    (hn : 0 + d = n) : IsIso (SSetPair.homologyMap (cellPairMap f σ) A n) := by
  have hK := SSet.stdSimplex.isTerminalObj₀.{u}
  have hG := isIso_homologyMap_kunnethPairMap A (SSet.stdSimplex.isTerminalObj₀.from F)
    d 0 n hn
  have hI : IsIso (SSetPair.homologyMap (idCellPair σ (Δ[0] : SSet.{u})) A n) := by
    rw [← idCellIso_hom σ hK]
    exact (SSetPair.homologyFunctor A n).map_isIso _
  have key := congrArg (fun t => SSetPair.homologyMap t A n)
    (T.phiPair_comp_cellPairMap σ (SSet.stdSimplex.isTerminalObj₀.from F))
  simp only [SSetPair.homologyMap_comp] at key
  have hiso : SSetPair.homologyMap (cellPairMap f σ) A n =
      (T.cellPairIsoKunneth A σ n).hom ≫
        (SSetPair.homologyMap (kunnethPairMap d (SSet.stdSimplex.isTerminalObj₀.from F)) A n ≫
          SSetPair.homologyMap (idCellPair σ (Δ[0] : SSet.{u})) A n) := by
    rw [← key]
    exact (Iso.hom_inv_id_assoc (T.cellPairIsoKunneth A σ n) _).symm
  rw [hiso]
  infer_instance

include T hF in
theorem CellTriv.isIso_fE_row0 (d : ℕ) :
    IsIso ((ExactCouple.ofSSetHomSquare A f (𝟙 Y) f (𝟙 Y) rfl).fE d (d + 0)) :=
  isIso_homologyMap_filPairMap f d A (d + 0) fun σ =>
    T.isIso_homologyMap_cellPairMap A σ (d + 0) (Nat.zero_add d)

include T hF in
theorem CellTriv.isIso_E2MapSquare_row0 (d : ℕ) :
    IsIso (E2MapSquare A f (𝟙 Y) f (𝟙 Y) rfl d 0) :=
  ExactCouple.Hom.isIso_E2map_of_forall _ 0 (fun d => T.isIso_fE_row0 A d) d

/-- **Row `0` of the `E²`-page is the homology of the base.** -/
def CellTriv.row0Iso (d : ℕ) :
    E2 A (fil f) (fil_mono f) d 0 ≅ SSet.homology Y A d :=
  @asIso _ _ _ _ (E2MapSquare A f (𝟙 Y) f (𝟙 Y) rfl d 0) (T.isIso_E2MapSquare_row0 A d) ≪≫
    (skelEdgeBaseIso A Y d).symm

/-- **The base edge map is `f_*`**, up to the identification of row `0`. -/
theorem CellTriv.edgeBase_comp_row0Iso_hom (d : ℕ) :
    edgeBase A (fil f) (fil_mono f) (fil_zero f) (fil_hfil f) d ≫ (T.row0Iso A d).hom =
      SSet.homologyMap f A d := by
  rw [CellTriv.row0Iso, Iso.trans_hom, asIso_hom, ← Category.assoc,
    ← edgeBase_E2MapSquare A f (𝟙 Y) f (𝟙 Y) rfl d, Category.assoc, Iso.symm_hom,
    ← skelEdgeBaseIso_hom, Iso.hom_inv_id, Category.comp_id]

end Row0

end StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre
