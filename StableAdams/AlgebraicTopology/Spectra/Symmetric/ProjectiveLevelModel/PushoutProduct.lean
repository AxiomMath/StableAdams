module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.Naturality
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.PushoutProduct
public import StableAdams.CategoryTheory.Monoidal.Closed.ParametrizedAdjunction
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MonoidalClosed
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.ModelStructure
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.FreeCofibration
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.DisjointBasepoint.SmashWeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pushout products and SM7 for the projective level model

The simplicial tensor `TK A K = A ∧_𝕊 F_0 K` (`spTensorK`) is parametrized left adjoint to the
mapping object `MapG A X = Map(A, X) = F_𝕊(A, X)_0` (`spMap`, `mapAdj₂`) and, after the symmetry,
to the cotensor `Gc K X = F_𝕊(F_0 K, X)` (`cotAdj₂`).  For `i : A ⟶ A'` and a based `j : K ⟶ L`
let `i □ j : (A' ⊗ K) ⊔_{A ⊗ K} (A ⊗ L) ⟶ A' ⊗ L` be the Leibniz map (`ppSq i j`).

* `pp_free`: `F_n v □ j ≅ F_n (v □_∧ j)` (natural `F_n B ⊗ F_0 K ≅ F_n (B ∧ K)`), so it is an
  `I`-cofibration for underlying monomorphisms `v, j`, and a `J₀`-cofibration if one is weak.
* `pp_cof`, `pp_trivCof`: for every projective cofibration `i` and based `j` with monomorphic
  underlying map, `i □ j` is a projective cofibration; a trivial one (`J₀`-cofibration, hence level
  weak) if `j` is weak or `i` is a trivial cofibration.
* `sm7`: for a projective cofibration `i` and a level fibration `p`, the corner
  `Map(A', X) ⟶ Map(A, X) ×_{Map(A, Y)} Map(A', Y)` is a Kan fibration (underlying), and a trivial
  fibration if `i` is a trivial cofibration or `p` is level weak.
-/

open CategoryTheory Limits Simplicial MorphismProperty HomotopicalAlgebra MonoidalCategory
  MonoidalClosed Opposite

namespace StableAdams.SectionedFibrationClassification.SymSp.ProjLevel

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.SymSp

/-- The simplicial tensor bifunctor `(A, K) ↦ A ∧_𝕊 F_0 K`. -/
noncomputable abbrev TK : SymmetricSpectrum ⥤ PointedSSet.{0} ⥤ SymmetricSpectrum :=
  ParamAdj.tensL (freeSpectrum 0)

lemma TK_obj_obj (A : SymmetricSpectrum) (K : PointedSSet.{0}) :
    (TK.obj A).obj K = (spTensorK A).obj K := rfl

/-- The mapping-object bifunctor `(A, X) ↦ Map(A, X)`. -/
noncomputable abbrev MapG : SymmetricSpectrumᵒᵖ ⥤ SymmetricSpectrum ⥤ PointedSSet.{0} :=
  ParamAdj.mapR (evSpectrum 0)

lemma MapG_obj_obj (A X : SymmetricSpectrum) : (MapG.obj (op A)).obj X = (spMap A).obj X := rfl

/-- **The tensor/mapping parametrized adjunction** `Hom(A ⊗ K, X) ≅ Hom_*(K, Map(A, X))`. -/
noncomputable def mapAdj₂ : TK ⊣₂ MapG := ParamAdj.tensorMapAdj₂ (freeSpectrumAdj 0)

/-- The tensor bifunctor with the pointed simplicial set first, `(K, A) ↦ F_0 K ∧_𝕊 A`. -/
noncomputable abbrev TKc : PointedSSet.{0} ⥤ SymmetricSpectrum ⥤ SymmetricSpectrum :=
  ParamAdj.tensLc (freeSpectrum 0)

/-- The cotensor bifunctor `(K, X) ↦ F_𝕊(F_0 K, X)`. -/
noncomputable abbrev Gc : PointedSSet.{0}ᵒᵖ ⥤ SymmetricSpectrum ⥤ SymmetricSpectrum :=
  ParamAdj.cotR (freeSpectrum 0)

/-- **The tensor/cotensor parametrized adjunction.** -/
noncomputable def cotAdj₂ : TKc ⊣₂ Gc := ParamAdj.tensorCotAdj₂ (freeSpectrum 0)

/-- The Leibniz (pushout-product) square of `i` and `j`. -/
noncomputable abbrev ppSq {A A' : SymmetricSpectrum} (i : A ⟶ A') {K L : PointedSSet.{0}}
    (j : K ⟶ L) := Functor.PushoutObjObj.ofHasPushout TK i j

lemma lift_map_iff {A A' X Y : SymmetricSpectrum} (i : A ⟶ A') {K L : PointedSSet.{0}}
    (j : K ⟶ L) (p : X ⟶ Y) (sqM : MapG.PullbackObjObj i p) :
    HasLiftingProperty (ppSq i j).ι p ↔ HasLiftingProperty j sqM.π :=
  mapAdj₂.hasLiftingProperty_iff _ _

lemma lift_cot_iff {A A' X Y : SymmetricSpectrum} (i : A ⟶ A') {K L : PointedSSet.{0}}
    (j : K ⟶ L) (p : X ⟶ Y) (sqC : Gc.PullbackObjObj j p) :
    HasLiftingProperty (ppSq i j).ι p ↔ HasLiftingProperty i sqC.π :=
  ParamAdj.lift_cot_iff (freeSpectrum 0) i j p sqC

/-! ### Free generators -/

/-- `F_n ⋙ TK`. -/
noncomputable abbrev Tn (n : ℕ) : PointedSSet.{0} ⥤ PointedSSet.{0} ⥤ SymmetricSpectrum :=
  freeSpectrum n ⋙ TK

/-- `(B, K) ↦ F_n (B ∧ K)`. -/
noncomputable abbrev Tn' (n : ℕ) : PointedSSet.{0} ⥤ PointedSSet.{0} ⥤ SymmetricSpectrum :=
  curriedTensor PointedSSet.{0} ⋙
    (Functor.whiskeringRight PointedSSet.{0} PointedSSet.{0} SymmetricSpectrum).obj
      (freeSpectrum n)

/-- The natural `F_n B ⊗ F_0 K ≅ F_n (B ∧ K)` as an isomorphism of bifunctors. -/
noncomputable def TnIso (n : ℕ) : Tn n ≅ Tn' n :=
  NatIso.ofComponents (fun B => NatIso.ofComponents (fun K => freeSmashIso n B K)
    (fun {K K'} j => by
      have := freeSmashIso_natural n (𝟙 B) j
      rw [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at this
      exact this))
    (fun {B B'} v => by
      ext K : 2
      have := freeSmashIso_natural n v (𝟙 K)
      rw [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at this
      exact this)

instance (n : ℕ) : PreservesColimitsOfShape WalkingSpan (freeSpectrum n) :=
  (freeSpectrumAdj n).leftAdjoint_preservesColimits.preservesColimitsOfShape

/-- **`F_n v □ j ≅ F_n (v □_∧ j)`.** -/
noncomputable def ppFreeArrowIso (n : ℕ) {B B' K L : PointedSSet.{0}} (v : B ⟶ B') (j : K ⟶ L) :
    CategoryTheory.Arrow.mk (ppSq ((freeSpectrum n).map v) j).ι ≅
      CategoryTheory.Arrow.mk ((freeSpectrum n).map (ptPP v j)) :=
  let sq0 := Functor.PushoutObjObj.ofHasPushout (Tn n) v j
  let sq1 := sq0.ofNatIso (TnIso n)
  let sq2 := ptoMap (ptPPsq v j) (freeSpectrum n)
  (CategoryTheory.Arrow.isoMk (f := CategoryTheory.Arrow.mk sq0.ι)
      (g := CategoryTheory.Arrow.mk sq1.ι) (Iso.refl _) (((TnIso n).app B').app L)
      (Category.id_comp _)).trans
    (ptoArrowIso sq1 sq2)

lemma plus_right_mono_weak {K L : SSet.{0}} (h : K ⟶ L) [Mono h] :
    Mono (plus.map h).right ∧
      (SSetW.IsWeakEquivalence h → SSetW.IsWeakEquivalence (plus.map h).right) := by
  constructor
  · have : I.rlp.llp h := by rw [KanQuillen.llp_rlp_I]; exact monomorphisms.infer_property h
    have h2 := llp_coprod_map I.rlp Δ[0] h this
    rw [KanQuillen.llp_rlp_I] at h2
    exact h2
  · intro hw
    have ha : anodyneExtensions h :=
      KanQuillen.trivialCofibrations_le_anodyne KanQuillen.keyFacts _
        ⟨monomorphisms.infer_property h, hw⟩
    exact KanQuillen.anodyneExtensions_le_weakEquivalences _
      (llp_coprod_map (fibrations SSet.{0}) Δ[0] h ha)

/-- **Free generators**: `F_n v □ j` is an `I`-cofibration, a `J₀`-cofibration if `v` or `j` is
weak (underlying monomorphisms `v, j`). -/
theorem pp_free (n : ℕ) {B B' K L : PointedSSet.{0}} (v : B ⟶ B') (j : K ⟶ L)
    (hv : Mono v.right) (hj : Mono j.right) :
    genI.rlp.llp (ppSq ((freeSpectrum n).map v) j).ι ∧
      (SSetW.IsWeakEquivalence v.right ∨ SSetW.IsWeakEquivalence j.right →
        genJ0.rlp.llp (ppSq ((freeSpectrum n).map v) j).ι) := by
  have H := ptPP_mono_weak v j hv hj
  have e := ppFreeArrowIso n v j
  refine ⟨?_, fun hw => ?_⟩
  · exact (MorphismProperty.arrow_mk_iso_iff (genI.rlp.llp) e).2 (free_cof n _ H.1)
  · exact (MorphismProperty.arrow_mk_iso_iff (genJ0.rlp.llp) e).2
      (free_trivCof n _ H.1 (H.2 hw))

/-! ### All cofibrations -/

lemma horn_mono_weak (m : ℕ) (a : Fin (m + 2)) :
    SSetW.IsWeakEquivalence (SSet.horn.{0} (m + 1) a).ι := by
  have hJ : J.{0} (SSet.horn.{0} (m + 1) a).ι := by
    simp only [J, iSup_iff]; exact ⟨m, ⟨a⟩⟩
  exact KanQuillen.anodyneExtensions_le_weakEquivalences _ (le_llp_rlp J _ hJ)

/-- **`i □ j` is a projective cofibration**, a trivial one if `j` is weak. -/
theorem pp_cof {A A' : SymmetricSpectrum} (i : A ⟶ A') (hi : genI.rlp.llp i)
    {K L : PointedSSet.{0}} (j : K ⟶ L) (hj : Mono j.right) :
    genI.rlp.llp (ppSq i j).ι ∧ (SSetW.IsWeakEquivalence j.right → genJ0.rlp.llp (ppSq i j).ι) := by
  refine ⟨fun X Y p hp => ?_, fun hw X Y p hp => ?_⟩
  · let sqC := Functor.PullbackObjObj.ofHasPullback Gc j p
    rw [lift_cot_iff i j p sqC]
    refine hi _ (fun _ _ g hg => ?_)
    obtain ⟨q⟩ := hg
    rw [arrI_eq, ← lift_cot_iff _ j p sqC]
    exact (pp_free q.1 _ j (plus_right_mono_weak _).1 hj).1 _ hp
  · let sqC := Functor.PullbackObjObj.ofHasPullback Gc j p
    rw [lift_cot_iff i j p sqC]
    refine hi _ (fun _ _ g hg => ?_)
    obtain ⟨q⟩ := hg
    rw [arrI_eq, ← lift_cot_iff _ j p sqC]
    exact (pp_free q.1 _ j (plus_right_mono_weak _).1 hj).2 (Or.inr hw) _ hp

/-- **`i □ j` is a trivial cofibration if `i` is.** -/
theorem pp_trivCof {A A' : SymmetricSpectrum} (i : A ⟶ A') (hi : genJ0.rlp.llp i)
    {K L : PointedSSet.{0}} (j : K ⟶ L) (hj : Mono j.right) : genJ0.rlp.llp (ppSq i j).ι := by
  intro X Y p hp
  let sqC := Functor.PullbackObjObj.ofHasPullback Gc j p
  rw [lift_cot_iff i j p sqC]
  refine hi _ (fun _ _ g hg => ?_)
  obtain ⟨q⟩ := hg
  rw [arrJ0_eq, ← lift_cot_iff _ j p sqC]
  have hm := plus_right_mono_weak (SSet.horn.{0} (q.2.1 + 1) q.2.2).ι
  exact (pp_free q.1 _ j hm.1 hj).2 (Or.inl (hm.2 (horn_mono_weak _ _))) _ hp

/-! ### SM7 -/

/-- **SM7 for the mapping objects.** -/
theorem sm7 {A A' X Y : SymmetricSpectrum} (i : A ⟶ A') (hi : genI.rlp.llp i) (p : X ⟶ Y)
    (hp : levelF p) (sqM : MapG.PullbackObjObj i p) :
    J.rlp sqM.π.right ∧ (genJ0.rlp.llp i → I.rlp sqM.π.right) ∧
      (levelW p → I.rlp sqM.π.right) := by
  refine ⟨fun _ _ h hh => ?_, fun hi' _ _ h hh => ?_, fun hw _ _ h hh => ?_⟩
  · simp only [J, iSup_iff] at hh
    obtain ⟨m, ⟨a⟩⟩ := hh
    rw [← plus_hasLiftingProperty_iff, ← lift_map_iff i _ p sqM]
    have hm := plus_right_mono_weak (SSet.horn.{0} (m + 1) a).ι
    exact (pp_cof i hi _ hm.1).2 (hm.2 (horn_mono_weak m a)) _ ((rlp_genJ0_iff p).2 hp)
  · obtain ⟨m⟩ := hh
    rw [← plus_hasLiftingProperty_iff, ← lift_map_iff i _ p sqM]
    have hm := plus_right_mono_weak (∂Δ[m]).ι
    exact pp_trivCof i hi' _ hm.1 _ ((rlp_genJ0_iff p).2 hp)
  · obtain ⟨m⟩ := hh
    rw [← plus_hasLiftingProperty_iff, ← lift_map_iff i _ p sqM]
    have hm := plus_right_mono_weak (∂Δ[m]).ι
    exact (pp_cof i hi _ hm.1).1 _ ((rlp_genI_iff p).2 ((levelF_levelW_iff p).1 ⟨hp, hw⟩))

end StableAdams.SectionedFibrationClassification.SymSp.ProjLevel
