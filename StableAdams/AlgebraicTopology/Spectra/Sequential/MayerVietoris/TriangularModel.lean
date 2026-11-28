module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.TriangularColimit.Naturality
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.SuspendedExcision
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Strict.TrivialCofibration
import StableAdams.Topology.Homotopy.Excision.SubspacePair
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.SuspendedExcisionNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The triangular (`PtSp`) model of the suspended level squares

The triangular diagram
uses the ordered reduced suspensions of `PtSp` (`(realPtSp E n).iter k`), the excision theorem
(`suspendedOneMonoRelativeExcision`) the pointed CW iterates `iterSusp k (realPtCW (E.E n))`. Both
are the same iterated quotient; `θ P k : (toSp P).iter k ≃ₜ iterSusp k P` is the identity on
nested coordinates (`θ_sm`), natural in based maps (`θ_natural`).

For a level square of spectra at level `n`, suspended `k` times, `eS` is the actual pair map
`Σᵏ|g'_n| : (Σᵏ|Bₙ|, Σᵏ|iₙ|(Σᵏ|Aₙ|)) → (Σᵏ|Dₙ|, Σᵏ|i'ₙ|(Σᵏ|Cₙ|))` in the `PtSp` model; it is
conjugate to `eReal` through the pair homeomorphisms `θ` (`eReal_comp_Θ`), hence has the same
excision range (`eS_range`). The images of `Σᵏ|Aₙ|`, `Σᵏ|Cₙ|` are embedded (`isEmbedding_αS`,
`isEmbedding_δS`, the latter since the pushout of a monomorphism is a monomorphism), giving the
group isomorphisms `φA`, `φC` from the triangular groups to the groups of the subspaces.
-/

open CategoryTheory Limits Set Topology
open scoped unitInterval Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision

open StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram
  StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit

/-! ### The two models of the iterated suspension -/

section Models

/-- A pointed CW complex as a pointed space. -/
def toSp (P : PtCW.{u}) : PtSp.{u} := ⟨P.X, P.x₀⟩

/-- The suspension of a based homeomorphism. -/
def suspHomeo {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (h : X ≃ₜ Y) (hb : h x₀ = y₀) : Susp x₀ ≃ₜ Susp y₀ where
  toFun := Susp.map ⟨h, h.continuous⟩ hb
  invFun := Susp.map ⟨h.symm, h.symm.continuous⟩ (by rw [← hb]; exact h.symm_apply_apply x₀)
  left_inv z := by
    obtain ⟨p, rfl⟩ := Susp.mk_surjective x₀ z
    change Susp.mk x₀ (show KSpace (I × X) from ((show I × X from p).1,
      h.symm (h (show I × X from p).2))) = _
    rw [h.symm_apply_apply]; rfl
  right_inv z := by
    obtain ⟨p, rfl⟩ := Susp.mk_surjective y₀ z
    change Susp.mk y₀ (show KSpace (I × Y) from ((show I × Y from p).1,
      h (h.symm (show I × Y from p).2))) = _
    rw [h.apply_symm_apply]; rfl
  continuous_toFun := (Susp.map _ _).continuous
  continuous_invFun := (Susp.map _ _).continuous

/-- **`θ P k : Σᵏ P (pointed spaces) ≃ₜ Σᵏ P (pointed CW complexes)`**, based. -/
def θ (P : PtCW.{u}) : (k : ℕ) →
    {h : ((toSp P).iter k).X ≃ₜ (iterSusp k P).X // h ((toSp P).iter k).base = (iterSusp k P).x₀}
  | 0 => ⟨Homeomorph.refl _, rfl⟩
  | k + 1 => ⟨suspHomeo (θ P k).1 (θ P k).2, Susp.map_pt ⟨(θ P k).1, (θ P k).1.continuous⟩ (θ P k).2⟩

theorem θ_sm (P : PtCW.{u}) (k : ℕ) (t : I) (x : ((toSp P).iter k).X) :
    (θ P (k + 1)).1 (sm _ t x) = sm _ t ((θ P k).1 x) := rfl

/-- A based map of pointed CW complexes as a based map of pointed spaces. -/
def toSpHom {P P' : PtCW.{u}} (g : P.Hom P') : (toSp P).Hom (toSp P') := ⟨g.f, g.map_pt⟩

/-- **Naturality of `θ`.** -/
theorem θ_natural {P P' : PtCW.{u}} (g : P.Hom P') :
    ∀ (k : ℕ) (x : ((toSp P).iter k).X),
      (θ P' k).1 (((toSpHom g).iter k).1 x) = (g.iterSusp k).f ((θ P k).1 x)
  | 0, _ => rfl
  | k + 1, x => by
    obtain ⟨p, rfl⟩ := Susp.mk_surjective _ x
    change sm _ (show I × _ from p).1 ((θ P' k).1 (((toSpHom g).iter k).1 (show I × _ from p).2)) =
      sm _ (show I × _ from p).1 ((g.iterSusp k).f ((θ P k).1 (show I × _ from p).2))
    rw [θ_natural g k]

theorem θ_symm_natural {P P' : PtCW.{u}} (g : P.Hom P') (k : ℕ) (y : (iterSusp k P).X) :
    ((toSpHom g).iter k).1 ((θ P k).1.symm y) = (θ P' k).1.symm ((g.iterSusp k).f y) := by
  rw [Homeomorph.eq_symm_apply, θ_natural, Homeomorph.apply_symm_apply]

end Models

/-! ### The level square of a square of spectra -/

section Level

variable {A B C D : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}} (fi : A ⟶ B) (fg : A ⟶ C) (fi' : C ⟶ D)
  (fg' : B ⟶ D)

/-- `gHom` is the realized based map. -/
theorem gHom_eq (f : A ⟶ B) (n : ℕ) : gHom f n = toSpHom (ReducedSuspensionCWStructure.Susp.realHom (f.f n)) := rfl

theorem level_w (hw : fi ≫ fg' = fg ≫ fi') (n : ℕ) : fi.f n ≫ fg'.f n = fg.f n ≫ fi'.f n :=
  congrArg (fun φ : A ⟶ D => φ.f n) hw

/-- The suspended level legs in the `PtSp` model. -/
abbrev αS (n k : ℕ) := (gHom fi n).iter k
/-- `Σᵏ|g_n|`. -/
abbrev γS (n k : ℕ) := (gHom fg n).iter k
/-- `Σᵏ|g'_n|`. -/
abbrev βS (n k : ℕ) := (gHom fg' n).iter k
/-- `Σᵏ|i'_n|`. -/
abbrev δS (n k : ℕ) := (gHom fi' n).iter k

/-- The basepoint of the image of a based map. -/
def ptR {P Q : PtSp.{u}} (g : P.Hom Q) : range g.1 := ⟨Q.base, Set.mem_range.2 ⟨P.base, g.2⟩⟩

/-- The basepoint of `(Σᵏ|Bₙ|, Σᵏ|iₙ|(Σᵏ|Aₙ|))`. -/
abbrev ptAS (n k : ℕ) : range (αS fi n k).1 := ptR (αS fi n k)

/-- The basepoint of `(Σᵏ|Dₙ|, Σᵏ|i'ₙ|(Σᵏ|Cₙ|))`. -/
abbrev ptCS (n k : ℕ) : range (δS fi' n k).1 := ptAS fi' n k

theorem iter_comm (hw : fi ≫ fg' = fg ≫ fi') (n k : ℕ) (a : ((realPtSp A n).iter k).X) :
    (βS fg' n k).1 ((αS fi n k).1 a) = (δS fi' n k).1 ((γS fg n k).1 a) := by
  have h0 : ∀ x, (gHom fg' n).1 ((gHom fi n).1 x) = (gHom fi' n).1 ((gHom fg n).1 x) :=
    realHom_comm (level_w fi fg fi' fg' hw n)
  exact iter_congr _ _ _ _ h0 k a

/-- **The actual pair map `eS = Σᵏ|g'_n|` of the `k`-suspended level square** (`PtSp` model). -/
def eS (hw : fi ≫ fg' = fg ≫ fi') (n k : ℕ) :
    BasedPairMap (range (αS fi n k).1) (range (δS fi' n k).1) (ptAS fi n k) (ptCS fi' n k) where
  toContinuousMap := (βS fg' n k).1
  mapsTo' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨(γS fg n k).1 a, (iter_comm fi fg fi' fg' hw n k a).symm⟩
  map_basepoint' := (βS fg' n k).2

/-- `θ` as a pair map `(Σᵏ|Bₙ|, Σᵏ|iₙ|) → (CW model)`. -/
def ΘB (n k : ℕ) : BasedPairMap (range (αS fi n k).1)
    (range ((ReducedSuspensionCWStructure.Susp.realHom (fi.f n)).iterSusp k).f) (ptAS fi n k)
    (ptA ((ReducedSuspensionCWStructure.Susp.realHom (fi.f n)).iterSusp k)) where
  toContinuousMap := ⟨(θ (realPtCW (B.E n)) k).1, (θ (realPtCW (B.E n)) k).1.continuous⟩
  mapsTo' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨(θ (realPtCW (A.E n)) k).1 a, (θ_natural (ReducedSuspensionCWStructure.Susp.realHom (fi.f n)) k a).symm⟩
  map_basepoint' := (θ (realPtCW (B.E n)) k).2

/-- Its inverse. -/
def ΘBinv (n k : ℕ) : BasedPairMap (range ((ReducedSuspensionCWStructure.Susp.realHom (fi.f n)).iterSusp k).f)
    (range (αS fi n k).1) (ptA ((ReducedSuspensionCWStructure.Susp.realHom (fi.f n)).iterSusp k)) (ptAS fi n k) where
  toContinuousMap := ⟨(θ (realPtCW (B.E n)) k).1.symm, (θ (realPtCW (B.E n)) k).1.symm.continuous⟩
  mapsTo' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨(θ (realPtCW (A.E n)) k).1.symm a, θ_symm_natural (ReducedSuspensionCWStructure.Susp.realHom (fi.f n)) k a⟩
  map_basepoint' :=
    (θ (realPtCW (B.E n)) k).1.symm_apply_eq.2 (θ (realPtCW (B.E n)) k).2.symm

theorem ΘB_bijective (n k m : ℕ) : Function.Bijective (RelHomotopyGroup.mapHom m (ΘB fi n k)) :=
  HighCellRelativeExcision.mapHom_bijective_of_inverse _ (ΘBinv fi n k)
    (BasedPairMap.ext (by ext x; exact (θ (realPtCW (B.E n)) k).1.symm_apply_apply x))
    (BasedPairMap.ext (by ext x; exact (θ (realPtCW (B.E n)) k).1.apply_symm_apply x)) m

/-- **`eS` is conjugate to the excision pair map `eReal`.** -/
theorem eReal_comp_Θ (h : ∀ n, IsPushout (fg.f n) (fi.f n) (fi'.f n) (fg'.f n))
    [hm : ∀ n, Mono (PtSSet.toSSet.map (fi.f n))] (hw : fi ≫ fg' = fg ≫ fi') (n k : ℕ) :
    (eReal (h n) k).comp (ΘB fi n k) = (ΘB fi' n k).comp (eS fi fg fi' fg' hw n k) := by
  apply BasedPairMap.ext; ext x
  exact (θ_natural (ReducedSuspensionCWStructure.Susp.realHom (fg'.f n)) k x).symm

/-- **The excision range of `eS`**: bijective on `π_j` for `3 ≤ j < 2k - 2`, surjective for
`j = 2k - 2`, `k ≥ 3`. -/
theorem eS_range (h : ∀ n, IsPushout (fg.f n) (fi.f n) (fi'.f n) (fg'.f n))
    [hm : ∀ n, Mono (PtSSet.toSSet.map (fi.f n))] (hw : fi ≫ fg' = fg ≫ fi') (n k : ℕ)
    (hk : 3 ≤ k) :
    (∀ t : ℕ, t + 3 < 2 * k - 2 →
      Function.Bijective (RelHomotopyGroup.mapHom (t + 1) (eS fi fg fi' fg' hw n k))) ∧
    (∀ t : ℕ, t + 3 = 2 * k - 2 →
      Function.Surjective (RelHomotopyGroup.mapHom (t + 1) (eS fi fg fi' fg' hw n k))) := by
  obtain ⟨-, E1, E2⟩ := suspendedOneMonoRelativeExcision (h n) k hk
  have hc : ∀ t, ⇑(RelHomotopyGroup.mapHom (t + 1) (ΘB fi' n k)) ∘
      ⇑(RelHomotopyGroup.mapHom (t + 1) (eS fi fg fi' fg' hw n k)) =
      ⇑(RelHomotopyGroup.mapHom (t + 1) (eReal (h n) k)) ∘
      ⇑(RelHomotopyGroup.mapHom (t + 1) (ΘB fi n k)) := by
    intro t
    rw [← MonoidHom.coe_comp, ← MonoidHom.coe_comp, RelHomotopyGroup.mapHom_comp,
      RelHomotopyGroup.mapHom_comp, eReal_comp_Θ fi fg fi' fg' h hw n k]
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [← Function.Bijective.of_comp_iff' (ΘB_bijective fi' n k (t + 1)), hc t]
    exact (E1 t ht).comp (ΘB_bijective fi n k (t + 1))
  · rw [← Function.Surjective.of_comp_iff' (ΘB_bijective fi' n k (t + 1)), hc t]
    exact (E2 t ht).comp (ΘB_bijective fi n k (t + 1)).2

/-! ### Embedded images and the transport isomorphisms -/

theorem isEmbedding_of_iter {P P' : PtCW.{u}} (g : P.Hom P') (k : ℕ)
    (hg : IsEmbedding (g.iterSusp k).f) : IsEmbedding ((toSpHom g).iter k).1 := by
  have : ((toSpHom g).iter k).1 = (θ P' k).1.symm ∘ (g.iterSusp k).f ∘ (θ P k).1 := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, ← θ_natural, Homeomorph.symm_apply_apply]
  rw [this]
  exact (θ P' k).1.symm.isEmbedding.comp (hg.comp (θ P k).1.isEmbedding)

theorem isEmbedding_αS [hm : ∀ n, Mono (PtSSet.toSSet.map (fi.f n))] (n k : ℕ) :
    IsEmbedding (αS fi n k).1 :=
  isEmbedding_of_iter (ReducedSuspensionCWStructure.Susp.realHom (fi.f n)) k
    (iterSusp_realMono (fi.f n) k).closedEmbedding.isEmbedding

theorem mono_level_pushout (h : ∀ n, IsPushout (fg.f n) (fi.f n) (fi'.f n) (fg'.f n))
    [hm : ∀ n, Mono (PtSSet.toSSet.map (fi.f n))] (n : ℕ) : Mono (PtSSet.toSSet.map (fi'.f n)) := by
  have h1 : Mono (fi.f n) := (DegreewiseHammockComparison.StrictDet.mono_toSSet_iff _).1 (hm n)
  have h2 : Mono (fi'.f n) := by
    rw [← (h n).inl_isoPushout_inv]
    infer_instance
  exact (DegreewiseHammockComparison.StrictDet.mono_toSSet_iff _).2 h2

theorem isEmbedding_δS (h : ∀ n, IsPushout (fg.f n) (fi.f n) (fi'.f n) (fg'.f n))
    [hm : ∀ n, Mono (PtSSet.toSSet.map (fi.f n))] (n k : ℕ) : IsEmbedding (δS fi' n k).1 :=
  haveI := mono_level_pushout fi fg fi' fg' h n
  isEmbedding_of_iter (ReducedSuspensionCWStructure.Susp.realHom (fi'.f n)) k
    (iterSusp_realMono (fi'.f n) k).closedEmbedding.isEmbedding

/-- The corestriction `X → g(X)` of a based map, as a based map. -/
def coRange {P Q : PtSp.{u}} (g : P.Hom Q) : C(P.X, range g.1) :=
  ⟨fun x => ⟨g.1 x, x, rfl⟩, g.1.continuous.subtype_mk _⟩

/-- Its inverse, for an embedding. -/
def coRangeInv {P Q : PtSp.{u}} (g : P.Hom Q) (hg : IsEmbedding g.1) : C(range g.1, P.X) :=
  ⟨hg.toHomeomorph.symm, hg.toHomeomorph.symm.continuous⟩

theorem coRangeInv_coRange {P Q : PtSp.{u}} (g : P.Hom Q) (hg : IsEmbedding g.1) (x : P.X) :
    coRangeInv g hg (coRange g x) = x := hg.toHomeomorph_symm_apply x

theorem coRange_coRangeInv {P Q : PtSp.{u}} (g : P.Hom Q) (hg : IsEmbedding g.1) (y : range g.1) :
    coRange g (coRangeInv g hg y) = y :=
  hg.toHomeomorph.apply_symm_apply y

theorem coRange_base {P Q : PtSp.{u}} (g : P.Hom Q) :
    coRange g P.base = ptR g := Subtype.ext g.2

theorem coRangeInv_base {P Q : PtSp.{u}} (g : P.Hom Q) (hg : IsEmbedding g.1) :
    coRangeInv g hg (ptR g) = P.base := by
  rw [← coRange_base, coRangeInv_coRange]

/-- **The transport isomorphism** `π_r(X) ≅ π_r(g(X))` for an embedding `g`. -/
def φIso {P Q : PtSp.{u}} (g : P.Hom Q) (hg : IsEmbedding g.1) (r : ℕ) :
    π_ (r + 1) P.X P.base ≃* π_ (r + 1) (range g.1) (ptR g) :=
  MulEquiv.ofBijective (HomotopyGroup.mapHom (N := Fin (r + 1)) (coRange g) (coRange_base g)) (by
    refine Function.bijective_iff_has_inverse.2
      ⟨HomotopyGroup.mapHom (N := Fin (r + 1)) (coRangeInv g hg) (coRangeInv_base g hg),
        fun x => ?_, fun y => ?_⟩
    · rw [HomotopyGroup.mapHom_apply, HomotopyGroup.mapHom_apply]
      exact HomotopyGroup.map_map_of_comp_eq_id (coRangeInv g hg) (coRange g) _ _
        (ContinuousMap.ext fun x => coRangeInv_coRange g hg x) x
    · rw [HomotopyGroup.mapHom_apply, HomotopyGroup.mapHom_apply]
      exact HomotopyGroup.map_map_of_comp_eq_id (coRange g) (coRangeInv g hg) _ _
        (ContinuousMap.ext fun y => coRange_coRangeInv g hg y) y)

theorem φIso_apply {P Q : PtSp.{u}} (g : P.Hom Q) (hg : IsEmbedding g.1) (r : ℕ)
    (x : π_ (r + 1) P.X P.base) :
    φIso g hg r x = HomotopyGroup.mapHom (coRange g) (coRange_base g) x := rfl

end Level

end StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision
