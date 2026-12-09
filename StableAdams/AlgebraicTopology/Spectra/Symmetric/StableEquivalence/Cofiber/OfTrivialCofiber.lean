module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopySequence
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.MapIntoOmegaSpectrum
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.WeakEquivalenceComparison
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.SourceOfCofiberEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.CircleFiber
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.MappingSpacePathFibration
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.Delooping
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A level monomorphism with stably trivial cofibre is a stable equivalence

Generic simplicial lemmas:

* `bijective_mapπ_of_fibre`: a Kan fibration whose fibre over `p e` has trivial homotopy at the base
  point is bijective on `π_{n+1}` at `e` (exactness `mapπ_p_eq_one_iff`,
  `connecting_eq_one_iff`).
* `bijective_mapπ_of_loopSquares`: given, for two "loop squares" `F ⟶ M ⟶ B ⟵ T` (pullbacks with `T` terminal,
  `M ⟶ B` a Kan fibration and `M` weakly contractible), maps of squares that are bijective on all
  positive `π` of the bases at the base point, the induced map of corners `F₁ ⟶ F₂` is bijective
  on `π_n` at **every** vertex (the connecting map at the vertex of the total space over it,
  `connecting_bijective` and its naturality `mapπ_fibreMap_connecting`).

Application:

* **`WOmega_of_cofiber_trivial`**: for a level monomorphism `i : P ⟶ E` with cofibre
  `c : T ⟶ C = E ⊔_P T` (`T` terminal), `c ∈ W_Ω ⇒ i ∈ W_Ω`. For an admissible `Z` with delooping
  `Ỹ`, `Map(i, Ỹ)` is a Kan fibration with contractible fibre `Map(C, Ỹ)` over the base point,
  hence bijective on positive `π` there; the loop squares `Map(X, [F₀S¹, Ỹ]) ⟶ Map(X, [F₀Δ[1], Ỹ])
  ⟶ Map(X, [F₀∂Δ[1], Ỹ])` move this to every vertex of `Map(i, [F₀S¹, Ỹ])`, and `Z ≃ [F₀S¹, Ỹ]`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory MonoidalClosed HomotopicalAlgebra

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.CotPath StableAdams.ConnectiveComplexKTheory.SymStab.Deloop

noncomputable section

section Generic

lemma bijective_mapπ_rfl {X Y : SSet.{0}} [KanComplex X] [KanComplex Y] (f : X ⟶ Y) {n : ℕ}
    {x : X _⦋0⦌} {y : Y _⦋0⦌} (h : f.app _ x = y)
    (hb : Function.Bijective (KanCx.mapπ (n := n) f (rfl : f.app _ x = f.app _ x))) :
    Function.Bijective (KanCx.mapπ (n := n) f h) := by
  subst h; exact hb

lemma mapπ_congr {X Y : SSet.{0}} [KanComplex X] [KanComplex Y] {f f' : X ⟶ Y} (e : f = f') {n : ℕ}
    {x : X _⦋0⦌} {y : Y _⦋0⦌} (h : f.app _ x = y) (h' : f'.app _ x = y) :
    KanCx.mapπ (n := n) f h = KanCx.mapπ f' h' := by
  subst e; rfl

/-- **Positive homotopy of a fibration with homotopically trivial fibre.** -/
theorem bijective_mapπ_of_fibre {E B : SSet.{0}} (p : E ⟶ B) [Fibration p] [KanComplex B]
    [KanComplex E] (e : E _⦋0⦌)
    (hF : ∀ n, Subsingleton (KanCx.π (fibre p (p.app _ e) : SSet.{0}) n (fibreBase p e))) (n : ℕ) :
    Function.Bijective (KanCx.mapπ (n := n + 1) p (rfl : p.app _ e = p.app _ e)) := by
  refine ⟨(injective_iff_map_eq_one (KanCx.mapπHom p (rfl : p.app _ e = p.app _ e) (n := n))).2
    fun z hz => ?_, fun b => ?_⟩
  · obtain ⟨y, rfl⟩ := (mapπ_p_eq_one_iff z).1 hz
    rw [(hF (n + 1)).elim y 1, KanCx.mapπ_one]
    rfl
  · exact (connecting_eq_one_iff b).1 ((hF n).elim _ _)

variable {F₁ M₁ B₁ T₁ F₂ M₂ B₂ T₂ : SSet.{0}}
  {fst₁ : F₁ ⟶ T₁} {snd₁ : F₁ ⟶ M₁} {f₁ : T₁ ⟶ B₁} {g₁ : M₁ ⟶ B₁}
  {fst₂ : F₂ ⟶ T₂} {snd₂ : F₂ ⟶ M₂} {f₂ : T₂ ⟶ B₂} {g₂ : M₂ ⟶ B₂}
  [Fibration g₁] [Fibration g₂] [KanComplex B₁] [KanComplex B₂] [KanComplex M₁] [KanComplex M₂]
  [KanComplex F₁] [KanComplex F₂]

/-- **Comparison of loop squares at every vertex.** -/
theorem bijective_mapπ_of_loopSquares (hpb₁ : IsPullback fst₁ snd₁ f₁ g₁)
    (hpb₂ : IsPullback fst₂ snd₂ f₂ g₂) (hT₁ : IsTerminal T₁) (hT₂ : IsTerminal T₂)
    (hM₁ : ∀ n e, Subsingleton (KanCx.π M₁ n e)) (hM₂ : ∀ n e, Subsingleton (KanCx.π M₂ n e))
    (fF : F₁ ⟶ F₂) (fM : M₁ ⟶ M₂) (fB : B₁ ⟶ B₂) (wF : fF ≫ snd₂ = snd₁ ≫ fM)
    (wM : fM ≫ g₂ = g₁ ≫ fB)
    (hfB : ∀ (n : ℕ) (τ : T₁ _⦋0⦌),
      Function.Bijective (KanCx.mapπ (n := n + 1) fB (rfl : fB.app _ (f₁.app _ τ) = _)))
    (n : ℕ) (v : F₁ _⦋0⦌) :
    Function.Bijective (KanCx.mapπ (n := n) fF (rfl : fF.app _ v = fF.app _ v)) := by
  let e := snd₁.app _ v
  have hτ : f₁.app _ (fst₁.app _ v) = g₁.app _ e :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hpb₁.w _) v)
  have hwv : snd₂.app _ (fF.app _ v) = fM.app _ e :=
    ConcreteCategory.congr_hom (NatTrans.congr_app wF _) v
  have hτ' : f₂.app _ (fst₂.app _ (fF.app _ v)) = g₂.app _ (fM.app _ e) := by
    rw [← hwv]; exact ConcreteCategory.congr_hom (NatTrans.congr_app hpb₂.w _) (fF.app _ v)
  let φ₁ := toFibre hpb₁ hT₁ e _ hτ
  let φ₂ := toFibre hpb₂ hT₂ (fM.app _ e) _ hτ'
  have := isIso_toFibre hpb₁ hT₁ e _ hτ
  have := isIso_toFibre hpb₂ hT₂ (fM.app _ e) _ hτ'
  let Φ := fibreMap g₁ e g₂ wM
  have l₁ : φ₁ ≫ (fibre g₁ (g₁.app _ e)).ι = snd₁ := liftFibre_ι _ _ _
  have l₂ : φ₂ ≫ (fibre g₂ (g₂.app _ (fM.app _ e))).ι = snd₂ := liftFibre_ι _ _ _
  have hφ₁ : φ₁.app _ v = fibreBase g₁ e := by
    apply Subtype.ext
    change (φ₁ ≫ (fibre g₁ (g₁.app _ e)).ι).app _ v = e
    rw [l₁]
  have hφ₂ : φ₂.app _ (fF.app _ v) = fibreBase g₂ (fM.app _ e) := by
    apply Subtype.ext
    change (φ₂ ≫ (fibre g₂ (g₂.app _ (fM.app _ e))).ι).app _ (fF.app _ v) = fM.app _ e
    rw [l₂]
    exact hwv
  have hsq : fF ≫ φ₂ = φ₁ ≫ Φ := by
    rw [← cancel_mono (fibre g₂ (g₂.app _ (fM.app _ e))).ι, Category.assoc, Category.assoc,
      fibreMap_ι, l₂, ← Category.assoc, l₁, wF]
  -- the fibre map is bijective
  have hc₁ := connecting_bijective (p := g₁) (e := e) (hM₁ · e) n
  have hc₂ := connecting_bijective (p := g₂) (e := fM.app _ e) (hM₂ · (fM.app _ e)) n
  have hB : Function.Bijective (KanCx.mapπ (n := n + 1) fB (base_eq e wM)) := by
    have h0 := hfB n (fst₁.app _ v)
    rw [hτ] at h0
    exact bijective_mapπ_rfl fB _ h0
  have hΦ : Function.Bijective (KanCx.mapπ (n := n) Φ (fibreMap_app_fibreBase wM)) := by
    refine ⟨fun a b hab => ?_, fun y => ?_⟩
    · obtain ⟨a', rfl⟩ := hc₁.2 a
      obtain ⟨b', rfl⟩ := hc₁.2 b
      rw [mapπ_fibreMap_connecting, mapπ_fibreMap_connecting] at hab
      rw [hB.1 (hc₂.1 hab)]
    · obtain ⟨x, rfl⟩ := hc₂.2 y
      obtain ⟨x', rfl⟩ := hB.2 x
      exact ⟨connecting g₁ e n x', mapπ_fibreMap_connecting wM x'⟩
  -- assemble
  have hcomp : ∀ a, KanCx.mapπ φ₂ hφ₂ (KanCx.mapπ (n := n) fF (rfl : fF.app _ v = _) a) =
      KanCx.mapπ Φ (fibreMap_app_fibreBase wM) (KanCx.mapπ φ₁ hφ₁ a) := by
    intro a
    rw [Milnor.mapπ_comp_apply fF φ₂ rfl hφ₂ hφ₂, Milnor.mapπ_comp_apply φ₁ Φ hφ₁
      (fibreMap_app_fibreBase wM) (by
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hφ₁]; exact fibreMap_app_fibreBase wM)]
    exact congrFun (mapπ_congr hsq _ _) a
  have h₁ := Milnor.bijective_mapπ_of_iso (n := n) (asIso φ₁) hφ₁
  have h₂ := Milnor.bijective_mapπ_of_iso (n := n) (asIso φ₂) hφ₂
  have hR : Function.Bijective (KanCx.mapπ φ₂ hφ₂ ∘ KanCx.mapπ (n := n) fF rfl) := by
    have : KanCx.mapπ φ₂ hφ₂ ∘ KanCx.mapπ (n := n) fF rfl =
        KanCx.mapπ Φ (fibreMap_app_fibreBase wM) ∘ KanCx.mapπ φ₁ hφ₁ := funext hcomp
    rw [this]; exact hΦ.comp h₁
  exact (Function.Bijective.of_comp_iff' h₂ _).1 hR

end Generic

/-- A weak equivalence to a terminal Kan complex has trivial homotopy at every vertex. -/
theorem subsingleton_π_of_weak_terminal {X Y : SSet.{0}} [KanComplex X] [KanComplex Y] (f : X ⟶ Y)
    (hY : IsTerminal Y) (hf : SSetW.IsWeakEquivalence f) (n : ℕ) (v : X _⦋0⦌) :
    Subsingleton (KanCx.π X n v) := by
  have hkw := (SimplicialModelFunctionComplex.riouW_iff_kanW _).1 ((SimplicialModelFunctionComplex.riouW_iff_isWeakEquivalence _).2 hf)
  have hrlp : I.rlp (stdSimplex.isTerminalObj₀.from Y) := by
    have := isIso_of_isTerminal hY stdSimplex.isTerminalObj₀ (stdSimplex.isTerminalObj₀.from Y)
    exact MorphismProperty.rlp_of_isIso _ _
  cases n with
  | zero =>
    have hs : Subsingleton X.π₀ :=
      ⟨fun a b => hkw.1.1 ((Milnor.subsingleton_π₀_of_rlp_I hrlp).elim _ _)⟩
    exact (Milnor.π0Equiv v).subsingleton
  | succ n =>
    exact ⟨fun a b => (hkw.2 n v).1 ((Milnor.subsingleton_π_of_rlp_I hrlp (n + 1) _).elim _ _)⟩

/-- **Positive homotopy of `Map(i, W)` at the base point**, for a level monomorphism `i` with
stably trivial cofibre and admissible `W`. -/
theorem mapπ_bijective_of_cofiber_trivial {P E T C : SymmetricSpectrum} {i : P ⟶ E} {t : P ⟶ T}
    {j : E ⟶ C} {c : T ⟶ C} (hi : levelMono i) (h : IsPushout i t j c) (hT : IsTerminal T)
    (hc : WOmega c) (W : SymmetricSpectrum) (hW : IsInjectiveFibrant W) (hK : IsLevelKan W)
    (hΩ : IsOmegaSpectrum W) [KanComplex ((MapG.obj (op E)).obj W).right]
    [KanComplex ((MapG.obj (op P)).obj W).right] (n : ℕ) :
    Function.Bijective (KanCx.mapπ (n := n + 1) ((MapG.map i.op).app W).right
      (rfl : ((MapG.map i.op).app W).right.app _ (CofRed.bp _) = _)) := by
  have hpb := CofRed.isPullback_mapPre h W
  have := CofRed.fibration_mapPre i hi W hW
  have : KanComplex ((MapG.obj (op C)).obj W).right := (injLevel_mapping_complex_kan C W hW).2
  have : KanComplex ((MapG.obj (op T)).obj W).right := (injLevel_mapping_complex_kan T W hW).2
  let g := ((MapG.map i.op).app W).right
  let e := CofRed.bp ((MapG.obj (op E)).obj W)
  have hMT : IsTerminal ((MapG.obj (op T)).obj W).right :=
    mapU_initial_isTerminal (CofRed.isInitial_of_isTerminal hT) W
  have hτ : ((MapG.map t.op).app W).right.app _ (CofRed.bp _) = g.app _ e :=
    (CofRed.bp_map _).trans (CofRed.bp_map _).symm
  let φ := toFibre hpb hMT e _ hτ
  have := isIso_toFibre hpb hMT e _ hτ
  have hCc := subsingleton_π_of_weak_terminal ((MapG.map c.op).app W).right hMT (hc W hW hK hΩ)
  have hF : ∀ n, Subsingleton (KanCx.π (fibre g (g.app _ e) : SSet.{0}) n (fibreBase g e)) := by
    intro n
    let v := (inv φ).app _ (fibreBase g e)
    have hv : (asIso φ).hom.app _ v = fibreBase g e := by
      change (inv φ ≫ φ).app _ (fibreBase g e) = _
      rw [IsIso.inv_hom_id]; rfl
    have hb := Milnor.bijective_mapπ_of_iso (n := n) (asIso φ) hv
    have := hCc n v
    exact ⟨fun a b => by
      obtain ⟨a', rfl⟩ := hb.2 a
      obtain ⟨b', rfl⟩ := hb.2 b
      rw [Subsingleton.elim a' b']⟩
  exact bijective_mapπ_of_fibre g e hF n

/-- **A level monomorphism with stably trivial cofibre is a stable equivalence.** -/
theorem WOmega_of_cofiber_trivial {P E T C : SymmetricSpectrum} {i : P ⟶ E} {t : P ⟶ T}
    {j : E ⟶ C} {c : T ⟶ C} (hi : levelMono i) (h : IsPushout i t j c) (hT : IsTerminal T)
    (hc : WOmega c) : WOmega i := by
  intro Z hZ hK hΩ
  obtain ⟨D⟩ := nonempty_deloopData Z
  obtain ⟨hYi, hYk, hYΩ⟩ := deloopTarget_valid hK hΩ D
  obtain ⟨hBi, hBk, hBΩ⟩ := cotBd_valid hYi hYΩ
  have hSi : IsInjectiveFibrant ((Gc.obj (op PointedSSet.circle)).obj D.Yt) :=
    cot_isInjectiveFibrant _ hYi
  -- the loop squares for `E` and `P`
  have hpbE := isPullback_map_cot_circle E D.Yt
  have hpbP := isPullback_map_cot_circle P D.Yt
  have := fibration_map_cot E hYi
  have := fibration_map_cot P hYi
  have hcE := rlp_I_map_cot_interval E hYi
  have hcP := rlp_I_map_cot_interval P hYi
  have : KanComplex ((MapG.obj (op E)).obj ((Gc.obj (op PointedSSet.interval)).obj D.Yt)).right :=
    Milnor.kanComplex_of_rlp_I hcE
  have : KanComplex ((MapG.obj (op P)).obj ((Gc.obj (op PointedSSet.interval)).obj D.Yt)).right :=
    Milnor.kanComplex_of_rlp_I hcP
  have : KanComplex ((MapG.obj (op E)).obj ((Gc.obj (op bd)).obj D.Yt)).right :=
    (injLevel_mapping_complex_kan E _ hBi).2
  have : KanComplex ((MapG.obj (op P)).obj ((Gc.obj (op bd)).obj D.Yt)).right :=
    (injLevel_mapping_complex_kan P _ hBi).2
  have : KanComplex ((MapG.obj (op E)).obj ((Gc.obj (op PointedSSet.circle)).obj D.Yt)).right :=
    (injLevel_mapping_complex_kan E _ hSi).2
  have : KanComplex ((MapG.obj (op P)).obj ((Gc.obj (op PointedSSet.circle)).obj D.Yt)).right :=
    (injLevel_mapping_complex_kan P _ hSi).2
  have hTE := map_cotPt_terminal E D.Yt
  have hTP := map_cotPt_terminal P D.Yt
  have wF := congrArg Under.Hom.right
    ((MapG.map i.op).naturality (cot D.Yt PointedSSet.circleQuotient)).symm
  have wM := congrArg Under.Hom.right ((MapG.map i.op).naturality (cot D.Yt bdι)).symm
  simp only [Under.comp_right] at wF wM
  have hfB : ∀ (n : ℕ) (τ : ((MapG.obj (op E)).obj ((Gc.obj (op ptS)).obj D.Yt)).right _⦋0⦌),
      Function.Bijective (KanCx.mapπ (n := n + 1)
        ((MapG.map i.op).app ((Gc.obj (op bd)).obj D.Yt)).right
        (rfl : _ = ((MapG.map i.op).app ((Gc.obj (op bd)).obj D.Yt)).right.app _
          (((MapG.obj (op E)).map (cot D.Yt bdc)).right.app _ τ))) := by
    intro n τ
    have hτ : ((MapG.obj (op E)).map (cot D.Yt bdc)).right.app _ τ = CofRed.bp _ := by
      rw [vertex_eq_of_isTerminal hTE τ (CofRed.bp _)]; exact CofRed.bp_map _
    rw [hτ]
    exact mapπ_bijective_of_cofiber_trivial hi h hT hc _ hBi hBk hBΩ n
  have hall := bijective_mapπ_of_loopSquares hpbE hpbP hTE hTP
    (fun n e => Milnor.subsingleton_π_of_rlp_I hcE n e)
    (fun n e => Milnor.subsingleton_π_of_rlp_I hcP n e) _ _ _ wF wM hfB
  have hkw : KanW ((MapG.map i.op).app ((Gc.obj (op PointedSSet.circle)).obj D.Yt)).right := by
    refine ⟨?_, fun n x => hall (n + 1) x⟩
    let v := CofRed.bp ((MapG.obj (op E)).obj ((Gc.obj (op PointedSSet.circle)).obj D.Yt))
    have h0 := hall 0 v
    have e1 : SSet.mapπ₀ ((MapG.map i.op).app ((Gc.obj (op PointedSSet.circle)).obj D.Yt)).right =
        Milnor.π0Equiv _ ∘ KanCx.mapπ (n := 0)
          ((MapG.map i.op).app ((Gc.obj (op PointedSSet.circle)).obj D.Yt)).right rfl ∘
          (Milnor.π0Equiv v).symm := by
      funext a
      simp only [Function.comp_apply]
      rw [Milnor.π0Equiv_naturality, Equiv.apply_symm_apply]
    rw [e1]
    exact (Milnor.π0Equiv _).bijective.comp (h0.comp (Milnor.π0Equiv v).symm.bijective)
  have hw : SSetW.IsWeakEquivalence
      ((MapG.map i.op).app ((Gc.obj (op PointedSSet.circle)).obj D.Yt)).right :=
    (SimplicialModelFunctionComplex.riouW_iff_isWeakEquivalence _).1 ((SimplicialModelFunctionComplex.riouW_iff_kanW _).2 hkw)
  -- transport along `Z ≃ [F₀S¹, Ỹ]`
  let δ : Z ⟶ (Gc.obj (op PointedSSet.circle)).obj D.Yt := deloopMap Z D
  have he : levelW δ := deloopMap_levelW hZ hK hΩ D
  have sq := congrArg Under.Hom.right ((MapG.map i.op).naturality δ)
  simp only [Under.comp_right] at sq
  have wE := injLevel_map_invariance_right E hZ hSi δ he
  have wP := injLevel_map_invariance_right P hZ hSi δ he
  have h2 := SSetW.IsWeakEquivalence.comp wE hw
  rw [sq] at h2
  show SSetW.IsWeakEquivalence ((MapG.map i.op).app Z).right
  exact SSetW.IsWeakEquivalence.of_comp_left wP h2

end

end StableAdams.ConnectiveComplexKTheory.SymStab
