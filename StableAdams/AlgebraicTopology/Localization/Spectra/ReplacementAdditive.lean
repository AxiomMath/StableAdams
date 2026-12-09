module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.Finite
public import Mathlib.Algebra.Order.PUnit
public import StableAdams.AlgebraicTopology.KTheory.Connective.Rank
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalence
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjoint
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.Cofibrant
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.ZeroSpectrum
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.Binary
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.Factorization
public import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.LevelUniverseZero
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.PositiveStableHomotopy
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.PiZero
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.StableFibrationComparison
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfFibrant
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FibrantScalarInvertible
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.KenBrown
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.SimplicialLoopTowerIso
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.CircleInverse
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The functorial central (`p`-local) replacement is additive on homotopy groups

* `isZero_terminalSym`: the terminal symmetric spectrum is a zero object (`CofRed.isInitial_of_isTerminal`);
  zero morphisms of symmetric spectra are those through it, and `U` and `π_q` send them to zero (`piSeq_map_zero`);
* `Lo`, `Lm`, `jo`: the actual functorial central replacement `X ⟶ L X` from the functorial
  `(J_p.rlp.llp, J_p.rlp)` factorization of `X ⟶ ∗`; `jo_nat`, `Lm_id`, `Lm_comp`, `jo_mem`, `Lo_fib`;
* **`piSeq_eq_of_ext`**: two maps into a `J_p`-fibrant target agreeing after a `J_p`-trivial cofibration
  induce the same map on every `π_q(U -)` (central path object);
* **`WOmega_wedge`**: the wedge-to-product map `A ⨿ B ⟶ A ⨯ B` of symmetric spectra is a stable equivalence
  (`U` preserves binary coproducts and products; `bijective_stableHomotopyGroupMap_prod`,
  `bijective_stableHomotopyGroupMap_coprod`, `forgetSeq_isPushout`, `WOmega_of_piSeq`);
* **`bij_coprod`**: `π_q(U L(A ⨿ B)) ≅ π_q(U L A) × π_q(U L B)` along the collapse maps;
* the sequential functor `G_q = π_q ∘ U ∘ L ∘ V` (`Gq`, `Gm`, `Gm_comp`, `Gm_id`, `Gm_zero`), which inverts stable weak
  equivalences of strictly cofibrant spectra (**`Gm_iso_of_stable`**, Ken Brown `V_map_WOmega_of_stable`);
  **`coprod_strictCof`**: wedges of strictly cofibrant spectra are strictly cofibrant;
* `Hm c = ∇Γ(c)` for group maps (`Hm_comp`, `Hm_id`, `isZero_HPUnit`, `Hm_zero`), **`wq_stable`**:
  `HM ⨿ HN ⟶ H(M × N)` is a stable equivalence (`vertexClass_natural`, `vertexClass_add`);
* **`bij_G_pair`**: `G(H(ℤ × ℤ)) ≅ G(Hℤ) × G(Hℤ)` along the projections; **`Gm_add`**: `G(H(c + d)) = G(Hc) + G(Hd)`;
  **`Gm_nsmul`**: the Γ-level multiplication `μ_s = H(s • id)` acts as `s` on `G(Hℤ)`;
* **`V_mu_WJp`**: for `s > 0` prime to `p`, `V(H(s • id)) : V Hℤ ⟶ V Hℤ` is a `p`-local equivalence (`W_{J_p}`):
  `L V Hℤ` is `J_p`-fibrant, so `s` acts bijectively on its groups (`rlp_genJp_terminal_iff_smul`).
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma
  StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

/-! ### The zero object of symmetric spectra -/

theorem isZero_terminalSym : IsZero (⊤_ SymmetricSpectrum) := by
  have hI := CofRed.isInitial_of_isTerminal (terminalIsTerminal (C := SymmetricSpectrum))
  exact ⟨fun Y => ⟨{ default := hI.to Y, uniq := fun f => hI.hom_ext _ _ }⟩,
    fun Y => ⟨{ default := terminal.from Y, uniq := fun f => terminalIsTerminal.hom_ext _ _ }⟩⟩

instance : HasZeroObject SymmetricSpectrum := ⟨⟨_, isZero_terminalSym⟩⟩

instance symZeroMorphisms : HasZeroMorphisms SymmetricSpectrum := HasZeroObject.zeroMorphismsOfZeroObject

theorem forgetSeq_map_zero {X Y : SymmetricSpectrum} : forgetSeq.map (0 : X ⟶ Y) = 0 := by
  have hz : IsZero (forgetSeq.obj (⊤_ SymmetricSpectrum)) := isZero_forgetSeq_terminal terminalIsTerminal
  rw [show (0 : X ⟶ Y) = (0 : X ⟶ ⊤_ SymmetricSpectrum) ≫ (0 : ⊤_ SymmetricSpectrum ⟶ Y) from
    (comp_zero).symm, Functor.map_comp, hz.eq_zero_of_src (forgetSeq.map _), comp_zero]

theorem piSeq_map_zero {X Y : SymmetricSpectrum} (q : ℤ) : (piSeq q).map (0 : X ⟶ Y) = 0 := by
  change Spectrum.stableHomotopyGroupMap (forgetSeq.map (0 : X ⟶ Y)) q = 0
  rw [forgetSeq_map_zero]
  exact StableAdams.GammaSpaceHomotopyTheory.StableHomotopyFiniteProducts.stableHomotopyGroupMap_zero q

/-! ### The functorial central replacement -/

variable (p : ℕ) [Fact p.Prime]

/-- The functorial central factorization data. -/
abbrev FFc := functorialFactorizationData (Jp p).rlp.llp (Jp p).rlp

/-- `X ⟶ ∗` as an arrow. -/
abbrev tArr (X : SymmetricSpectrum) : Arrow SymmetricSpectrum := Arrow.mk (terminal.from X)

/-- The induced map of arrows. -/
abbrev tArrMap {X Y : SymmetricSpectrum} (f : X ⟶ Y) : tArr X ⟶ tArr Y :=
  Arrow.homMk f (𝟙 _) (terminalIsTerminal.hom_ext _ _)

/-- **The central replacement** `L X`. -/
abbrev Lo (X : SymmetricSpectrum) : SymmetricSpectrum := (FFc p).Z.obj (tArr X)

/-- `L f`. -/
abbrev Lm {X Y : SymmetricSpectrum} (f : X ⟶ Y) : Lo p X ⟶ Lo p Y := (FFc p).Z.map (tArrMap f)

/-- The unit `X ⟶ L X`. -/
abbrev jo (X : SymmetricSpectrum) : X ⟶ Lo p X := (FFc p).i.app (tArr X)

theorem jo_nat {X Y : SymmetricSpectrum} (f : X ⟶ Y) : jo p X ≫ Lm p f = f ≫ jo p Y :=
  ((FFc p).i.naturality (tArrMap f)).symm

theorem Lm_id (X : SymmetricSpectrum) : Lm p (𝟙 X) = 𝟙 _ := by
  have e : tArrMap (𝟙 X) = 𝟙 (tArr X) := by ext <;> simp
  change (FFc p).Z.map (tArrMap (𝟙 X)) = _
  rw [e]
  exact (FFc p).Z.map_id _

theorem Lm_comp {X Y Z : SymmetricSpectrum} (f : X ⟶ Y) (g : Y ⟶ Z) : Lm p (f ≫ g) = Lm p f ≫ Lm p g := by
  have e : tArrMap (f ≫ g) = tArrMap f ≫ tArrMap g := by ext <;> simp
  change (FFc p).Z.map (tArrMap (f ≫ g)) = _
  rw [e]
  exact (FFc p).Z.map_comp _ _

theorem jo_mem (X : SymmetricSpectrum) : (Jp p).rlp.llp (jo p X) := (FFc p).hi _

theorem jo_WJp (X : SymmetricSpectrum) : WJp p (jo p X) := (llp_rlp_genJp_le_cof_inf_WJp p _ (jo_mem p X)).2

theorem fib_of_comp {X Y : SymmetricSpectrum} (f : X ⟶ Y) (hf : (Jp p).rlp f)
    (hY : (Jp p).rlp (terminal.from Y)) : (Jp p).rlp (terminal.from X) := by
  have h := (Jp p).rlp.comp_mem _ _ hf hY
  rwa [Subsingleton.elim (f ≫ terminal.from Y) (terminal.from X)] at h

theorem Lo_fib (X : SymmetricSpectrum) : (Jp p).rlp (terminal.from (Lo p X)) := by
  have h := (FFc p).hp (tArr X)
  rwa [show (FFc p).p.app (tArr X) = terminal.from (Lo p X) from terminalIsTerminal.hom_ext _ _] at h

theorem prod_fib {X Y : SymmetricSpectrum} (hX : (Jp p).rlp (terminal.from X))
    (hY : (Jp p).rlp (terminal.from Y)) : (Jp p).rlp (terminal.from (X ⨯ Y)) :=
  fib_of_comp p prod.snd ((Jp p).rlp.of_isPullback (IsPullback.of_hasBinaryProduct' X Y) hX) hY

/-- Lifting into a `J_p`-fibrant target along a `J_p`-trivial cofibration. -/
theorem exists_ext {A B T : SymmetricSpectrum} (i : A ⟶ B) (hi : (Jp p).rlp.llp i)
    (hT : (Jp p).rlp (terminal.from T)) (g : A ⟶ T) : ∃ h : B ⟶ T, i ≫ h = g := by
  have := hi _ hT
  have sq : CommSq g i (terminal.from T) (terminal.from B) := ⟨terminalIsTerminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- **Extensions along a `J_p`-trivial cofibration agree on homotopy groups.** -/
theorem piSeq_eq_of_ext {A B T : SymmetricSpectrum} (i : A ⟶ B) (hi : (Jp p).rlp.llp i)
    (hT : (Jp p).rlp (terminal.from T)) (g g' : B ⟶ T) (h : i ≫ g = i ≫ g') (q : ℤ) :
    (piSeq q).map g = (piSeq q).map g' := by
  let F := (FFc p).factorizationData (prod.lift (𝟙 T) (𝟙 T))
  have hP : (Jp p).rlp (terminal.from F.Z) := fib_of_comp p F.p F.hp (prod_fib p hT hT)
  have hci : IsIso ((piSeq q).map F.i) :=
    (WJp_iff_piSeq_of_rlp_terminal p F.i hT hP).1 (llp_rlp_genJp_le_cof_inf_WJp p _ F.hi).2 q
  have := hi _ F.hp
  have sq : CommSq (i ≫ g ≫ F.i) i F.p (prod.lift g g') := ⟨by
    rw [Category.assoc, Category.assoc, F.fac]
    apply prod.hom_ext
    · simp
    · simp [h]⟩
  obtain ⟨H, hH⟩ : ∃ H : B ⟶ F.Z, H ≫ F.p = prod.lift g g' := ⟨sq.lift, sq.fac_right⟩
  have e0 : g = H ≫ F.p ≫ prod.fst := by rw [← Category.assoc, hH]; simp
  have e1 : g' = H ≫ F.p ≫ prod.snd := by rw [← Category.assoc, hH]; simp
  have c0 : F.i ≫ F.p ≫ prod.fst = 𝟙 T := by rw [← Category.assoc, F.fac]; simp
  have c1 : F.i ≫ F.p ≫ prod.snd = 𝟙 T := by rw [← Category.assoc, F.fac]; simp
  have hh : (piSeq q).map (F.p ≫ prod.fst) = (piSeq q).map (F.p ≫ prod.snd) := by
    rw [← cancel_epi ((piSeq q).map F.i), ← Functor.map_comp, ← Functor.map_comp, c0, c1]
  rw [e0, e1, Functor.map_comp, hh, ← Functor.map_comp]

/-! ### The coproduct form -/

/-- The bottom symmetric spectrum is a zero object. -/
theorem isZero_initialSym : IsZero (⊥_ SymmetricSpectrum) :=
  isZero_terminalSym.of_iso (initialIsInitial.uniqueUpToIso
    (CofRed.isInitial_of_isTerminal terminalIsTerminal))

/-- **`U` sends binary coproducts to binary coproducts.** -/
def forgetSeq_isColimit_coprod (A B : SymmetricSpectrum) :
    IsColimit (BinaryCofan.mk (forgetSeq.map (coprod.inl : A ⟶ A ⨿ B)) (forgetSeq.map coprod.inr)) := by
  have hP := forgetSeq_isPushout (IsPushout.of_hasBinaryCoproduct' A B)
  have hI : IsInitial (forgetSeq.obj (⊥_ SymmetricSpectrum)) :=
    (isZero_forgetSeq_terminal isZero_initialSym.isTerminal).isInitial
  exact isCoproductOfIsInitialIsPushout _ _ _ _ hI hP.isColimit

/-- **`U` sends binary products to binary products.** -/
def forgetSeq_isLimit_prod (A B : SymmetricSpectrum) :
    IsLimit (BinaryFan.mk (forgetSeq.map (prod.fst : A ⨯ B ⟶ A)) (forgetSeq.map prod.snd)) := by
  haveI := forgetSeqAdj.rightAdjoint_preservesLimits
  exact (isLimitMapConeBinaryFanEquiv forgetSeq _ _).1 (isLimitOfPreserves forgetSeq (prodIsProd A B))

theorem bij_of_section {α β γ δ : Type*} (f : β → γ) (s : α → β) (t : γ → δ) (hs : Function.Bijective s)
    (ht : Function.Bijective t) (h : Function.Bijective (t ∘ f ∘ s)) : Function.Bijective f :=
  (Function.Bijective.of_comp_iff _ hs).1 ((Function.Bijective.of_comp_iff' ht _).1 h)

/-- **The wedge-to-product comparison of symmetric spectra is a stable equivalence.** -/
theorem WOmega_wedge (A B : SymmetricSpectrum) :
    WOmega (coprod.desc (prod.lift (𝟙 A) (0 : A ⟶ B)) (prod.lift (0 : B ⟶ A) (𝟙 B))) := by
  refine WOmega_of_piSeq _ fun q => ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  let w := coprod.desc (prod.lift (𝟙 A) (0 : A ⟶ B)) (prod.lift (0 : B ⟶ A) (𝟙 B))
  have hC := StableAdams.GammaSpaceHomotopyTheory.StableHomotopyFiniteProducts.bijective_stableHomotopyGroupMap_coprod (forgetSeq_isColimit_coprod A B) q
  have hPr := StableAdams.GammaSpaceHomotopyTheory.StableHomotopyFiniteProducts.bijective_stableHomotopyGroupMap_prod (forgetSeq_isLimit_prod A B) q
  refine bij_of_section _ _ _ hC hPr ?_
  convert Function.bijective_id using 1
  funext ⟨a, b⟩
  have e1 : ∀ x, (piSeq q).map (prod.fst : A ⨯ B ⟶ A) ((piSeq q).map w x) = (piSeq q).map (w ≫ prod.fst) x :=
    fun x => by rw [Functor.map_comp]; rfl
  have e2 : ∀ x, (piSeq q).map (prod.snd : A ⨯ B ⟶ B) ((piSeq q).map w x) = (piSeq q).map (w ≫ prod.snd) x :=
    fun x => by rw [Functor.map_comp]; rfl
  change ((piSeq q).map prod.fst ((piSeq q).map w ((piSeq q).map coprod.inl a + (piSeq q).map coprod.inr b)),
    (piSeq q).map prod.snd ((piSeq q).map w ((piSeq q).map coprod.inl a + (piSeq q).map coprod.inr b))) = (a, b)
  rw [e1, e2]
  erw [map_add, map_add]
  have m11 : (coprod.inl : A ⟶ A ⨿ B) ≫ w ≫ prod.fst = 𝟙 A := by
    simp only [w, coprod.inl_desc_assoc, prod.lift_fst]
  have m21 : (coprod.inl : A ⟶ A ⨿ B) ≫ w ≫ prod.snd = 0 := by
    simp only [w, coprod.inl_desc_assoc, prod.lift_snd]
  have m12 : (coprod.inr : B ⟶ A ⨿ B) ≫ w ≫ prod.fst = 0 := by
    simp only [w, coprod.inr_desc_assoc, prod.lift_fst]
  have m22 : (coprod.inr : B ⟶ A ⨿ B) ≫ w ≫ prod.snd = 𝟙 B := by
    simp only [w, coprod.inr_desc_assoc, prod.lift_snd]
  have h11 : ∀ x, (piSeq q).map (w ≫ prod.fst) ((piSeq q).map (coprod.inl : A ⟶ A ⨿ B) x) = x := fun x => by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, m11, CategoryTheory.Functor.map_id]; rfl
  have h21 : ∀ x, (piSeq q).map (w ≫ prod.snd) ((piSeq q).map (coprod.inl : A ⟶ A ⨿ B) x) = 0 := fun x => by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, m21, piSeq_map_zero]; rfl
  have h12 : ∀ x, (piSeq q).map (w ≫ prod.fst) ((piSeq q).map (coprod.inr : B ⟶ A ⨿ B) x) = 0 := fun x => by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, m12, piSeq_map_zero]; rfl
  have h22 : ∀ x, (piSeq q).map (w ≫ prod.snd) ((piSeq q).map (coprod.inr : B ⟶ A ⨿ B) x) = x := fun x => by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, m22, CategoryTheory.Functor.map_id]; rfl
  erw [h11 a, h21 a, h12 b, h22 b]
  exact Prod.ext (add_zero _) (zero_add _)

variable (p : ℕ) [Fact p.Prime]

/-- **The coproduct form of the central replacement on homotopy groups.** -/
theorem bij_coprod (A B : SymmetricSpectrum) (q : ℤ) :
    Function.Bijective (fun x : (piSeq q).obj (Lo p (A ⨿ B)) =>
      ((piSeq q).map (Lm p (coprod.desc (𝟙 A) (0 : B ⟶ A))) x,
        (piSeq q).map (Lm p (coprod.desc (0 : A ⟶ B) (𝟙 B))) x)) := by
  let w := coprod.desc (prod.lift (𝟙 (Lo p A)) (0 : Lo p A ⟶ Lo p B)) (prod.lift (0 : Lo p B ⟶ Lo p A) (𝟙 (Lo p B)))
  let κ := coprod.map (jo p A) (jo p B) ≫ w
  have hmap : (Jp p).rlp.llp (coprod.map (jo p A) (jo p B)) :=
    (Jp p).rlp.llp.colimMap _ (fun j => by rcases j with ⟨⟨⟩⟩ <;> [exact jo_mem p A; exact jo_mem p B])
  have hκ : WJp p κ := (WJp p).comp_mem _ _ (llp_rlp_genJp_le_cof_inf_WJp p _ hmap).2
    (WOmega_le_WJp p _ (WOmega_wedge _ _))
  have hF := prod_fib p (Lo_fib p A) (Lo_fib p B)
  obtain ⟨ρ, hρ⟩ := exists_ext p (jo p (A ⨿ B)) (jo_mem p _) hF κ
  have hρW : WJp p ρ := (WJp p).of_precomp _ _ (jo_WJp p _) (by rw [hρ]; exact hκ)
  have hρI : IsIso ((piSeq q).map ρ) := (WJp_iff_piSeq_of_rlp_terminal p ρ (Lo_fib p _) hF).1 hρW q
  have hPr := StableAdams.GammaSpaceHomotopyTheory.StableHomotopyFiniteProducts.bijective_stableHomotopyGroupMap_prod (forgetSeq_isLimit_prod (Lo p A) (Lo p B)) q
  have e1 : (piSeq q).map (ρ ≫ prod.fst) = (piSeq q).map (Lm p (coprod.desc (𝟙 A) (0 : B ⟶ A))) := by
    refine piSeq_eq_of_ext p (jo p (A ⨿ B)) (jo_mem p _) (Lo_fib p A) _ _ ?_ q
    rw [← Category.assoc, hρ, jo_nat]
    apply coprod.hom_ext
    · simp only [κ, w, coprod.map_desc, coprod.inl_desc_assoc, coprod.inl_desc, Category.assoc, prod.lift_fst,
        Category.comp_id, Category.id_comp]
    · simp only [κ, w, coprod.map_desc, coprod.inr_desc_assoc, coprod.inr_desc, Category.assoc, prod.lift_fst,
        comp_zero, zero_comp]
  have e2 : (piSeq q).map (ρ ≫ prod.snd) = (piSeq q).map (Lm p (coprod.desc (0 : A ⟶ B) (𝟙 B))) := by
    refine piSeq_eq_of_ext p (jo p (A ⨿ B)) (jo_mem p _) (Lo_fib p B) _ _ ?_ q
    rw [← Category.assoc, hρ, jo_nat]
    apply coprod.hom_ext
    · simp only [κ, w, coprod.map_desc, coprod.inl_desc_assoc, coprod.inl_desc, Category.assoc, prod.lift_snd,
        comp_zero, zero_comp]
    · simp only [κ, w, coprod.map_desc, coprod.inr_desc_assoc, coprod.inr_desc, Category.assoc, prod.lift_snd,
        Category.comp_id, Category.id_comp]
  have key : (fun x : (piSeq q).obj (Lo p (A ⨿ B)) =>
      ((piSeq q).map (Lm p (coprod.desc (𝟙 A) (0 : B ⟶ A))) x,
        (piSeq q).map (Lm p (coprod.desc (0 : A ⟶ B) (𝟙 B))) x)) =
      (fun y => ((piSeq q).map (prod.fst : Lo p A ⨯ Lo p B ⟶ _) y, (piSeq q).map (prod.snd : Lo p A ⨯ Lo p B ⟶ _) y)) ∘
        (piSeq q).map ρ := by
    funext x
    rw [← e1, ← e2, Functor.map_comp, Functor.map_comp]
    rfl
  rw [key]
  exact hPr.comp ((ConcreteCategory.isIso_iff_bijective _).1 hρI)

theorem isZero_piSeq_Lo_top (q : ℤ) : IsZero ((piSeq q).obj (Lo p (⊤_ SymmetricSpectrum))) := by
  have hT : (Jp p).rlp (terminal.from (⊤_ SymmetricSpectrum)) := by
    rw [show terminal.from (⊤_ SymmetricSpectrum) = 𝟙 _ from terminalIsTerminal.hom_ext _ _]
    exact (Jp p).rlp.id_mem _
  have hI : IsIso ((piSeq q).map (jo p (⊤_ SymmetricSpectrum))) :=
    (WJp_iff_piSeq_of_rlp_terminal p _ hT (Lo_fib p _)).1 (jo_WJp p _) q
  have h0 : IsZero ((piSeq q).obj (⊤_ SymmetricSpectrum)) :=
    StableAdams.GammaSpaceHomotopyTheory.StableHomotopyFiniteProducts.isZero_stableHomotopyGroup_of_isZero (isZero_forgetSeq_terminal terminalIsTerminal) q
  exact h0.of_iso (asIso ((piSeq q).map (jo p (⊤_ SymmetricSpectrum)))).symm

theorem piSeq_Lm_zero {X Y : SymmetricSpectrum} (q : ℤ) : (piSeq q).map (Lm p (0 : X ⟶ Y)) = 0 := by
  rw [show (0 : X ⟶ Y) = (0 : X ⟶ ⊤_ SymmetricSpectrum) ≫ (0 : ⊤_ SymmetricSpectrum ⟶ Y) from (comp_zero).symm,
    Lm_comp, Functor.map_comp, (isZero_piSeq_Lo_top p q).eq_zero_of_src ((piSeq q).map (Lm p _)), comp_zero]

/-! ### The sequential functor `G = π_q ∘ U ∘ L ∘ V` -/

/-- `G_q(X) = π_q(U L V X)`. -/
abbrev Gq (q : ℤ) (X : Spectrum.{0}) := (piSeq q).obj (Lo p (forgetSeqLeft.obj X))

/-- `G_q(f)`. -/
abbrev Gm (q : ℤ) {X Y : Spectrum.{0}} (f : X ⟶ Y) : Gq p q X ⟶ Gq p q Y :=
  (piSeq q).map (Lm p (forgetSeqLeft.map f))

theorem Gm_comp (q : ℤ) {X Y Z : Spectrum.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Gm p q (f ≫ g) = Gm p q f ≫ Gm p q g := by
  rw [Gm, Functor.map_comp, Lm_comp, Functor.map_comp]

theorem Gm_id (q : ℤ) (X : Spectrum.{0}) : Gm p q (𝟙 X) = 𝟙 _ := by
  rw [Gm, CategoryTheory.Functor.map_id, Lm_id, CategoryTheory.Functor.map_id]

omit [Fact p.Prime] in
theorem V_map_zero {X Y : Spectrum.{0}} : forgetSeqLeft.map (0 : X ⟶ Y) = 0 := by
  haveI := forgetSeqAdj.leftAdjoint_preservesColimits
  have hI : IsInitial (forgetSeqLeft.obj Spectrum.zero) := Spectrum.isInitialZero.isInitialObj forgetSeqLeft
  have hz : IsZero (forgetSeqLeft.obj Spectrum.zero) := isZero_initialSym.of_iso (hI.uniqueUpToIso initialIsInitial)
  rw [StableAdams.GammaSpaceHomotopyTheory.StableHomotopyFiniteProducts.zero_eq_factor, Functor.map_comp, hz.eq_zero_of_src (forgetSeqLeft.map _), comp_zero]

theorem Gm_zero (q : ℤ) {X Y : Spectrum.{0}} : Gm p q (0 : X ⟶ Y) = 0 := by
  rw [Gm, V_map_zero, piSeq_Lm_zero]

/-- **`G` inverts stable weak equivalences of strictly cofibrant spectra.** -/
theorem Gm_iso_of_stable (q : ℤ) {X Y : Spectrum.{0}} (f : X ⟶ Y)
    (hX : Spectrum.IsStrictCofibration (initial.to X)) (hY : Spectrum.IsStrictCofibration (initial.to Y))
    (hf : Spectrum.IsStableWeakEquivalence f) : IsIso (Gm p q f) := by
  have hV : WJp p (forgetSeqLeft.map f) := WOmega_le_WJp p _ (V_map_WOmega_of_stable f hX hY hf)
  have hL : WJp p (Lm p (forgetSeqLeft.map f)) :=
    (WJp p).of_precomp _ _ (jo_WJp p _) (by rw [jo_nat]; exact (WJp p).comp_mem _ _ hV (jo_WJp p _))
  exact (WJp_iff_piSeq_of_rlp_terminal p _ (Lo_fib p _) (Lo_fib p _)).1 hL q

/-- **Wedges of strictly cofibrant sequential spectra are strictly cofibrant.** -/
theorem coprod_strictCof {X Y : Spectrum.{0}} (hX : Spectrum.IsStrictCofibration (initial.to X))
    (hY : Spectrum.IsStrictCofibration (initial.to Y)) : Spectrum.IsStrictCofibration (initial.to (X ⨿ Y)) := by
  letI := StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableModelCategory.{0}
  have hXc : (cofibrations StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) (initial.to X : (⊥_ Spectrum.{0} : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) ⟶ (X : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0})) := (StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableModelCategory_clauses.{0}.1 _).2 hX
  have hYc : (cofibrations StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) (initial.to Y : (⊥_ Spectrum.{0} : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) ⟶ (Y : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0})) := (StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableModelCategory_clauses.{0}.1 _).2 hY
  have hP : IsPushout (C := StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) (initial.to X : (⊥_ Spectrum.{0} : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) ⟶ (X : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}))
      (initial.to Y : (⊥_ Spectrum.{0} : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) ⟶ (Y : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}))
      (coprod.inl : X ⟶ X ⨿ Y) (coprod.inr : Y ⟶ X ⨿ Y) := IsPushout.of_hasBinaryCoproduct' X Y
  have hinl : (cofibrations StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) (coprod.inl : X ⟶ X ⨿ Y) :=
    (cofibrations StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}).of_isPushout hP hYc
  have h := (cofibrations StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}).comp_mem _ _ hXc hinl
  have h2 := (StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableModelCategory_clauses.{0}.1 _).1 h
  have e : (initial.to X ≫ (coprod.inl : X ⟶ X ⨿ Y) : ⊥_ Spectrum.{0} ⟶ X ⨿ Y) = initial.to (X ⨿ Y) :=
    initial.hom_ext _ _
  exact e ▸ h2

/-! ### Eilenberg–MacLane spectra of products -/

/-- `H(c)` for a group map `c`. -/
abbrev Hm {M N : Type} [AddCommGroup M] [AddCommGroup N] (c : M →+ N) :
    (gammaSpace M).nabla ⟶ (gammaSpace N).nabla :=
  GammaSpace.nablaMap (StableAdams.ConnectiveComplexKTheory.KGeom.gammaMonoidMap c)

omit [Fact p.Prime] in
theorem Hm_comp {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] (c : M →+ N) (d : N →+ P) :
    Hm c ≫ Hm d = Hm (d.comp c) := by
  change nablaFunctor.map _ ≫ nablaFunctor.map _ = nablaFunctor.map _
  rw [← Functor.map_comp, StableAdams.ConnectiveComplexKTheory.KGeom.gammaMonoidMap_comp]

omit [Fact p.Prime] in
theorem Hm_id (M : Type) [AddCommGroup M] : Hm (AddMonoidHom.id M) = 𝟙 _ := by
  change nablaFunctor.map _ = _
  rw [StableAdams.ConnectiveComplexKTheory.KGeom.gammaMonoidMap_id, CategoryTheory.Functor.map_id]
  rfl

omit [Fact p.Prime] in
/-- `H(PUnit)` is a zero spectrum. -/
theorem isZero_HPUnit : IsZero (gammaSpace PUnit.{1}).nabla := by
  have hT : IsTerminal (gammaSpace PUnit.{1}).nabla := by
    refine IsTerminal.ofUniqueHom (fun E => Spectrum.isTerminalZero.from E ≫ Spectrum.isInitialZero.to _)
      fun E f => Spectrum.hom_ext fun n => ?_
    refine NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun x => ?_))
    exact Subtype.ext (funext fun _ => rfl)
  exact Spectrum.isZero_zero.of_iso (hT.uniqueUpToIso Spectrum.isTerminalZero)

omit [Fact p.Prime] in
theorem Hm_zero {M N : Type} [AddCommGroup M] [AddCommGroup N] : Hm (0 : M →+ N) = 0 := by
  have e : (0 : M →+ N) = (0 : PUnit.{1} →+ N).comp (0 : M →+ PUnit.{1}) := by ext; rfl
  rw [e, ← Hm_comp, isZero_HPUnit.eq_zero_of_src (Hm _), comp_zero]

/-- The wedge comparison `HM ⨿ HN ⟶ H(M × N)`. -/
abbrev wq (M N : Type) [AddCommGroup M] [AddCommGroup N] :
    (gammaSpace M).nabla ⨿ (gammaSpace N).nabla ⟶ (gammaSpace (M × N)).nabla :=
  coprod.desc (Hm (AddMonoidHom.inl M N)) (Hm (AddMonoidHom.inr M N))

omit [Fact p.Prime] in
theorem bij_of_subsingleton₂ {α β : Type*} [Subsingleton α] [Subsingleton β] [Nonempty α] (f : α → β) :
    Function.Bijective f :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨Classical.arbitrary α, Subsingleton.elim _ _⟩⟩

omit [Fact p.Prime] in
/-- **`HM ⨿ HN ⟶ H(M × N)` is a stable weak equivalence.** -/
theorem wq_stable (M N : Type) [AddCommGroup M] [AddCommGroup N] : Spectrum.IsStableWeakEquivalence (wq M N) := by
  rw [RelativeCategoryHammocks.isStableWeakEquivalence_iff_bijective]
  intro q
  have hC := StableAdams.GammaSpaceHomotopyTheory.StableHomotopyFiniteProducts.bijective_stableHomotopyGroupMap_coprod
    (coprodIsCoprod (gammaSpace M).nabla (gammaSpace N).nabla) q
  have hsrc : ∀ (h1 : Subsingleton ((gammaSpace M).nabla.stableHomotopyGroup q))
      (h2 : Subsingleton ((gammaSpace N).nabla.stableHomotopyGroup q)),
      Subsingleton (((gammaSpace M).nabla ⨿ (gammaSpace N).nabla).stableHomotopyGroup q) := fun h1 h2 => by
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := hC.2 a
    obtain ⟨y, rfl⟩ := hC.2 b
    rw [Subsingleton.elim x y]
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · have h1 := AddCommGrpCat.isZero_iff_subsingleton.1
      (StableAdams.ConnectiveComplexKTheory.GammaConnectivity.isZero_stableHomotopyGroup_nabla (gammaSpace M) q hq)
    have h2 := AddCommGrpCat.isZero_iff_subsingleton.1
      (StableAdams.ConnectiveComplexKTheory.GammaConnectivity.isZero_stableHomotopyGroup_nabla (gammaSpace N) q hq)
    have h3 := AddCommGrpCat.isZero_iff_subsingleton.1
      (StableAdams.ConnectiveComplexKTheory.GammaConnectivity.isZero_stableHomotopyGroup_nabla (gammaSpace (M × N)) q hq)
    have := hsrc h1 h2
    exact bij_of_subsingleton₂ _
  · have hv : (fun mn : M × N => (Spectrum.stableHomotopyGroupMap (wq M N) 0)
        ((fun x : ToType ((gammaSpace M).nabla.stableHomotopyGroup 0) ×
          ToType ((gammaSpace N).nabla.stableHomotopyGroup 0) =>
          Spectrum.stableHomotopyGroupMap coprod.inl 0 x.1 + Spectrum.stableHomotopyGroupMap coprod.inr 0 x.2)
          (StableAdams.ConnectiveComplexKTheory.HZ.vertexClass M mn.1, StableAdams.ConnectiveComplexKTheory.HZ.vertexClass N mn.2))) =
        StableAdams.ConnectiveComplexKTheory.HZ.vertexClass (M × N) := by
      funext ⟨m, n⟩
      change Spectrum.stableHomotopyGroupMap (wq M N) 0 (Spectrum.stableHomotopyGroupMap coprod.inl 0 _ + Spectrum.stableHomotopyGroupMap coprod.inr 0 _) = _
      rw [map_add, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Spectrum.stableHomotopyGroupMap_comp,
        ← Spectrum.stableHomotopyGroupMap_comp, coprod.inl_desc, coprod.inr_desc,
        StableAdams.ConnectiveComplexKTheory.HZ.vertexClass_natural, StableAdams.ConnectiveComplexKTheory.HZ.vertexClass_natural,
        ← StableAdams.ConnectiveComplexKTheory.HZ.vertexClass_add]
      congr 1
      ext <;> simp
    have hb : Function.Bijective (fun mn : M × N => ((fun x : ToType ((gammaSpace M).nabla.stableHomotopyGroup 0) ×
          ToType ((gammaSpace N).nabla.stableHomotopyGroup 0) =>
          Spectrum.stableHomotopyGroupMap coprod.inl 0 x.1 + Spectrum.stableHomotopyGroupMap coprod.inr 0 x.2)
          (StableAdams.ConnectiveComplexKTheory.HZ.vertexClass M mn.1, StableAdams.ConnectiveComplexKTheory.HZ.vertexClass N mn.2))) :=
      hC.comp ((StableAdams.ConnectiveComplexKTheory.HZ.bijective_vertexClass M).prodMap (StableAdams.ConnectiveComplexKTheory.HZ.bijective_vertexClass N))
    have hvb := StableAdams.ConnectiveComplexKTheory.HZ.bijective_vertexClass (M × N)
    rw [← hv] at hvb
    exact (Function.Bijective.of_comp_iff _ hb).1 hvb
  · have h1 := AddCommGrpCat.isZero_iff_subsingleton.1
      (StableAdams.ConnectiveComplexKTheory.HZ.isZero_stableHomotopyGroup_gammaSpace_of_pos M q hq)
    have h2 := AddCommGrpCat.isZero_iff_subsingleton.1
      (StableAdams.ConnectiveComplexKTheory.HZ.isZero_stableHomotopyGroup_gammaSpace_of_pos N q hq)
    have h3 := AddCommGrpCat.isZero_iff_subsingleton.1
      (StableAdams.ConnectiveComplexKTheory.HZ.isZero_stableHomotopyGroup_gammaSpace_of_pos (M × N) q hq)
    have := hsrc h1 h2
    exact bij_of_subsingleton₂ _

/-! ### Additivity of `G` on Eilenberg–MacLane maps, and the crux -/

/-- `Hℤ`. -/
abbrev HZs : Spectrum.{0} := (gammaSpace ℤ).nabla

/-- **`G(H(ℤ × ℤ)) ≅ G(Hℤ) × G(Hℤ)` along the projections.** -/
theorem bij_G_pair (q : ℤ) : Function.Bijective (fun z : Gq p q (gammaSpace (ℤ × ℤ)).nabla =>
    (Gm p q (Hm (AddMonoidHom.fst ℤ ℤ)) z, Gm p q (Hm (AddMonoidHom.snd ℤ ℤ)) z)) := by
  haveI := forgetSeqAdj.leftAdjoint_preservesColimits
  have hwq : IsIso (Gm p q (wq ℤ ℤ)) :=
    Gm_iso_of_stable p q _ (coprod_strictCof (nabla_strictCof _) (nabla_strictCof _)) (nabla_strictCof _)
      (wq_stable ℤ ℤ)
  let φ := coprodComparison forgetSeqLeft HZs HZs
  have hφ0 : IsIso φ := inferInstance
  have hφL : IsIso (Lm p φ) := ⟨⟨Lm p (inv φ), by rw [← Lm_comp, IsIso.hom_inv_id, Lm_id],
    by rw [← Lm_comp, IsIso.inv_hom_id, Lm_id]⟩⟩
  have hφ : IsIso ((piSeq q).map (Lm p φ)) := inferInstance
  have hcol := bij_coprod p (forgetSeqLeft.obj HZs) (forgetSeqLeft.obj HZs) q
  have efi : (AddMonoidHom.fst ℤ ℤ).comp (AddMonoidHom.inl ℤ ℤ) = AddMonoidHom.id ℤ := by ext; simp
  have efr : (AddMonoidHom.fst ℤ ℤ).comp (AddMonoidHom.inr ℤ ℤ) = 0 := by ext; simp
  have esi : (AddMonoidHom.snd ℤ ℤ).comp (AddMonoidHom.inl ℤ ℤ) = 0 := by ext; simp
  have esr : (AddMonoidHom.snd ℤ ℤ).comp (AddMonoidHom.inr ℤ ℤ) = AddMonoidHom.id ℤ := by ext; simp
  have k1 : φ ≫ forgetSeqLeft.map (wq ℤ ℤ ≫ Hm (AddMonoidHom.fst ℤ ℤ)) = coprod.desc (𝟙 _) 0 := by
    apply coprod.hom_ext
    · rw [← Category.assoc, coprodComparison_inl, ← Functor.map_comp, ← Category.assoc, coprod.inl_desc, Hm_comp,
        efi, Hm_id, CategoryTheory.Functor.map_id, coprod.inl_desc]
    · rw [← Category.assoc, coprodComparison_inr, ← Functor.map_comp, ← Category.assoc, coprod.inr_desc, Hm_comp,
        efr, Hm_zero, V_map_zero, coprod.inr_desc]
  have k2 : φ ≫ forgetSeqLeft.map (wq ℤ ℤ ≫ Hm (AddMonoidHom.snd ℤ ℤ)) = coprod.desc 0 (𝟙 _) := by
    apply coprod.hom_ext
    · rw [← Category.assoc, coprodComparison_inl, ← Functor.map_comp, ← Category.assoc, coprod.inl_desc, Hm_comp,
        esi, Hm_zero, V_map_zero, coprod.inl_desc]
    · rw [← Category.assoc, coprodComparison_inr, ← Functor.map_comp, ← Category.assoc, coprod.inr_desc, Hm_comp,
        esr, Hm_id, CategoryTheory.Functor.map_id, coprod.inr_desc]
  have hθ : Function.Bijective (fun y : (piSeq q).obj (Lo p (forgetSeqLeft.obj HZs ⨿ forgetSeqLeft.obj HZs)) =>
      Gm p q (wq ℤ ℤ) ((piSeq q).map (Lm p φ) y)) :=
    ((ConcreteCategory.isIso_iff_bijective _).1 hwq).comp ((ConcreteCategory.isIso_iff_bijective _).1 hφ)
  have hcomp : (fun z : Gq p q (gammaSpace (ℤ × ℤ)).nabla =>
      (Gm p q (Hm (AddMonoidHom.fst ℤ ℤ)) z, Gm p q (Hm (AddMonoidHom.snd ℤ ℤ)) z)) ∘
      (fun y => Gm p q (wq ℤ ℤ) ((piSeq q).map (Lm p φ) y)) =
      (fun x : (piSeq q).obj (Lo p (forgetSeqLeft.obj HZs ⨿ forgetSeqLeft.obj HZs)) =>
        ((piSeq q).map (Lm p (coprod.desc (𝟙 _) (0 : forgetSeqLeft.obj HZs ⟶ _))) x,
          (piSeq q).map (Lm p (coprod.desc (0 : forgetSeqLeft.obj HZs ⟶ _) (𝟙 _))) x)) := by
    funext y
    refine Prod.ext ?_ ?_
    · change ((piSeq q).map (Lm p φ) ≫ Gm p q (wq ℤ ℤ) ≫ Gm p q (Hm (AddMonoidHom.fst ℤ ℤ))) y = _
      rw [← Gm_comp, Gm, ← Functor.map_comp, ← Lm_comp, k1]
    · change ((piSeq q).map (Lm p φ) ≫ Gm p q (wq ℤ ℤ) ≫ Gm p q (Hm (AddMonoidHom.snd ℤ ℤ))) y = _
      rw [← Gm_comp, Gm, ← Functor.map_comp, ← Lm_comp, k2]
  have hb := hcol
  rw [← hcomp] at hb
  exact (Function.Bijective.of_comp_iff _ hθ).1 hb

theorem Gm_Hm_comp (q : ℤ) {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (g : M →+ N) (f : N →+ P) (y : Gq p q (gammaSpace M).nabla) :
    Gm p q (Hm f) (Gm p q (Hm g) y) = Gm p q (Hm (f.comp g)) y := by
  rw [← ConcreteCategory.comp_apply, ← Gm_comp, Hm_comp]

theorem Gm_Hm_zero (q : ℤ) {M N : Type} [AddCommGroup M] [AddCommGroup N] (y : Gq p q (gammaSpace M).nabla) :
    Gm p q (Hm (0 : M →+ N)) y = 0 := by
  rw [Hm_zero, Gm_zero]; rfl

theorem Gm_Hm_id (q : ℤ) {M : Type} [AddCommGroup M] (y : Gq p q (gammaSpace M).nabla) :
    Gm p q (Hm (AddMonoidHom.id M)) y = y := by
  rw [Hm_id, Gm_id]; rfl

theorem Gm_Hm_congr (q : ℤ) {M N : Type} [AddCommGroup M] [AddCommGroup N] {f g : M →+ N} (h : f = g)
    (y : Gq p q (gammaSpace M).nabla) : Gm p q (Hm f) y = Gm p q (Hm g) y := by rw [h]

/-- **`G` is additive on Eilenberg–MacLane maps.** -/
theorem Gm_add (q : ℤ) (c d : ℤ →+ ℤ) (x : Gq p q HZs) :
    Gm p q (Hm (c + d)) x = Gm p q (Hm c) x + Gm p q (Hm d) x := by
  have t1 : Gm p q (Hm (AddMonoidHom.fst ℤ ℤ)) (Gm p q (Hm (c.prod d)) x) = Gm p q (Hm c) x := by
    rw [Gm_Hm_comp]; exact Gm_Hm_congr p q (by ext; simp) x
  have t2 : Gm p q (Hm (AddMonoidHom.snd ℤ ℤ)) (Gm p q (Hm (c.prod d)) x) = Gm p q (Hm d) x := by
    rw [Gm_Hm_comp]; exact Gm_Hm_congr p q (by ext; simp) x
  have u11 : Gm p q (Hm (AddMonoidHom.fst ℤ ℤ)) (Gm p q (Hm (AddMonoidHom.inl ℤ ℤ)) (Gm p q (Hm c) x)) =
      Gm p q (Hm c) x := by rw [Gm_Hm_comp]; exact (Gm_Hm_congr p q (by ext; simp) _).trans (Gm_Hm_id p q _)
  have u12 : Gm p q (Hm (AddMonoidHom.fst ℤ ℤ)) (Gm p q (Hm (AddMonoidHom.inr ℤ ℤ)) (Gm p q (Hm d) x)) = 0 := by
    rw [Gm_Hm_comp]; exact (Gm_Hm_congr p q (by ext; simp) _).trans (Gm_Hm_zero p q _)
  have u21 : Gm p q (Hm (AddMonoidHom.snd ℤ ℤ)) (Gm p q (Hm (AddMonoidHom.inl ℤ ℤ)) (Gm p q (Hm c) x)) = 0 := by
    rw [Gm_Hm_comp]; exact (Gm_Hm_congr p q (by ext; simp) _).trans (Gm_Hm_zero p q _)
  have u22 : Gm p q (Hm (AddMonoidHom.snd ℤ ℤ)) (Gm p q (Hm (AddMonoidHom.inr ℤ ℤ)) (Gm p q (Hm d) x)) =
      Gm p q (Hm d) x := by rw [Gm_Hm_comp]; exact (Gm_Hm_congr p q (by ext; simp) _).trans (Gm_Hm_id p q _)
  have hz : Gm p q (Hm (c.prod d)) x = Gm p q (Hm (AddMonoidHom.inl ℤ ℤ)) (Gm p q (Hm c) x) +
      Gm p q (Hm (AddMonoidHom.inr ℤ ℤ)) (Gm p q (Hm d) x) := by
    refine (bij_G_pair p q).1 (Prod.ext ?_ ?_)
    · dsimp only
      rw [map_add, t1, u11, u12, add_zero]
    · dsimp only
      rw [map_add, t2, u21, u22, zero_add]
  let a := AddMonoidHom.coprod (AddMonoidHom.id ℤ) (AddMonoidHom.id ℤ)
  have v1 : Gm p q (Hm a) (Gm p q (Hm (AddMonoidHom.inl ℤ ℤ)) (Gm p q (Hm c) x)) = Gm p q (Hm c) x := by
    rw [Gm_Hm_comp]; exact (Gm_Hm_congr p q (by ext; simp [a]) _).trans (Gm_Hm_id p q _)
  have v2 : Gm p q (Hm a) (Gm p q (Hm (AddMonoidHom.inr ℤ ℤ)) (Gm p q (Hm d) x)) = Gm p q (Hm d) x := by
    rw [Gm_Hm_comp]; exact (Gm_Hm_congr p q (by ext; simp [a]) _).trans (Gm_Hm_id p q _)
  have w : Gm p q (Hm (c + d)) x = Gm p q (Hm a) (Gm p q (Hm (c.prod d)) x) := by
    rw [Gm_Hm_comp]; exact Gm_Hm_congr p q (by ext; simp [a]) x
  rw [w, hz, map_add, v1, v2]

/-- **The Γ-level multiplication by `s` acts as `s` on `G(Hℤ)`.** -/
theorem Gm_nsmul (q : ℤ) (s : ℕ) (x : Gq p q HZs) : Gm p q (Hm (s • AddMonoidHom.id ℤ)) x = s • x := by
  induction s with
  | zero => rw [zero_smul, Gm_Hm_zero, zero_smul]
  | succ s ih => rw [succ_nsmul, Gm_add, ih, Gm_Hm_id, succ_nsmul]

/-- **The crux: the Γ-level multiplication by a prime-to-`p` integer on `Hℤ` is a `p`-local equivalence.** -/
theorem V_mu_WJp (s : ℕ) (hs : 0 < s) (hsp : Nat.Coprime s p) :
    WJp p (forgetSeqLeft.map (Hm (s • AddMonoidHom.id ℤ))) := by
  have hfib := Lo_fib p (forgetSeqLeft.obj HZs)
  have hL : WJp p (Lm p (forgetSeqLeft.map (Hm (s • AddMonoidHom.id ℤ)))) := by
    refine (WJp_iff_piSeq_of_rlp_terminal p _ hfib hfib).2 fun q => ?_
    rw [ConcreteCategory.isIso_iff_bijective]
    have hsm := ((rlp_genJp_terminal_iff_smul p _).1 hfib).2 ⟨s, hs, hsp⟩ q
    have e : (fun x => Gm p q (Hm (s • AddMonoidHom.id ℤ)) x) = fun x => s • x := funext (Gm_nsmul p q s)
    change Function.Bijective (fun x => Gm p q (Hm (s • AddMonoidHom.id ℤ)) x)
    rw [e]
    exact hsm
  have h1 : WJp p (forgetSeqLeft.map (Hm (s • AddMonoidHom.id ℤ)) ≫ jo p _) := by
    rw [← jo_nat]; exact (WJp p).comp_mem _ _ (jo_WJp p _) hL
  exact (WJp p).of_postcomp _ _ (jo_WJp p _) h1

end StableAdams.AlgebraicPermutativeCategories.RankLocal
