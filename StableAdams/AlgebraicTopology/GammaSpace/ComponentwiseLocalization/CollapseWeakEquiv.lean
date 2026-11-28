module

public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.Collapse
public import StableAdams.AlgebraicTopology.SimplicialSet.SubcomplexCollapseUniverseZero
public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.WeakEquivalence
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Basic
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Coproduct
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankZeroFiber
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Normalization.QuotientWeakEquivalence
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.PreservesWeakEquivalences
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The collapse of the rank-zero fibre is a levelwise weak equivalence

Universe `0`, for a rank-graded Γ-space `r : A ⟶ Γ(M)` and any `L`:

* `Z0`, **`A0`** (the image of `L(∗)` in `L(fib r X 0)`, as a subcomplex), `isPt_zv_iff`;
* `famV`, **`fwIso X : locV(X) ≅ ∐_o famV o`**: the corrected level is the explicit coproduct of the RoofWordNormalization
  collapse `L(fib r X 0)/A0` and the localized nonzero-rank fibres;
* **`colV_sigma`**: through `fwIso` and the `locSigmaIso`, `colV` is the coproduct of `L(fib 0)/A0 ⟶ ∗` and
  identities;
* **`colV_levelWeak`**: `colV` is a levelwise weak equivalence as soon as every `L(fib r X 0)` and `L(∗)` are weakly
  contractible (RoofWordNormalization `coll_weak`; `L(∗) ≅ A0` by the split mono `L(ptIncl)`);
* for the actual `𝒫_p` on `KGeom`: **`kLocVToK_levelWeak_pU`** and **`kuLocVToK_stable_pU`**: `∇(kLocVToK)` is a stable
  weak equivalence `∇(locV rankHom 𝒫_p) ⟶ kuLoc 𝒫_p = E`, unconditionally (`weq_toPt_pU`, `contractible_fib_rankHom_zero`).
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj
  StableAdams.GammaSpaceHomotopyTheory.RoofWordNormalization.Collapse StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ArithmeticFractureSquare.ModP
  StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

variable {M : Type} [AddCommMonoid M] {A : GammaSpace.{0}} (r : A ⟶ gammaSpace M) (L : SSet.{0} ⥤ SSet.{0})
  (X : FinPt)

/-- The rank-zero fibre after `L`. -/
abbrev Z0 : SSet.{0} := L.obj (fib r X (zv X))

/-- The image of `L(∗)` in it. -/
abbrev A0 : (Z0 r L X).Subcomplex := SSet.Subcomplex.range (L.map (ptIncl r X (zv X) rfl))

lemma isPt_zv_iff {K : SimplexCategoryᵒᵖ} (τ : (Z0 r L X).obj K) :
    IsPt r L X (zv X) τ ↔ τ ∈ (A0 r L X).obj K :=
  ⟨fun ⟨_, y, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨rfl, y, hy⟩⟩

/-- The pieces of the corrected level. -/
def famV (o : Option (NZ (M := M) X)) : SSet.{0} :=
  match o with
  | Option.none => Coll (A0 r L X)
  | Option.some v => L.obj (fib r X v.1)

variable {r L X}

/-- Transport into the rank-zero fibre. -/
def castZ {v : Vec M X} (h : v = zv X) {K : SimplexCategoryᵒᵖ} (τ : (L.obj (fib r X v)).obj K) : (Z0 r L X).obj K := by
  subst h
  exact τ

variable (r L X)

open Classical in
/-- The raw forward map on a fibre simplex. -/
def fwRaw (v : Vec M X) {K : SimplexCategoryᵒᵖ} (τ : (L.obj (fib r X v)).obj K) :
    (SigmaSS (famV r L X)).obj K :=
  if h : v = zv X then ⟨none, (Quotient.mk _ (some (castZ h τ)) : (Coll (A0 r L X)).obj K)⟩
  else ⟨some ⟨v, h⟩, τ⟩

lemma fwRaw_of_eq {v : Vec M X} (h : v = zv X) {K : SimplexCategoryᵒᵖ} (τ : (L.obj (fib r X v)).obj K) :
    fwRaw r L X v τ = ⟨none, (Quotient.mk _ (some (castZ h τ)) : (Coll (A0 r L X)).obj K)⟩ :=
  dite_eq_left h

lemma fwRaw_of_ne {v : Vec M X} (h : v ≠ zv X) {K : SimplexCategoryᵒᵖ} (τ : (L.obj (fib r X v)).obj K) :
    fwRaw r L X v τ = ⟨some ⟨v, h⟩, τ⟩ :=
  dite_eq_right h

/-- The forward map on simplices. -/
def fwE {K : SimplexCategoryᵒᵖ} (e : EltV r L X K) : (SigmaSS (famV r L X)).obj K :=
  match e with
  | Option.none => ⟨none, (Quotient.mk _ none : (Coll (A0 r L X)).obj K)⟩
  | Option.some ⟨v, τ⟩ => fwRaw r L X v τ.1

lemma fwE_nrm (v : Vec M X) {K : SimplexCategoryᵒᵖ} (τ : (L.obj (fib r X v)).obj K) :
    fwE r L X (nrm r L X v τ) = fwRaw r L X v τ := by
  by_cases h : IsPt r L X v τ
  · have hv := h.1
    subst hv
    rw [nrm_of_pt r L h, fwRaw_of_eq r L X rfl]
    change (⟨none, (Quotient.mk _ none : (Coll (A0 r L X)).obj K)⟩ : (SigmaSS (famV r L X)).obj K) = _
    refine Sigma.ext rfl (heq_of_eq (Quotient.sound (Or.inr ⟨trivial, (isPt_zv_iff r L X τ).1 h⟩)))
  · rw [nrm_of_not r L h]
    rfl

lemma fwRaw_map (v : Vec M X) {K K' : SimplexCategoryᵒᵖ} (θ : K ⟶ K') (τ : (L.obj (fib r X v)).obj K) :
    fwRaw r L X v ((L.obj (fib r X v)).map θ τ) = (SigmaSS (famV r L X)).map θ (fwRaw r L X v τ) := by
  by_cases h : v = zv X
  · subst h
    rw [fwRaw_of_eq r L X rfl, fwRaw_of_eq r L X rfl]
    rfl
  · rw [fwRaw_of_ne r L X h, fwRaw_of_ne r L X h]
    rfl

/-- **The corrected level as an explicit coproduct.** -/
def fwHom : PtSSet.toSSet.obj ((locV r L).obj.obj X) ⟶ SigmaSS (famV r L X) where
  app K := TypeCat.ofHom (fwE r L X)
  naturality K K' θ := by
    refine ConcreteCategory.hom_ext _ _ fun e => ?_
    rcases e with _ | ⟨v, τ⟩
    · rfl
    · change fwE r L X (nrm r L X v ((L.obj (fib r X v)).map θ τ.1)) =
        (SigmaSS (famV r L X)).map θ (fwRaw r L X v τ.1)
      rw [fwE_nrm, fwRaw_map]

/-- The backward map on the collapsed piece. -/
def bwColl {K : SimplexCategoryᵒᵖ} (q : (Coll (A0 r L X)).obj K) : EltV r L X K :=
  Quotient.lift (fun x : Option ((Z0 r L X).obj K) => x.elim none fun z => nrm r L X (zv X) z)
    (by
      rintro x y (rfl | ⟨h1, h2⟩)
      · rfl
      · have hx : ∀ x : Option ((Z0 r L X).obj K), RoofWordNormalization.Collapse.inA (A0 r L X) K x →
            x.elim none (fun z => nrm r L X (zv X) z) = none := by
          rintro (_ | z) hz
          · rfl
          · exact nrm_of_pt r L ((isPt_zv_iff r L X z).2 hz)
        exact (hx x h1).trans (hx y h2).symm) q

/-- The backward map on simplices. -/
def bwE {K : SimplexCategoryᵒᵖ} (e : (SigmaSS (famV r L X)).obj K) : EltV r L X K :=
  match e with
  | ⟨Option.none, q⟩ => bwColl r L X q
  | ⟨Option.some v, τ⟩ => some ⟨v.1, ⟨τ, fun hp => v.2 hp.1⟩⟩

lemma bw_fw {K : SimplexCategoryᵒᵖ} (e : EltV r L X K) : bwE r L X (fwE r L X e) = e := by
  rcases e with _ | ⟨v, τ, hτ⟩
  · rfl
  · change bwE r L X (fwRaw r L X v τ) = _
    by_cases h : v = zv X
    · subst h
      rw [fwRaw_of_eq r L X rfl]
      exact nrm_of_not r L hτ
    · rw [fwRaw_of_ne r L X h]
      rfl

lemma fw_bw {K : SimplexCategoryᵒᵖ} (e : (SigmaSS (famV r L X)).obj K) : fwE r L X (bwE r L X e) = e := by
  rcases e with ⟨_ | v, τ⟩
  · change fwE r L X (bwColl r L X τ) = ⟨none, τ⟩
    induction τ using Quotient.inductionOn with
    | h x =>
      rcases x with _ | z
      · rfl
      · change fwE r L X (nrm r L X (zv X) z) = _
        rw [fwE_nrm, fwRaw_of_eq r L X rfl]
        rfl
  · exact fwRaw_of_ne r L X v.2 (K := K) τ

instance isIso_fwHom : IsIso (fwHom r L X) := by
  have : ∀ K, IsIso ((fwHom r L X).app K) := fun K =>
    (isIso_iff_bijective _).2 ⟨Function.LeftInverse.injective (g := bwE r L X) (bw_fw r L X),
      Function.RightInverse.surjective (g := bwE r L X) (fw_bw r L X)⟩
  exact NatIso.isIso_of_isIso_app _

/-- **`locV(X) ≅ (L(fib 0)/A0) ⊔ ∐_{v ≠ 0} L(fib v)`.** -/
def fwIso : PtSSet.toSSet.obj ((locV r L).obj.obj X) ≅ SigmaSS (famV r L X) := asIso (fwHom r L X)

/-- The pieces of `colV`. -/
def colFam (o : Option (NZ (M := M) X)) : famV r L X o ⟶ locFam r L X o :=
  match o with
  | Option.none => { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit, naturality := fun _ _ _ => rfl }
  | Option.some _ => 𝟙 _

/-- **`colV` is a coproduct of fibrewise maps.** -/
theorem colV_sigma :
    PtSSet.toSSet.map ((colV r L).hom.app X) ≫ (locSigmaIso r L X).hom =
      (fwIso r L X).hom ≫ sigmaMapSS (colFam r L X) := by
  ext K e
  rcases e with _ | ⟨v, τ⟩
  · rfl
  · change (locSigmaIso r L X).hom.app K (cnrm r L v τ.1) = (sigmaMapSS (colFam r L X)).app K (fwRaw r L X v τ.1)
    by_cases h : v = zv X
    · subst h
      rw [cnrm_of_eq r L _ rfl, fwRaw_of_eq r L X rfl]
      rfl
    · rw [cnrm_of_ne r L _ h, fwRaw_of_ne r L X h]
      rfl

variable {r L X}

lemma weak_toPt_of_iso {F G : SSet.{0}} (e : F ⟶ G) [IsIso e] (h : IsWeaklyContractible F) :
    IsWeaklyContractible G := by
  unfold IsWeaklyContractible at h ⊢
  have e' : e ≫ SSet.stdSimplex.isTerminalObj₀.from G = SSet.stdSimplex.isTerminalObj₀.from F :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← e'] at h
  exact SSetW.IsWeakEquivalence.of_comp_right (SSetW.isWeakEquivalence_of_isIso e) h

variable (r L X)

lemma mono_Lptincl : Mono (L.map (ptIncl r X (zv X) rfl)) := by
  let q : fib r X (zv X) ⟶ ptS := { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit, naturality := fun _ _ _ => rfl }
  have : ptIncl r X (zv X) rfl ≫ q = 𝟙 _ := rfl
  have : IsSplitMono (ptIncl r X (zv X) rfl) := ⟨⟨⟨q, this⟩⟩⟩
  infer_instance

lemma isIso_toRange : IsIso (SSet.Subcomplex.toRange (L.map (ptIncl r X (zv X) rfl))) := by
  have hm := mono_Lptincl r L X
  have : ∀ K, IsIso ((SSet.Subcomplex.toRange (L.map (ptIncl r X (zv X) rfl))).app K) := fun K => by
    refine (isIso_iff_bijective _).2 ⟨fun y y' h => ?_, fun ⟨z, y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩
    have hinj := (mono_iff_injective ((L.map (ptIncl r X (zv X) rfl)).app K)).1
      ((NatTrans.mono_iff_mono_app _).1 hm K)
    exact hinj (congrArg Subtype.val h)
  exact NatIso.isIso_of_isIso_app _

/-- **`L(fib 0)/A0` is weakly contractible.** -/
theorem coll_contractible (hZ : IsWeaklyContractible (Z0 r L X)) (hpt : IsWeaklyContractible (L.obj ptS)) :
    IsWeaklyContractible (Coll (A0 r L X)) := by
  have := isIso_toRange r L X
  have hA : IsWeaklyContractible (A0 r L X : SSet.{0}) :=
    weak_toPt_of_iso (SSet.Subcomplex.toRange (L.map (ptIncl r X (zv X) rfl))) hpt
  have hc := coll_weak (A0 r L X) hA
  unfold IsWeaklyContractible at hZ ⊢
  have e : coll (A0 r L X) ≫ SSet.stdSimplex.isTerminalObj₀.from (Coll (A0 r L X)) =
      SSet.stdSimplex.isTerminalObj₀.from (Z0 r L X) := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← e] at hZ
  exact SSetW.IsWeakEquivalence.of_comp_right hc hZ

/-- **The collapse of the rank-zero fibre is a levelwise weak equivalence.** -/
theorem colV_levelWeak (hZ : ∀ X, IsWeaklyContractible (Z0 r L X)) (hpt : IsWeaklyContractible (L.obj ptS))
    (X : FinPt) : SSetW.IsWeakEquivalence (PtSSet.toSSet.map ((colV r L).hom.app X)) := by
  refine weak_of_conj (fwIso r L X) (locSigmaIso r L X) (colV_sigma r L X) (weak_sigmaMapSS _ fun o => ?_)
  rcases o with _ | v
  · refine (weak_iff_contractible _ (fun _ => ⟨fun _ _ => rfl⟩) (fun _ => ⟨PUnit.unit⟩)).2 ?_
    exact coll_contractible r L X (hZ X) hpt
  · exact SSetW.isWeakEquivalence_of_isIso (𝟙 _)

/-! ### The actual `𝒫_p` -/

variable (p : ℕ) [Fact p.Prime]

theorem contractible_pU_ptS : IsWeaklyContractible ((pUFunctor p).obj ptS) := by
  have := isIso_toPt ptS (fun _ => ⟨fun _ _ => rfl⟩) (fun _ => ⟨PUnit.unit⟩)
  exact weq_toPt_pU p ptS PUnit.unit (SSetW.isWeakEquivalence_of_isIso _)

theorem contractible_pU_fib_zero (X : FinPt) : IsWeaklyContractible (Z0 rankHom (pUFunctor p) X) :=
  weq_toPt_pU p _ ⟨_, rk_point rankHom X _⟩ (contractible_fib_rankHom_zero X)

/-- **For `𝒫_p`, `kLocV ⟶ KLoc` is a levelwise weak equivalence.** -/
theorem kLocVToK_levelWeak_pU (X : FinPt) :
    SSetW.IsWeakEquivalence (PtSSet.toSSet.map ((kLocVToK (pUFunctor p)).hom.app X)) :=
  colV_levelWeak rankHom (pUFunctor p) (contractible_pU_fib_zero p) (contractible_pU_ptS p) X

/-- **`∇(locV rankHom 𝒫_p) ⟶ E = kuLoc 𝒫_p` is a stable weak equivalence**, compatible with rank and unit. -/
theorem kuLocVToK_stable_pU :
    Spectrum.IsStableWeakEquivalence (GammaSpace.nablaMap (kLocVToK (pUFunctor p))) :=
  StableAdams.SegalSpectrumWeakEquivalence.matrixRequestedType _ (kLocVToK_levelWeak_pU p)

end StableAdams.AlgebraicPermutativeCategories.RankLocal
