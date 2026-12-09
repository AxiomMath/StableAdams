module

public import StableAdams.Topology.Category.CGWH.CompactTestPullback
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Equalizers
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Map
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.SequentialColimit
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Functor
import StableAdams.AlgebraicTopology.Spectra.Sequential.Limits
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `Q` preserves pullbacks

For a pullback square of sequential spectra, the square obtained by applying the replacement
`Q E_n = colim_i Sing Ωⁱ |E_{n+i}|` is again a pullback square of spectra
(`Spectrum.isPullback_qMapHom`). The steps:

* realization sends pullbacks of pointed simplicial sets to compact-test pullbacks
  (`isCTPullback_real`), via the realized pullback `|K ×_C M| ≃ₜ k(|K| × |M|) ∩ {|p| = |q|}`;
* iterated loops and `Sing` preserve them (`IsCTPullback.iterLoop`, `IsCTPullback.isPullback_sing`);
* sequential colimits of pointed simplicial sets preserve pullback squares;
* spectra pullbacks are detected levelwise.
-/

open CategoryTheory Limits Opposite Simplicial Topology MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

open PtSSet PtTop RealizationPiZero ProdSimplex Equalizers

/-! ### Pointwise description of pullbacks of pointed simplicial sets -/

instance forgetPt_preservesLimits : PreservesLimits forgetPt.{u} :=
  preservesLimits_of_natIso forgetPtIso.symm

lemma PtSSet.isPullback_pointwise {P A B C : PtSSet.{u}} {pa : P ⟶ A} {pb : P ⟶ B}
    {f : A ⟶ C} {g : B ⟶ C} (h : IsPullback pa pb f g) (K : SimplexCategoryᵒᵖ) :
    (∀ x y : P.obj K, (pa.app K).toFun x = (pa.app K).toFun y →
      (pb.app K).toFun x = (pb.app K).toFun y → x = y) ∧
    (∀ (a : A.obj K) (b : B.obj K), (f.app K).toFun a = (g.app K).toFun b →
      ∃ x : P.obj K, (pa.app K).toFun x = a ∧ (pb.app K).toFun x = b) := by
  have hT := (h.map ((evaluation _ _).obj K)).map forgetPt
  rw [Types.isPullback_iff] at hT
  exact ⟨fun x y h₁ h₂ => hT.2.1 x y ⟨h₁, h₂⟩, fun a b hab => hT.2.2 a b hab⟩

/-! ### Realization -/

/-- A pointed simplicial set as a based space. -/
noncomputable def realPtOf (X : PtSSet.{u}) : PtTop.{u} := ⟨|toSSet.obj X|, realBase X⟩

/-- The realized based map. -/
noncomputable def realHom {X Y : PtSSet.{u}} (φ : X ⟶ Y) : realPtOf X ⟶ realPtOf Y where
  f := (SSet.toTop.map (toSSet.map φ)).hom
  map_pt := Spectrum.realBase_naturality φ

lemma realHom_comp {X Y Z : PtSSet.{u}} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    realHom (φ ≫ ψ) = realHom φ ≫ realHom ψ := by
  apply PtTop.hom_ext
  change (SSet.toTop.map (toSSet.map (φ ≫ ψ))).hom = _
  rw [Functor.map_comp, Functor.map_comp]
  rfl

section Real

variable {P A B C : PtSSet.{u}} {pa : P ⟶ A} {pb : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C}
  (h : IsPullback pa pb f g)
include h

/-- The comparison `P → K ×_C M` with the pullback subcomplex. -/
def toPb : toSSet.obj P ⟶ (pbSub (toSSet.map f) (toSSet.map g) : SSet.{u}) where
  app K := TypeCat.ofHom fun x => ⟨((pa.app K).toFun x, (pb.app K).toFun x),
    congrArg (fun φ : P ⟶ C => (φ.app K).toFun x) h.w⟩
  naturality K L θ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact Prod.ext (congrArg (fun φ => φ.toFun x) (pa.naturality θ))
      (congrArg (fun φ => φ.toFun x) (pb.naturality θ))

instance isIso_toPb : IsIso (toPb h) := by
  have : ∀ K, IsIso ((toPb h).app K) := fun K => by
    rw [isIso_iff_bijective]
    obtain ⟨hinj, hsurj⟩ := PtSSet.isPullback_pointwise h K
    refine ⟨fun x y hxy => hinj x y (congrArg (fun z => z.1.1) hxy) (congrArg (fun z => z.1.2) hxy),
      fun z => ?_⟩
    obtain ⟨x, h₁, h₂⟩ := hsurj z.1.1 z.1.2 z.2
    exact ⟨x, Subtype.ext (Prod.ext h₁ h₂)⟩
  exact NatIso.isIso_of_isIso_app _

lemma toPb_fst : toPb h ≫ (pbSub (toSSet.map f) (toSSet.map g)).ι ≫
    CartesianMonoidalCategory.fst _ _ = toSSet.map pa := rfl

lemma toPb_snd : toPb h ≫ (pbSub (toSSet.map f) (toSSet.map g)).ι ≫
    CartesianMonoidalCategory.snd _ _ = toSSet.map pb := rfl

/-- **Realization sends pullbacks to compact-test pullbacks.** -/
theorem isCTPullback_real : IsCTPullback (realHom pa) (realHom pb) (realHom f) (realHom g) := by
  let e : |toSSet.obj P| ≃ₜ |(pbSub (toSSet.map f) (toSSet.map g) : SSet.{u})| :=
    TopCat.homeoOfIso (SSet.toTop.mapIso (asIso (toPb h)))
  let H := pullbackHomeo (toSSet.map f) (toSSet.map g)
  have hproj : ∀ z, ((H (e z)).1 : |toSSet.obj A| × |toSSet.obj B|) =
      (SSet.toTop.map (toSSet.map pa) z, SSet.toTop.map (toSSet.map pb) z) := by
    intro z
    rw [pullbackHomeo_apply]
    refine Prod.ext ?_ ?_
    · change (SSet.toTop.map (toPb h) ≫ SSet.toTop.map _) z = _
      rw [← Functor.map_comp, toPb_fst]
    · change (SSet.toTop.map (toPb h) ≫ SSet.toTop.map _) z = _
      rw [← Functor.map_comp, toPb_snd]
  refine ⟨?_, fun T _ _ _ k k' e₁ e₂ => ?_, fun T _ _ _ a b hab => ?_⟩
  · rw [← realHom_comp, ← realHom_comp, h.w]
  · ext t
    apply e.injective
    apply H.injective
    apply Subtype.ext
    have h₁ := congrArg (fun φ : C(T, |toSSet.obj A|) => φ t) e₁
    have h₂ := congrArg (fun φ : C(T, |toSSet.obj B|) => φ t) e₂
    change (H (e (k t))).1 = (H (e (k' t))).1
    exact (hproj _).trans ((Prod.ext h₁ h₂).trans (hproj _).symm)
  · let ab : T → KSpace (|toSSet.obj A| × |toSSet.obj B|) := fun t => (a t, b t)
    have hab' : Continuous ab :=
      continuous_toKSpace (Z := T) (Y := |toSSet.obj A| × |toSSet.obj B|)
        (fun t => (a t, b t)) (a.continuous.prodMk b.continuous)
    have hmem : ∀ t, SSet.toTop.map (toSSet.map f) (ab t : |toSSet.obj A| × |toSSet.obj B|).1 =
        SSet.toTop.map (toSSet.map g) (ab t : |toSSet.obj A| × |toSSet.obj B|).2 :=
      fun t => congrArg (fun φ : C(T, |toSSet.obj C|) => φ t) hab
    let k : C(T, |toSSet.obj P|) :=
      ⟨fun t => e.symm (H.symm ⟨ab t, hmem t⟩),
        e.symm.continuous.comp (H.symm.continuous.comp (hab'.subtype_mk _))⟩
    have hk : ∀ t, ((H (e (k t))).1 : |toSSet.obj A| × |toSSet.obj B|) = (a t, b t) := by
      intro t
      change ((H (e (e.symm (H.symm ⟨ab t, hmem t⟩)))).1 : _ × _) = _
      rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
      rfl
    refine ⟨k, ?_, ?_⟩
    · ext t
      exact congrArg Prod.fst ((hproj (k t)).symm.trans (hk t))
    · ext t
      exact congrArg Prod.snd ((hproj (k t)).symm.trans (hk t))

end Real

/-! ### Sequential colimits preserve pullback squares -/

section Colim

variable {X : ℕ ⥤ PtSSet.{u}} (K : SimplexCategoryᵒᵖ)

/-- The colimit injection at degree `K`. -/
noncomputable abbrev cι (X : ℕ ⥤ PtSSet.{u}) (i : ℕ) : (X.obj i).obj K → (colimit X).obj K :=
  ((colimit.ι X i).app K).toFun

/-- A transition map at degree `K`. -/
abbrev tr (X : ℕ ⥤ PtSSet.{u}) {i j : ℕ} (h : i ≤ j) : (X.obj i).obj K → (X.obj j).obj K :=
  ((X.map (homOfLE h)).app K).toFun

lemma cι_tr (X : ℕ ⥤ PtSSet.{u}) {i j : ℕ} (h : i ≤ j) (x : (X.obj i).obj K) :
    cι K X j (tr K X h x) = cι K X i x :=
  congrArg (fun φ : X.obj i ⟶ colimit X => (φ.app K).toFun x) (colimit.w X (homOfLE h))

lemma tr_tr (X : ℕ ⥤ PtSSet.{u}) {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) (x : (X.obj i).obj K) :
    tr K X h' (tr K X h x) = tr K X (h.trans h') x := by
  change ((X.map (homOfLE h) ≫ X.map (homOfLE h')).app K).toFun x = _
  rw [← Functor.map_comp]
  rfl

lemma cι_surj (X : ℕ ⥤ PtSSet.{u}) (z : (colimit X).obj K) : ∃ i x, cι K X i x = z := by
  have hd := isColimitOfPreserves forgetPt
    (isColimitOfPreserves ((evaluation _ _).obj K) (colimit.isColimit X))
  exact Types.jointly_surjective_of_isColimit hd z

lemma cι_eq (X : ℕ ⥤ PtSSet.{u}) {i : ℕ} (x y : (X.obj i).obj K) (hxy : cι K X i x = cι K X i y) :
    ∃ j, ∃ h : i ≤ j, tr K X h x = tr K X h y := by
  have hd := isColimitOfPreserves forgetPt
    (isColimitOfPreserves ((evaluation _ _).obj K) (colimit.isColimit X))
  obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hd x y).1 hxy
  refine ⟨j, leOfHom f, ?_⟩
  have e : homOfLE (leOfHom f) = f := Subsingleton.elim _ _
  change ((X.map (homOfLE (leOfHom f))).app K).toFun x = ((X.map (homOfLE (leOfHom f))).app K).toFun y
  rw [e]
  exact hf

lemma colimMap_cι {X Y : ℕ ⥤ PtSSet.{u}} (α : X ⟶ Y) (i : ℕ) (x : (X.obj i).obj K) :
    ((colimMap α).app K).toFun (cι K X i x) = cι K Y i (((α.app i).app K).toFun x) :=
  congrArg (fun φ : X.obj i ⟶ colimit Y => (φ.app K).toFun x) (ι_colimMap α i)

lemma tr_nat {X Y : ℕ ⥤ PtSSet.{u}} (α : X ⟶ Y) {i j : ℕ} (h : i ≤ j) (x : (X.obj i).obj K) :
    ((α.app j).app K).toFun (tr K X h x) = tr K Y h (((α.app i).app K).toFun x) :=
  congrArg (fun φ : X.obj i ⟶ Y.obj j => (φ.app K).toFun x) (α.naturality (homOfLE h))

variable {P A B C : ℕ ⥤ PtSSet.{u}} {α : P ⟶ A} {β : P ⟶ B} {γ : A ⟶ C} {δ : B ⟶ C}

lemma pb_inj_stage (h : ∀ i, IsPullback (α.app i) (β.app i) (γ.app i) (δ.app i)) {k : ℕ}
    (x₁ y₁ : (P.obj k).obj K)
    (h₁ : cι K A k (((α.app k).app K).toFun x₁) = cι K A k (((α.app k).app K).toFun y₁))
    (h₂ : cι K B k (((β.app k).app K).toFun x₁) = cι K B k (((β.app k).app K).toFun y₁)) :
    cι K P k x₁ = cι K P k y₁ := by
  obtain ⟨j₁, hj₁, e₁⟩ := cι_eq K A _ _ h₁
  obtain ⟨j₂, hj₂, e₂⟩ := cι_eq K B _ _ h₂
  have hm : k ≤ max j₁ j₂ := hj₁.trans (le_max_left _ _)
  have E₁ : tr K A hm (((α.app k).app K).toFun x₁) = tr K A hm (((α.app k).app K).toFun y₁) :=
    (tr_tr K A hj₁ (le_max_left j₁ j₂) _).symm.trans
      ((congrArg (tr K A (le_max_left j₁ j₂)) e₁).trans (tr_tr K A hj₁ (le_max_left j₁ j₂) _))
  have E₂ : tr K B hm (((β.app k).app K).toFun x₁) = tr K B hm (((β.app k).app K).toFun y₁) :=
    (tr_tr K B hj₂ (le_max_right j₁ j₂) _).symm.trans
      ((congrArg (tr K B (le_max_right j₁ j₂)) e₂).trans (tr_tr K B hj₂ (le_max_right j₁ j₂) _))
  have F₁ := (tr_nat K α hm x₁).trans (E₁.trans (tr_nat K α hm y₁).symm)
  have F₂ := (tr_nat K β hm x₁).trans (E₂.trans (tr_nat K β hm y₁).symm)
  have := (PtSSet.isPullback_pointwise (h _) K).1 _ _ F₁ F₂
  exact (cι_tr K P hm x₁).symm.trans ((congrArg (cι K P _) this).trans (cι_tr K P hm y₁))

/-- **Sequential colimits of pullback squares are pullback squares.** -/
theorem isPullback_colimMap (h : ∀ i, IsPullback (α.app i) (β.app i) (γ.app i) (δ.app i)) :
    IsPullback (colimMap α) (colimMap β) (colimMap γ) (colimMap δ) := by
  have hw : α ≫ γ = β ≫ δ := by
    apply NatTrans.ext
    funext i
    exact (h i).w
  refine PtSSet.isPullback_of_pointwise ?_ (fun K x y h₁ h₂ => ?_) (fun K a b hab => ?_)
  · change colim.map α ≫ colim.map γ = colim.map β ≫ colim.map δ
    rw [← Functor.map_comp, ← Functor.map_comp, hw]
  · obtain ⟨i, x', rfl⟩ := cι_surj K P x
    obtain ⟨i', y', rfl⟩ := cι_surj K P y
    have ex := cι_tr K P (le_max_left i i') x'
    have ey := cι_tr K P (le_max_right i i') y'
    have g₁ := (colimMap_cι K α _ _).symm.trans ((congrArg _ ex).trans (h₁.trans
      ((congrArg _ ey.symm).trans (colimMap_cι K α _ _))))
    have g₂ := (colimMap_cι K β _ _).symm.trans ((congrArg _ ex).trans (h₂.trans
      ((congrArg _ ey.symm).trans (colimMap_cι K β _ _))))
    exact ex.symm.trans ((pb_inj_stage K h _ _ g₁ g₂).trans ey)
  · obtain ⟨i, a', rfl⟩ := cι_surj K A a
    obtain ⟨i', b', rfl⟩ := cι_surj K B b
    have ea := cι_tr K A (le_max_left i i') a'
    have eb := cι_tr K B (le_max_right i i') b'
    have g := (colimMap_cι K γ _ _).symm.trans ((congrArg _ ea).trans (hab.trans
      ((congrArg _ eb.symm).trans (colimMap_cι K δ _ _))))
    obtain ⟨m, hm, e⟩ := cι_eq K C _ _ g
    have e' := (tr_nat K γ hm _).trans (e.trans (tr_nat K δ hm _).symm)
    obtain ⟨x, hx₁, hx₂⟩ := (PtSSet.isPullback_pointwise (h m) K).2 _ _ e'
    refine ⟨cι K P m x, ?_, ?_⟩
    · rw [colimMap_cι, hx₁, cι_tr]
      exact ea
    · rw [colimMap_cι, hx₂, cι_tr]
      exact eb

end Colim

/-! ### Spectra -/

namespace Spectrum

variable {P A B C : Spectrum.{u}} {pa : P ⟶ A} {pb : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C}

lemma isPullback_level (h : IsPullback pa pb f g) (n : ℕ) :
    IsPullback (pa.f n) (pb.f n) (f.f n) (g.f n) :=
  h.map (level n)

/-- Pullbacks of spectra are detected levelwise. -/
theorem isPullback_of_level (w : pa ≫ f = pb ≫ g)
    (h : ∀ n, IsPullback (pa.f n) (pb.f n) (f.f n) (g.f n)) : IsPullback pa pb f g := by
  have hw : ∀ (s : PullbackCone f g) n, s.fst.f n ≫ f.f n = s.snd.f n ≫ g.f n := fun s n =>
    congrArg (fun φ : s.pt ⟶ C => φ.f n) s.condition
  let lift : ∀ s : PullbackCone f g, s.pt ⟶ P := fun s =>
    { f := fun n => (h n).lift (s.fst.f n) (s.snd.f n) (hw s n)
      comm := fun n => by
        apply (h (n + 1)).hom_ext
        · rw [Category.assoc, IsPullback.lift_fst, Category.assoc, pa.comm, ← Category.assoc,
            smashMap_id_comp, IsPullback.lift_fst]
          exact s.fst.comm n
        · rw [Category.assoc, IsPullback.lift_snd, Category.assoc, pb.comm, ← Category.assoc,
            smashMap_id_comp, IsPullback.lift_snd]
          exact s.snd.comm n }
  refine IsPullback.of_isLimit (c := PullbackCone.mk pa pb w)
    (PullbackCone.IsLimit.mk w lift (fun s => ?_) (fun s => ?_) (fun s m h₁ h₂ => ?_))
  · apply Spectrum.hom_ext
    intro n
    exact (h n).lift_fst _ _ _
  · apply Spectrum.hom_ext
    intro n
    exact (h n).lift_snd _ _ _
  · apply Spectrum.hom_ext
    intro n
    apply (h n).hom_ext
    · rw [IsPullback.lift_fst]
      exact congrArg (fun φ : s.pt ⟶ A => φ.f n) h₁
    · rw [IsPullback.lift_snd]
      exact congrArg (fun φ : s.pt ⟶ B => φ.f n) h₂

/-- **`Q` preserves pullback squares of spectra.** -/
theorem isPullback_qMapHom (h : IsPullback pa pb f g) :
    IsPullback (qMapHom pa) (qMapHom pb) (qMapHom f) (qMapHom g) := by
  have hterm : ∀ n i, IsPullback (qTermMap pa n i) (qTermMap pb n i) (qTermMap f n i)
      (qTermMap g n i) := fun n i =>
    ((isCTPullback_real (isPullback_level h (n + i))).iterLoop i).isPullback_sing
  refine isPullback_of_level ?_ fun n => ?_
  · change qFunctor.map pa ≫ qFunctor.map f = qFunctor.map pb ≫ qFunctor.map g
    rw [← Functor.map_comp, ← Functor.map_comp, h.w]
  · exact isPullback_colimMap (α := qDiagramMap pa n) (β := qDiagramMap pb n)
      (γ := qDiagramMap f n) (δ := qDiagramMap g n) fun i => hterm n i

end Spectrum

end StableAdams.GammaSpaceHomotopyTheory
