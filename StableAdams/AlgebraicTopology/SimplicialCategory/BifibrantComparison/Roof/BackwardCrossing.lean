module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.ForwardCrossing
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.BackwardCrossingPrism
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.CotensorSquareCategory
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The backward crossing in `(𝓜_cf)_q`

For position data of the word
`(- + - -) τ` in `(𝓜_cf)_q` with the roof condition (`X ←p U →f V ←i A ←w B ⋯`), the functorial
factorization `w i = j p'` (trivial cofibration `j : B → T`, trivial fibration `p' : T → V`) and
the cotensor completion of `f` across `p'` (`SignedWordHammockDiagram.ParamSq.cotensorCompletion`: trivial fibration
`u : U' → U`, `g : U' → T` with `g p' = u f`) give backward crossing data (`mkBwd`), functorially
in the hammock. The new roof `X ←(u p) U' →g T ←j B ⋯` satisfies the roof condition
(`RP_f'Dat`).
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite Simplicial
  SimplicialCategory

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.RC

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord
  StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ParamSq StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.DT

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  (D : SimplicialModelData M) {q : ℕ} {X Y : McfS M}

section Bwd

variable {τ : SWord} {𝒞 : Type*} [Category 𝒞]
  (Dd : Dat (Wq' q) 𝒞 (cat (H4 false) τ) (toDeg q X) (toDeg q Y)) (hR : RP q X Y Dd)

/-- The trivial fibration `p : U → X`. -/
def p0 (A : 𝒞) : unDeg (Dd.ob A (tv false 1)) ⟶ unDeg (Dd.ob A (tv false 0)) :=
  exM (hR A (by show 0 < 4 + τ.n; omega) (by show 2 < 4 + τ.n; omega) (t_s0 false) (t_s2 false)).1

lemma p0_eq (A : 𝒞) :
    (degF (C := McfS M) q).map (p0 Dd hR A) = Dd.cb A (tp false 0) (t_s0 false) := exM_eq _

lemma p0_TF (A : 𝒞) : TFc M (p0 Dd hR A) := exM_P _

/-- The trivial cofibration `i : A → V`. -/
def ib (A : 𝒞) : unDeg (Dd.ob A (tv false 3)) ⟶ unDeg (Dd.ob A (tv false 2)) :=
  exM (hR A (by show 0 < 4 + τ.n; omega) (by show 2 < 4 + τ.n; omega) (t_s0 false) (t_s2 false)).2

lemma ib_eq (A : 𝒞) :
    (degF (C := McfS M) q).map (ib Dd hR A) = Dd.cb A (tp false 2) (t_s2 false) := exM_eq _

lemma ib_TC (A : 𝒞) : TCc M (ib Dd hR A) := exM_P _

/-- The weak map `w : B → A`. -/
def w0 (A : 𝒞) : unDeg (Dd.ob A (tv false 4)) ⟶ unDeg (Dd.ob A (tv false 3)) :=
  exM (Dd.hb A (tp false 3) (t_s3 false))

lemma w0_eq (A : 𝒞) :
    (degF (C := McfS M) q).map (w0 Dd A) = Dd.cb A (tp false 3) (t_s3 false) := exM_eq _

lemma w0_W (A : 𝒞) : Wc M (w0 Dd A) := exM_P _

/-- The factorization of `w i`. -/
abbrev fz (A : 𝒞) := D.factTrivCof.factorizationData (w0 Dd A ≫ ib Dd hR A).hom

lemma fz_p_trivFib (A : 𝒞) : trivialFibrations M (fz D Dd hR A).p := by
  have hw : weakEquivalences M ((fz D Dd hR A).i ≫ (fz D Dd hR A).p) := by
    rw [(fz D Dd hR A).fac]
    exact (weakEquivalences M).comp_mem _ _ (w0_W Dd A) (we_of_tc (ib_TC Dd hR A))
  exact (mem_trivialFibrations_iff _).2 ⟨(fibration_iff _).2 (fz D Dd hR A).hp,
    ⟨(weakEquivalences M).of_precomp _ _ (we_of_tc (fz D Dd hR A).hi) hw⟩⟩

omit [SimplicialCategory M] in
lemma cf_of_fact {B V Z : M} (i : B ⟶ Z) (p : Z ⟶ V) (hB : cfProperty M B) (hV : cfProperty M V)
    (hi : trivialCofibrations M i) (hp : fibrations M p) : cfProperty M Z := by
  have := hB.1
  have := hV.2
  have : Cofibration i := ((mem_trivialCofibrations_iff _).1 hi).1
  have : Fibration p := (fibration_iff _).2 hp
  exact ⟨isCofibrant_of_cofibration i, isFibrant_of_fibration p⟩

lemma fz_cf (A : 𝒞) : cfProperty M (fz D Dd hR A).Z :=
  cf_of_fact _ _ (oo_cf (Dd.ob A (tv false 4))) (oo_cf (Dd.ob A (tv false 2)))
    (fz D Dd hR A).hi (fz D Dd hR A).hp

/-- The middle object `T`, bifibrant. -/
def Tc (A : 𝒞) : McfS M :=
  (⟨(fz D Dd hR A).Z, fz_cf D Dd hR A⟩ : (cfProperty M).FullSubcategory)

/-- The cotensor input `(p', f)`. -/
def cin (A : 𝒞) : CotensorInput D Δ[q] where
  A := oo (Dd.ob A (tv false 1))
  B := oo (Dd.ob A (tv false 2))
  B' := (fz D Dd hR A).Z
  hA := oo_cf _
  hB := oo_cf _
  hB' := fz_cf D Dd hR A
  p := (fz D Dd hR A).p
  hp := fz_p_trivFib D Dd hR A
  f := toT D q (show (sHom (oo (Dd.ob A (tv false 1))) (oo (Dd.ob A (tv false 2)))).obj
    (op ⦋q⦌) from Dd.cf A (tp false 1) (t_s1 false))

/-- The completed object `U'`, bifibrant. -/
def U'c (A : 𝒞) : McfS M :=
  (⟨(cin D Dd hR A).A' D Δ[q], (cotensorCompletion (cin D Dd hR A)).1⟩ :
    (cfProperty M).FullSubcategory)

/-- The arrow map of the composites `w i`. -/
def amapB {A A' : 𝒞} (φ : A ⟶ A') :
    CategoryTheory.Arrow.mk (w0 Dd A ≫ ib Dd hR A).hom ⟶
      CategoryTheory.Arrow.mk (w0 Dd A' ≫ ib Dd hR A').hom :=
  Arrow.homMk' (vvD Dd φ (tv false 4)).hom (vvD Dd φ (tv false 2)).hom (by
    have h2 : (degF (C := McfS M) q).map ((w0 Dd A ≫ ib Dd hR A) ≫ vvD Dd φ (tv false 2)) =
        (degF (C := McfS M) q).map (vvD Dd φ (tv false 4) ≫ (w0 Dd A' ≫ ib Dd hR A')) := by
      simp only [Functor.map_comp, w0_eq, ib_eq, vvD_eq, Category.assoc]
      exact (congrArg (_ ≫ ·) (Dd.natb φ (tp false 2) (t_s2 false))).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (Dd.natb φ (tp false 3) (t_s3 false))).trans (Category.assoc _ _ _)))
    exact (congrArg InducedCategory.Hom.hom (degF_injective (C := McfS M) q h2)).symm)

/-- The induced map of middle objects. -/
abbrev zB {A A' : 𝒞} (φ : A ⟶ A') : (fz D Dd hR A).Z ⟶ (fz D Dd hR A').Z :=
  D.factTrivCof.mapZ (amapB Dd hR φ)

lemma zB_weak {A A' : 𝒞} (φ : A ⟶ A') : weakEquivalences M (zB D Dd hR φ) := by
  have h : (fz D Dd hR A).i ≫ zB D Dd hR φ = (vvD Dd φ (tv false 4)).hom ≫ (fz D Dd hR A').i :=
    D.factTrivCof.i_mapZ (amapB Dd hR φ)
  refine (weakEquivalences M).of_precomp _ _ (we_of_tc (fz D Dd hR A).hi) ?_
  rw [h]
  exact (weakEquivalences M).comp_mem _ _ (vvD_W Dd φ _) (we_of_tc (fz D Dd hR A').hi)

lemma zB_id (A : 𝒞) : zB D Dd hR (𝟙 A) = 𝟙 _ :=
  (congrArg D.factTrivCof.mapZ (by
    ext <;> simp [amapB, vvD_id] <;> rfl : amapB Dd hR (𝟙 A) = 𝟙 _)).trans
    (D.factTrivCof.mapZ_id _)

lemma zB_comp {A A' A'' : 𝒞} (φ : A ⟶ A') (ψ : A' ⟶ A'') :
    zB D Dd hR (φ ≫ ψ) = zB D Dd hR φ ≫ zB D Dd hR ψ :=
  (congrArg D.factTrivCof.mapZ (by
    ext <;> simp [amapB, vvD_comp] <;> rfl :
      amapB Dd hR (φ ≫ ψ) = amapB Dd hR φ ≫ amapB Dd hR ψ)).trans
    (D.factTrivCof.mapZ_comp _ _)

/-- The map of cotensor inputs. -/
def cinHom {A A' : 𝒞} (φ : A ⟶ A') : (cin D Dd hR A).Hom (cin D Dd hR A') where
  αA := (vvD Dd φ (tv false 1)).hom
  αB := (vvD Dd φ (tv false 2)).hom
  αB' := zB D Dd hR φ
  wA := vvD_W Dd φ _
  wB := vvD_W Dd φ _
  wB' := zB_weak D Dd hR φ
  sq_p := (D.factTrivCof.mapZ_p (amapB Dd hR φ)).symm
  sq_f := by
    have h := Dd.natf φ (tp false 1) (t_s1 false)
    rw [← vvD_eq Dd φ, ← vvD_eq Dd φ] at h
    apply ofT_injective D
    refine (ofT_comp D q _ _).trans ((?_ : _ = _).trans (ofT_tensMap_comp D q _ _).symm)
    exact (congrArg (· ≫ _) (ofT_toT D q _)).trans (h.trans (congrArg (_ ≫ ·) (ofT_toT D q _).symm))

lemma cinHom_id (A : 𝒞) : cinHom D Dd hR (𝟙 A) = CotensorInput.Hom.id _ :=
  StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.Compl.CotensorInput.Hom.ext'' (by simp [cinHom, vvD_id]; rfl)
    (by simp [cinHom, vvD_id]; rfl) (zB_id D Dd hR A)

lemma cinHom_comp {A A' A'' : 𝒞} (φ : A ⟶ A') (ψ : A' ⟶ A'') :
    cinHom D Dd hR (φ ≫ ψ) = (cinHom D Dd hR φ).comp (cinHom D Dd hR ψ) :=
  StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.Compl.CotensorInput.Hom.ext''
    (by simp [cinHom, vvD_comp, CotensorInput.Hom.comp]; rfl)
    (by simp [cinHom, vvD_comp, CotensorInput.Hom.comp]; rfl) (zB_comp D Dd hR φ ψ)

/-- `u : U' → U`. -/
def ucM (A : 𝒞) : U'c D Dd hR A ⟶ unDeg (Dd.ob A (tv false 1)) :=
  InducedCategory.homMk ((cin D Dd hR A).u D Δ[q])

/-- `j : B → T`. -/
def jB (A : 𝒞) : unDeg (Dd.ob A (tv false 4)) ⟶ Tc D Dd hR A :=
  InducedCategory.homMk (fz D Dd hR A).i

/-- `p' : T → V`. -/
def pB (A : 𝒞) : Tc D Dd hR A ⟶ unDeg (Dd.ob A (tv false 2)) :=
  InducedCategory.homMk (fz D Dd hR A).p

/-- The map of middle objects in `𝓜_cf`. -/
def tMap {A A' : 𝒞} (φ : A ⟶ A') : Tc D Dd hR A ⟶ Tc D Dd hR A' :=
  InducedCategory.homMk (zB D Dd hR φ)

/-- The map of completed objects in `𝓜_cf`. -/
def uMap {A A' : 𝒞} (φ : A ⟶ A') : U'c D Dd hR A ⟶ U'c D Dd hR A' :=
  InducedCategory.homMk (cotensorCompletionMap (cinHom D Dd hR φ))

lemma degF_sq {a b c d : McfS M} {f : a ⟶ b} {g : b ⟶ d} {f' : a ⟶ c} {g' : c ⟶ d}
    (e : f ≫ g = f' ≫ g') :
    (degF (C := McfS M) q).map f ≫ (degF (C := McfS M) q).map g =
      (degF (C := McfS M) q).map f' ≫ (degF (C := McfS M) q).map g' :=
  ((degF (C := McfS M) q).map_comp _ _).symm.trans ((congrArg _ e).trans
    ((degF (C := McfS M) q).map_comp _ _))

/-- **The backward crossing data** from the factorization and the cotensor completion. -/
def mkBwd : BwdData Dd where
  T A := toDeg q (Tc D Dd hR A)
  U' A := toDeg q (U'c D Dd hR A)
  p' A := (degF (C := McfS M) q).map (pB D Dd hR A)
  j A := (degF (C := McfS M) q).map (jB D Dd hR A)
  u A := (degF (C := McfS M) q).map (ucM D Dd hR A)
  g A := (show (sHom (cin D Dd hR A).A' (fz D Dd hR A).Z).obj (op ⦋q⦌) from
    ofT D q ((cin D Dd hR A).g D Δ[q]))
  hp' A := ⟨pB D Dd hR A, we_of_tf (fz_p_trivFib D Dd hR A), rfl⟩
  hj A := ⟨jB D Dd hR A, we_of_tc (fz D Dd hR A).hi, rfl⟩
  hu A := ⟨ucM D Dd hR A, we_of_tf (cotensorCompletion (cin D Dd hR A)).2.1, rfl⟩
  fac A := by
    rw [← w0_eq Dd A, ← ib_eq Dd hR A]
    exact degF_sq (InducedCategory.hom_ext (fz D Dd hR A).fac.symm)
  sqg A := (ofT_comp D q _ _).symm.trans ((congrArg (ofT D q)
    (cotensorCompletion (cin D Dd hR A)).2.2).trans ((ofT_tensMap_comp D q _ _).trans
      (congrArg (_ ≫ ·) (ofT_toT D q _))))
  vT φ := (degF (C := McfS M) q).map (tMap D Dd hR φ)
  vU φ := (degF (C := McfS M) q).map (uMap D Dd hR φ)
  hvT φ := ⟨tMap D Dd hR φ, zB_weak D Dd hR φ, rfl⟩
  hvU φ := ⟨uMap D Dd hR φ, (cotensorCompletionMap_spec (cinHom D Dd hR φ)).1, rfl⟩
  np' φ := by
    rw [← vvD_eq Dd φ]
    exact degF_sq (InducedCategory.hom_ext (D.factTrivCof.mapZ_p (amapB Dd hR φ)).symm)
  nj φ := by
    rw [← vvD_eq Dd φ]
    exact degF_sq (InducedCategory.hom_ext (D.factTrivCof.i_mapZ (amapB Dd hR φ)))
  nu φ := by
    rw [← vvD_eq Dd φ]
    exact degF_sq (InducedCategory.hom_ext
      (cotensorCompletionMap_spec (cinHom D Dd hR φ)).2.1.symm)
  ng φ := (ofT_comp D q _ _).symm.trans ((congrArg (ofT D q)
    (cotensorCompletionMap_spec (cinHom D Dd hR φ)).2.2).trans (ofT_tensMap_comp D q _ _))
  iT A := by
    have e : tMap D Dd hR (𝟙 A) = 𝟙 _ := InducedCategory.hom_ext (zB_id D Dd hR A)
    change (degF (C := McfS M) q).map (tMap D Dd hR (𝟙 A)) = _
    rw [e]; exact (degF (C := McfS M) q).map_id _
  iU A := by
    have e : uMap D Dd hR (𝟙 A) = 𝟙 _ := InducedCategory.hom_ext (by
      change cotensorCompletionMap (cinHom D Dd hR (𝟙 A)) = 𝟙 _
      rw [cinHom_id, cotensorCompletionMap_id])
    change (degF (C := McfS M) q).map (uMap D Dd hR (𝟙 A)) = _
    rw [e]; exact (degF (C := McfS M) q).map_id _
  mT φ ψ := by
    have e : tMap D Dd hR (φ ≫ ψ) = tMap D Dd hR φ ≫ tMap D Dd hR ψ :=
      InducedCategory.hom_ext (zB_comp D Dd hR φ ψ)
    change (degF (C := McfS M) q).map (tMap D Dd hR (φ ≫ ψ)) = _
    rw [e]; exact (degF (C := McfS M) q).map_comp _ _
  mU φ ψ := by
    have e : uMap D Dd hR (φ ≫ ψ) = uMap D Dd hR φ ≫ uMap D Dd hR ψ := InducedCategory.hom_ext (by
      change cotensorCompletionMap (cinHom D Dd hR (φ ≫ ψ)) = _
      rw [cinHom_comp, cotensorCompletionMap_comp]; rfl)
    change (degF (C := McfS M) q).map (uMap D Dd hR (φ ≫ ψ)) = _
    rw [e]; exact (degF (C := McfS M) q).map_comp _ _

lemma constIn_comp {P : MorphismProperty (McfS M)}
    (hcomp : ∀ {a b c : McfS M} (f : a ⟶ b) (g : b ⟶ c), P f → P g → P (f ≫ g))
    {a b c : Deg (McfS M) q} {f : a ⟶ b} {g : b ⟶ c} (hf : constIn q P f) (hg : constIn q P g) :
    constIn q P (f ≫ g) := by
  obtain ⟨f', hf', rfl⟩ := hf
  obtain ⟨g', hg', rfl⟩ := hg
  exact ⟨f' ≫ g', hcomp _ _ hf' hg', (degF q).map_comp _ _⟩

/-- The new roof satisfies the roof condition. -/
lemma RP_f'Dat : RP q X Y (f'Dat (mkBwd D Dd hR)) := by
  intro A h0 h2 s0 s2
  refine ⟨?_, ?_⟩
  · refine constIn_congr (mrgDat_cb_ne _ _ _ _ _ (show (0 : ℕ) ≠ 2 by omega)) ?_
    refine constIn_conj ?_ _ _
    refine constIn_congr (hmB_cb0 _ _ _ _ (show (if (0 : ℕ) < 2 then 0 else 0 + 1) = 0 by decide)) ?_
    refine constIn_conj ?_ _ _
    refine ⟨ucM D Dd hR A ≫ p0 Dd hR A, TFc_comp _ _
      (cotensorCompletion (cin D Dd hR A)).2.1 (p0_TF Dd hR A), ?_⟩
    exact ((degF (C := McfS M) q).map_comp _ _).trans (congrArg (_ ≫ ·) (p0_eq Dd hR A))
  · refine constIn_congr (mrgDat_cb_m _ _ _ _ _ (show (2 : ℕ) = 2 from rfl)) ?_
    refine constIn_conj ?_ _ _
    refine constIn_comp (fun f g => TCc_comp f g) ?_ ?_
    · refine constIn_congr (hmB_cb3 _ _ _ _ (show (2 + 1 : ℕ) = 3 from rfl)) ?_
      refine constIn_conj ?_ _ _
      exact ⟨jB D Dd hR A, (fz D Dd hR A).hi, rfl⟩
    · refine constIn_congr (hmB_cb2 _ _ _ _ (show (2 : ℕ) = 2 from rfl)) ?_
      refine constIn_conj ?_ _ _
      exact ⟨𝟙 _, (trivialCofibrations M).id_mem _, (degF q).map_id _⟩

end Bwd

end StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.RC
