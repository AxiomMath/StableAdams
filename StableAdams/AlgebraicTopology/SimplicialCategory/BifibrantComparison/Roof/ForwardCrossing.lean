module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.CompressionBaseCase
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.ForwardCrossingPrism
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.TensorSquareCategory
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The forward crossing in `(𝓜_cf)_q`

For position data of the word
`(- + - +) τ` in `(𝓜_cf)_q` with the roof condition (`X ←p U →f V ←i A →g B ⋯`, `p` a constant
trivial fibration and `i` a constant trivial cofibration), the tensor completion of `(i, g)`
(`SignedWordHammockDiagram.ParamSq.tensorCompletion`) gives forward crossing data (`mkFwd`), functorially in the
hammock: `P = R(B ⊔_{A ⊗ K} V ⊗ K)`, `g' : V → P` the completed family and `j : B → P` the
trivial cofibration. The new roof `X ←p U →(f g') P ←j B ⋯` satisfies the roof condition
(`RP_fDat`).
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

/-! ### Extraction of ordinary maps -/

/-- An ordinary map with the given constant simplex. -/
def exM {P : MorphismProperty (McfS M)} {A B : Deg (McfS M) q} {g : A ⟶ B}
    (h : ∃ f : unDeg A ⟶ unDeg B, P f ∧ (degF q).map f = g) : unDeg A ⟶ unDeg B :=
  Classical.choose h

lemma exM_P {P : MorphismProperty (McfS M)} {A B : Deg (McfS M) q} {g : A ⟶ B}
    (h : ∃ f : unDeg A ⟶ unDeg B, P f ∧ (degF q).map f = g) : P (exM h) :=
  (Classical.choose_spec h).1

lemma exM_eq {P : MorphismProperty (McfS M)} {A B : Deg (McfS M) q} {g : A ⟶ B}
    (h : ∃ f : unDeg A ⟶ unDeg B, P f ∧ (degF q).map f = g) : (degF q).map (exM h) = g :=
  (Classical.choose_spec h).2

lemma constIn_conj {P : MorphismProperty (McfS M)} {a b a' b' : Deg (McfS M) q} {g : a ⟶ b} (hg : constIn q P g) (e₁ : a' = a) (e₂ : b = b') :
    constIn q P (eqToHom e₁ ≫ g ≫ eqToHom e₂) := by
  subst e₁ e₂; simpa using hg

lemma TFc_eqToHom {a b : McfS M} (h : a = b) : TFc M (eqToHom h) := by
  subst h; exact (trivialFibrations M).id_mem _

lemma TCc_eqToHom {a b : McfS M} (h : a = b) : TCc M (eqToHom h) := by
  subst h; exact (trivialCofibrations M).id_mem _

lemma TFc_comp {a b c : McfS M} (f : a ⟶ b) (g : b ⟶ c) (hf : TFc M f) (hg : TFc M g) :
    TFc M (f ≫ g) := (trivialFibrations M).comp_mem _ _ hf hg

lemma TCc_comp {a b c : McfS M} (f : a ⟶ b) (g : b ⟶ c) (hf : TCc M f) (hg : TCc M g) :
    TCc M (f ≫ g) := (trivialCofibrations M).comp_mem _ _ hf hg

lemma constIn_congr {P : MorphismProperty (McfS M)} {a b : Deg (McfS M) q} {g g' : a ⟶ b}
    (e : g = g') (h : constIn q P g') : constIn q P g := e ▸ h

/-- The ordinary vertical map of an arrow of the indexing category. -/
def vvD {𝒞 : Type*} [Category 𝒞] {s : SWord}
    (Dd : Dat (Wq' q) 𝒞 s (toDeg q X) (toDeg q Y)) {A A' : 𝒞} (φ : A ⟶ A')
    (k : Fin (s.n + 1)) : unDeg (Dd.ob A k) ⟶ unDeg (Dd.ob A' k) :=
  exM (Dd.hv φ k)

lemma vvD_W {𝒞 : Type*} [Category 𝒞] {s : SWord}
    (Dd : Dat (Wq' q) 𝒞 s (toDeg q X) (toDeg q Y)) {A A' : 𝒞} (φ : A ⟶ A')
    (k : Fin (s.n + 1)) : weakEquivalences M (vvD Dd φ k).hom := exM_P (Dd.hv φ k)

lemma vvD_eq {𝒞 : Type*} [Category 𝒞] {s : SWord}
    (Dd : Dat (Wq' q) 𝒞 s (toDeg q X) (toDeg q Y)) {A A' : 𝒞} (φ : A ⟶ A')
    (k : Fin (s.n + 1)) : (degF q).map (vvD Dd φ k) = Dd.v φ k := exM_eq (Dd.hv φ k)

lemma vvD_id {𝒞 : Type*} [Category 𝒞] {s : SWord}
    (Dd : Dat (Wq' q) 𝒞 s (toDeg q X) (toDeg q Y)) (A : 𝒞) (k : Fin (s.n + 1)) :
    vvD Dd (𝟙 A) k = 𝟙 _ :=
  degF_injective (C := McfS M) q ((vvD_eq Dd (𝟙 A) k).trans ((Dd.vid A k).trans
    ((degF (C := McfS M) q).map_id _).symm))

lemma vvD_comp {𝒞 : Type*} [Category 𝒞] {s : SWord}
    (Dd : Dat (Wq' q) 𝒞 s (toDeg q X) (toDeg q Y)) {A A' A'' : 𝒞} (φ : A ⟶ A') (ψ : A' ⟶ A'')
    (k : Fin (s.n + 1)) : vvD Dd (φ ≫ ψ) k = vvD Dd φ k ≫ vvD Dd ψ k :=
  degF_injective (C := McfS M) q (by
    rw [(degF (C := McfS M) q).map_comp, vvD_eq, vvD_eq, vvD_eq]; exact Dd.vcomp φ ψ k)

end StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.RC

namespace StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.RC

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord
  StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ParamSq StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.DT

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  (D : SimplicialModelData M) {q : ℕ} {X Y : McfS M}

section Fwd

/-- The underlying object of `M`. -/
abbrev oo (Z : Deg (McfS M) q) : M := (show (cfProperty M).FullSubcategory from unDeg Z).obj

lemma oo_cf (Z : Deg (McfS M) q) : cfProperty M (oo Z) :=
  (show (cfProperty M).FullSubcategory from unDeg Z).property

variable {τ : SWord} {𝒞 : Type*} [Category 𝒞]
  (Dd : Dat (Wq' q) 𝒞 (cat (H4 true) τ) (toDeg q X) (toDeg q Y)) (hR : RP q X Y Dd)

/-- The trivial cofibration `i : A → V` of the roof. -/
def i0 (A : 𝒞) : unDeg (Dd.ob A (tv true 3)) ⟶ unDeg (Dd.ob A (tv true 2)) :=
  exM (hR A (by show 0 < 4 + τ.n; omega) (by show 2 < 4 + τ.n; omega) (t_s0 true) (t_s2 true)).2

lemma i0_eq (A : 𝒞) :
    (degF (C := McfS M) q).map (i0 Dd hR A) = Dd.cb A (tp true 2) (t_s2 true) := exM_eq _

lemma i0_TC (A : 𝒞) : TCc M (i0 Dd hR A) := exM_P _

/-- The tensor input `(i, g)`. -/
def tin (A : 𝒞) : TensorInput D Δ[q] where
  A := oo (Dd.ob A (tv true 3))
  A' := oo (Dd.ob A (tv true 2))
  B := oo (Dd.ob A (tv true 4))
  hA := oo_cf _
  hA' := oo_cf _
  hB := oo_cf _
  i := (i0 Dd hR A).hom
  hi := i0_TC Dd hR A
  f := toT D q (show (sHom (oo (Dd.ob A (tv true 3))) (oo (Dd.ob A (tv true 4)))).obj
    (op ⦋q⦌) from Dd.cf A (tp true 3) (t_s3 true))

/-- The completed object `P`, bifibrant. -/
def Pc (A : 𝒞) : McfS M :=
  (⟨(tin D Dd hR A).B' D Δ[q], (tensorCompletion (tin D Dd hR A)).1⟩ :
    (cfProperty M).FullSubcategory)

/-- The trivial cofibration `j : B → P`. -/
def jc (A : 𝒞) : unDeg (Dd.ob A (tv true 4)) ⟶ Pc D Dd hR A :=
  InducedCategory.homMk ((tin D Dd hR A).v D Δ[q])

/-- The map of tensor inputs. -/
def tinHom {A A' : 𝒞} (φ : A ⟶ A') : (tin D Dd hR A).Hom (tin D Dd hR A') where
  αA := (vvD Dd φ (tv true 3)).hom
  αA' := (vvD Dd φ (tv true 2)).hom
  αB := (vvD Dd φ (tv true 4)).hom
  wA := vvD_W Dd φ _
  wA' := vvD_W Dd φ _
  wB := vvD_W Dd φ _
  sq_i := by
    have h2 : (degF (C := McfS M) q).map (i0 Dd hR A ≫ vvD Dd φ (tv true 2)) =
        (degF (C := McfS M) q).map (vvD Dd φ (tv true 3) ≫ i0 Dd hR A') := by
      simp only [Functor.map_comp, i0_eq, vvD_eq]
      exact Dd.natb φ _ _
    exact congrArg InducedCategory.Hom.hom (degF_injective (C := McfS M) q h2)
  sq_f := by
    have h := Dd.natf φ (tp true 3) (t_s3 true)
    rw [← vvD_eq Dd φ, ← vvD_eq Dd φ] at h
    apply ofT_injective D
    refine (ofT_comp D q _ _).trans ((?_ : _ = _).trans (ofT_tensMap_comp D q _ _).symm)
    exact (congrArg (· ≫ _) (ofT_toT D q _)).trans (h.trans (congrArg (_ ≫ ·) (ofT_toT D q _).symm))

lemma tinHom_id (A : 𝒞) : tinHom D Dd hR (𝟙 A) = TensorInput.Hom.id _ :=
  StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.Compl.TensorInput.Hom.ext'' (by simp [tinHom, vvD_id]; rfl)
    (by simp [tinHom, vvD_id]; rfl) (by simp [tinHom, vvD_id]; rfl)

lemma tinHom_comp {A A' A'' : 𝒞} (φ : A ⟶ A') (ψ : A' ⟶ A'') :
    tinHom D Dd hR (φ ≫ ψ) = (tinHom D Dd hR φ).comp (tinHom D Dd hR ψ) :=
  StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.Compl.TensorInput.Hom.ext'' (by simp [tinHom, vvD_comp, TensorInput.Hom.comp]; rfl)
    (by simp [tinHom, vvD_comp, TensorInput.Hom.comp]; rfl)
    (by simp [tinHom, vvD_comp, TensorInput.Hom.comp]; rfl)

/-- The functorial completed map `P_A → P_{A'}`. -/
def pMap {A A' : 𝒞} (φ : A ⟶ A') : Pc D Dd hR A ⟶ Pc D Dd hR A' :=
  InducedCategory.homMk (tensorCompletionMap (tinHom D Dd hR φ))

/-- **The forward crossing data** from the tensor completion. -/
def mkFwd : FwdData Dd where
  P A := toDeg q (Pc D Dd hR A)
  g' A := (show (sHom (oo (Dd.ob A (tv true 2))) (tin D Dd hR A).B').obj (op ⦋q⦌) from
    ofT D q ((tin D Dd hR A).g D Δ[q]))
  j A := (degF (C := McfS M) q).map (jc D Dd hR A)
  hj A := ⟨jc D Dd hR A, we_of_tc (tensorCompletion (tin D Dd hR A)).2.1, rfl⟩
  sq A := by
    rw [← i0_eq Dd hR]
    exact (ofT_tensMap_comp D q _ _).symm.trans ((congrArg (ofT D q)
      (tensorCompletion (tin D Dd hR A)).2.2.symm).trans ((ofT_comp D q _ _).trans
        (congrArg (· ≫ _) (ofT_toT D q _))))
  vP φ := (degF (C := McfS M) q).map (pMap D Dd hR φ)
  hvP φ := ⟨pMap D Dd hR φ, (tensorCompletionMap_spec (tinHom D Dd hR φ)).1, rfl⟩
  natg φ := by
    rw [← vvD_eq Dd φ]
    exact (ofT_comp D q _ _).symm.trans ((congrArg (ofT D q)
      (tensorCompletionMap_spec (tinHom D Dd hR φ)).2.2).trans (ofT_tensMap_comp D q _ _))
  natj φ := by
    rw [← vvD_eq Dd φ]
    have e : jc D Dd hR _ ≫ pMap D Dd hR φ = vvD Dd φ (tv true 4) ≫ jc D Dd hR _ :=
      InducedCategory.hom_ext (tensorCompletionMap_spec (tinHom D Dd hR φ)).2.1
    exact ((degF (C := McfS M) q).map_comp _ _).symm.trans
      ((congrArg (degF (C := McfS M) q).map e).trans ((degF (C := McfS M) q).map_comp _ _))
  vPid A := by
    have e : pMap D Dd hR (𝟙 A) = 𝟙 _ := InducedCategory.hom_ext (by
      change tensorCompletionMap (tinHom D Dd hR (𝟙 A)) = 𝟙 _
      rw [tinHom_id, tensorCompletionMap_id])
    change (degF (C := McfS M) q).map (pMap D Dd hR (𝟙 A)) = _
    rw [e]; exact (degF (C := McfS M) q).map_id _
  vPcomp φ ψ := by
    have e : pMap D Dd hR (φ ≫ ψ) = pMap D Dd hR φ ≫ pMap D Dd hR ψ := InducedCategory.hom_ext (by
      change tensorCompletionMap (tinHom D Dd hR (φ ≫ ψ)) = _
      rw [tinHom_comp, tensorCompletionMap_comp]; rfl)
    change (degF (C := McfS M) q).map (pMap D Dd hR (φ ≫ ψ)) = _
    rw [e]; exact (degF (C := McfS M) q).map_comp (pMap D Dd hR φ) (pMap D Dd hR ψ)

/-- The new roof satisfies the roof condition. -/
lemma RP_fDat : RP q X Y (fDat Dd (mkFwd D Dd hR)) := by
  intro A h0 h2 s0 s2
  refine ⟨?_, ?_⟩
  · refine constIn_congr (mrgDat_cb_ne _ _ _ _ _ (show (0 : ℕ) ≠ 1 by omega)) ?_
    refine constIn_conj ?_ _ _
    refine constIn_congr (qDat_cb_ne _ _ _
      (show (if (0 : ℕ) < 1 then 0 else 0 + 1) ≠ 3 by decide)) ?_
    refine constIn_conj ?_ _ _
    exact (hR A (by show 0 < 4 + τ.n; omega) (by show 2 < 4 + τ.n; omega) (t_s0 true)
      (t_s2 true)).1
  · refine constIn_congr (mrgDat_cb_ne _ _ _ _ _ (show (2 : ℕ) ≠ 1 by omega)) ?_
    refine constIn_conj ?_ _ _
    refine constIn_congr (qDat_cb_three _ _ _
      (show (if (2 : ℕ) < 1 then 2 else 2 + 1) = 3 by decide)) ?_
    refine constIn_conj ?_ _ _
    exact ⟨jc D Dd hR A, (tensorCompletion (tin D Dd hR A)).2.1, rfl⟩

end Fwd

end StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.RC
