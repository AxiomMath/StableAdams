module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.FieldPoints.RingMap
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.SmashPower.HomOnPoints
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The integral Adams map `ψ^k` on the sphere `𝕊 = C(U₁ → Spec ℤ)`

The `k`-th power map of `𝔾_m = U₁ ⊆ 𝔸¹` is defined over `Spec ℤ`; it induces the Adams map of the sphere factor:

* `powA k`, **`powU k hk : U₁ ⟶ U₁`** (`x ↦ x^k`, `0 < k`), `powU_ι`;
* **`unitPt_powU`**: on field points `a ↦ a^k`;
* `psiCone`, **`psiHom k hk : sphereSplitS ℤ ⟶ sphereSplitS ℤ`** (identity on the cone vertex, `powU` on every
  `U₁`-summand), `compPt_psi`;
* `psiLab`, `psiM`, **`XPts_psi`**: on `F`-points of `𝕊^{∧(m+1)}` the smash power of `ψ^k` is the label map `a ↦ a^k`;
* **`XPts_psi_frob`**: for `F = F̄_q` and `k = q`, the integral `ψ^q` on `F̄_q`-points is `Spec` of the `q`-power
  Frobenius: `XPts v ≫ ψ^q = Spec(Fr^q) ≫ XPts v`.

This is the scheme-level source of the analytic Adams operation (realized on `ℂ`-points it is `(·)^q`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 4000000

/-- The `k`-th power map of `𝔸¹_ℤ`. -/
def powA (k : ℕ) : AffA ZB 1 ⟶ AffA ZB 1 :=
  AffineSpace.homOfVector (AffA ZB 1 ↘ ZB) fun _ => AffineSpace.coord ZB 0 ^ k

/-- **The `k`-th power map of `U₁ = 𝔾_m` over `Spec ℤ`.** -/
def powU (k : ℕ) (hk : 0 < k) : AffU ZB 1 ⟶ AffU ZB 1 :=
  IsOpenImmersion.lift (puncturedOpens ZB 1).ι ((puncturedOpens ZB 1).ι ≫ powA k) (by
    rw [Scheme.Opens.range_ι]
    have h0 := (factors_through_punctured_iff (B := ZB) (puncturedOpens ZB 1).ι).mp ⟨𝟙 _, Category.id_comp _⟩
    have := (factors_through_punctured_iff (B := ZB) ((puncturedOpens ZB 1).ι ≫ powA k)).mpr (by
      refine Eq.trans (iSup_congr fun r => ?_) h0
      have e : ((puncturedOpens ZB 1).ι ≫ powA k).appTop (AffineSpace.coord ZB r) =
          ((puncturedOpens ZB 1).ι.appTop (AffineSpace.coord ZB r)) ^ k := by
        rw [Subsingleton.elim r 0, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, powA,
          AffineSpace.homOfVector_appTop_coord, map_pow]
      rw [e, Scheme.basicOpen_pow _ _ hk])
    obtain ⟨g, hg⟩ := this
    rw [← hg]
    rintro _ ⟨t, rfl⟩
    exact (g t).2)

lemma powU_ι (k : ℕ) (hk : 0 < k) : powU k hk ≫ (puncturedOpens ZB 1).ι = (puncturedOpens ZB 1).ι ≫ powA k :=
  IsOpenImmersion.lift_fac _ _ _

variable (F : Type) [Field F]

/-- **The power map on field points**: `a ↦ a^k`. -/
theorem unitPt_powU (k : ℕ) (hk : 0 < k) (a : Fˣ) : unitPt F a ≫ powU k hk = unitPt F (a ^ k) := by
  refine (cancel_mono (puncturedOpens ZB 1).ι).mp (pt_ext_affA F ?_)
  apply (gammaEquiv F).injective
  rw [coord1_unitPt, Category.assoc, powU_ι, ← Category.assoc, coord1, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, powA, AffineSpace.homOfVector_appTop_coord, map_pow, map_pow, ← coord1,
    coord1_unitPt, Units.val_pow_eq_pow_val]

/-- The cone map of `powU` on `𝕊 = C(U₁ → Spec ℤ)`. -/
def psiCone (k : ℕ) (hk : 0 < k) : sphereS ZB ⟶ sphereS ZB :=
  coneHom _ _ _ _ _ _ _ _ (powU k hk) (𝟙 _) (toZB_eq _ _) (toZB_eq _ _)

/-- **The integral Adams map `ψ^k` of the sphere factor** as a map of split simplicial schemes. -/
def psiHom (k : ℕ) (hk : 0 < k) : SplitSimplicial.Hom (sphereSplitS ZB) (sphereSplitS ZB) where
  app s :=
    { hom := coneHomApp (powU k hk) (𝟙 ZB) s
      base := coprod.inl_desc _ _
      comm := coneHomApp_coneStrApp _ _ (toZB_eq _ _) (Category.id_comp _) s }
  naturality α := (psiCone k hk).naturality α.op

variable {F} {s : SimplexCategory}

/-- The label map of `ψ^k`. -/
abbrev psiLab (k : ℕ) : Fˣ → Fˣ := fun a => a ^ k

/-- `ψ^k` on a complement coordinate of `𝕊`. -/
theorem compPt_psi (k : ℕ) (hk : 0 < k) (c : Comp Fˣ s) :
    compPt c ≫ coprod.inr ≫ ((psiHom k hk).app s).hom = compPt (compLab (psiLab k) c) ≫ coprod.inr := by
  rcases c with v | ⟨m, a⟩
  · change (toZB _ ≫ coprod.inl) ≫ coprod.inr ≫ coneHomApp (powU k hk) (𝟙 ZB) s = (toZB _ ≫ coprod.inl) ≫ coprod.inr
    simp only [coneHomApp, Category.assoc, coprod.inr_desc, coprod.inl_desc, Category.id_comp]
  · change (unitPt F a ≫ Sigma.ι (fun _ : StableAdams.AlgebraicPermutativeCategories.Mixed s => AffU ZB 1) (mixEquiv s m) ≫ coprod.inr) ≫
      coprod.inr ≫ coneHomApp (powU k hk) (𝟙 ZB) s =
      (unitPt F (a ^ k) ≫ Sigma.ι (fun _ : StableAdams.AlgebraicPermutativeCategories.Mixed s => AffU ZB 1) (mixEquiv s m) ≫ coprod.inr) ≫
        coprod.inr
    simp only [coneHomApp, Category.assoc, coprod.inr_desc, Sigma.ι_desc]
    rw [← Category.assoc, unitPt_powU]

variable (F) in
/-- The model map of `ψ^k` on `𝕊^{∧(m+1)}`. -/
abbrev psiM (k m : ℕ) (x : SimplexCategory) : Pow Fˣ (m + 1) x → Pow Fˣ (m + 1) x := powLab (m + 1) (psiLab k)

/-- **The smash powers of `ψ^k` on `F`-points of `𝕊^{∧(m+1)}` are the label maps `a ↦ a^k`.** -/
theorem powPt_psi (k : ℕ) (hk : 0 < k) (m : ℕ) (v : Pow Fˣ (m + 1) s) :
    powPt m v ≫ ((SplitSimplicial.smashPowHom (psiHom k hk) m).app s).hom = powPt m (psiM F k m s v) := by
  rcases v with p | f
  · change (toZB (SpecF F) ≫ (coprod.inl : ZB ⟶ ZB ⨿ (KS.smashPow m).obj' s)) ≫ _ =
      toZB (SpecF F) ≫ (coprod.inl : ZB ⟶ ZB ⨿ (KS.smashPow m).obj' s)
    rw [Category.assoc, SplitHom.base]
  · change (SplitSimplicial.liftN (toZB _) m (fun j => compPt (f j)) (fun _ => compPt_p _) ≫ coprod.inr) ≫ _ =
      SplitSimplicial.liftN (toZB _) m (fun j => compPt (compLab (psiLab k) (f j))) (fun _ => compPt_p _) ≫
        coprod.inr
    rw [Category.assoc, SplitSimplicial.powHom_survive (psiHom k hk) m _
      (fun j => compPt (compLab (psiLab k) (f j))) (fun j => by
        rw [← Category.assoc, SplitSimplicial.liftN_prj]; exact compPt_psi k hk (f j))]
    exact congrArg (· ≫ coprod.inr) (SplitSimplicial.liftN_indep _ _ _ _)

variable (F) in
/-- **The integral `ψ^k` on the `F`-points of the sphere factors** (positive rank). -/
theorem XPts_psi (k : ℕ) (hk : 0 < k) (m : ℕ) (s : SimplexCategoryᵒᵖ) (v : MX F (m + 1) s) :
    (XPts F (m + 1) s v).left ≫ ((SplitSimplicial.smashPowHom (psiHom k hk) m).app s.unop).hom =
      (XPts F (m + 1) s (psiM F k m s.unop (v : Pow Fˣ (m + 1) s.unop))).left :=
  powPt_psi k hk m (v : Pow Fˣ (m + 1) s.unop)

section frob

variable {q : ℕ} [Fact q.Prime]

/-- On `F̄_q` the label map of `ψ^q` is the label map of the Frobenius `Fr^q`. -/
lemma psiM_frob (m : ℕ) (s : SimplexCategoryᵒᵖ) (v : MX (Fqbar q) (m + 1) s) :
    psiM (Fqbar q) q m s.unop (v : Pow (Fqbar q)ˣ (m + 1) s.unop) = mLab (frobenius (Fqbar q) q) (m + 1) s v := by
  change powLab (m + 1) (psiLab q) _ =
    powLab (m + 1) (fun a => Units.map (frobenius (Fqbar q) q).toMonoidHom a) (v : Pow (Fqbar q)ˣ (m + 1) s.unop)
  congr 1

/-- **The integral `ψ^q` restricts to the Frobenius on `F̄_q`-points**: `XPts v ≫ ψ^q = Spec(Fr^q) ≫ XPts v`. -/
theorem XPts_psi_frob (m : ℕ) (s : SimplexCategoryᵒᵖ) (v : MX (Fqbar q) (m + 1) s) :
    (XPts (Fqbar q) (m + 1) s v).left ≫
        ((SplitSimplicial.smashPowHom (psiHom q (Fact.out : q.Prime).pos) m).app s.unop).hom =
      (specOv (frobenius (Fqbar q) q) ≫ XPts (Fqbar q) (m + 1) s v).left := by
  rw [XPts_psi, psiM_frob, XPts_lab]

end frob

end StableAdams.ArithmeticFractureSquare.PointNerve
