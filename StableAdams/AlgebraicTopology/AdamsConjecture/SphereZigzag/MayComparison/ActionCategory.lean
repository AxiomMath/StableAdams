module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.MayCoordinates.Arrow
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized fixed-index action category maps into the realized May category

For a block presentation `B` of a graded permutative category `P` over `Spec ℂ` with the group
conditions `hG` (in particular the realized `(D, GL)`, `(E, N)` and `(S, N)` systems), there are
the realized object comparison `oIToMay : |O_I| → Ob 𝓜(RR)` (open embedding onto the rank-`I`
component) and, on coend generators, the arrow comparison `oIArrow_src_tgt`. Here the comparison is
extended from generators to **whole maps**, with arrows parametrized by the analytic points
`k = (g, h) ∈ KC I = (∏ₜ G_{i_t}(ℂ)) × H_I(ℂ)` (`kiPt : K_I(ℂ) ≃ₜ KC I`):

* `oIArr y k`: the May arrow with coordinates `(x, c; g, h)`, for every `y ∈ |O_I|`
  (`oIArr_kiPt`: on `k = kiPt g` it is the arrow of `oIArrow_src_tgt`);
* `actQ y k`: the realized action, defined through the action-category target, with
  **`oIArr_src`** (`src = oIToMay y`) and **`oIArr_tgt`** (`tgt = oIToMay (actQ y k)`) for all `y`;
* **`actQ_mk`**: on coend generators `actQ [s, o, t] (kiPt g) = [s, o·g, t]` — the actual degreewise
  analytic action `actOI` — so `actQ` is the realized actual action;
* **`oIArr_ident`** (`ident (oIToMay y) = oIArr y 1`) and **`oIArr_comp`**
  (`oIArr y k ∘ oIArr (actQ y k) k' = oIArr y (k k')`): the actual arrow composition;
* `actQ_one`, `actQ_mul`: `actQ` is a right action of the group `KC I`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Topology StableAdams.SectionedFibrationClassification
  StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres

namespace StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P) (hG : GroupConds P) {n : ℕ} {I : Fin n → ℕ}
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]
  (hV : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))

variable (P I) in
/-- `|O_I|`. -/
abbrev OIQ : Type := StableAdams.SimplicialSpaceRealization.Qk (anSO (OIsimp P I Finset.univ))

variable (P I) in
/-- The analytic points of `K_I`, in coordinates: `(∏ₜ G_{i_t}(ℂ)) × H_I(ℂ)`. -/
abbrev KC : Type := (∀ t : Fin n, P.GP (I t)) × KH (P := P) I

/-- The label coordinates `(g, h)` of `k ∈ KC I`. -/
def labC (k : KC P I) : KProd (KPi fun t => P.GP (gradeOf I t)) (GPlus P.GP (extGrade (gradeOf I))) :=
  ((show KPi fun t => P.GP (gradeOf I t) from fun t => k.1 ((slotEquiv n).symm t)),
    (compHomeo (P := P) hG I k.2 : GPlus P.GP (extGrade (gradeOf I))))

/-- **The realized arrow comparison**: the May arrow with coordinates `(x, c; g, h)`. -/
def oIArr (y : OIQ P I) (k : KC P I) : MayArr (B.RR hG).toPermCat (Fin (n + 1)) 0 :=
  ((B.RR hG).gradedMorHomeomorph n hV).symm ⟨gradeOf I, (B.oIFiber hG I y, labC hG k)⟩

/-- On `k = kiPt g` it is the arrow of `oIArrow_src_tgt`. -/
theorem oIArr_kiPt (y : OIQ P I) (g : Pt (P.KI I).hom) :
    oIArr B hG hV y (kiPt I g) = ((B.RR hG).gradedMorHomeomorph n hV).symm
      ⟨gradeOf I, (B.oIFiber hG I y, ((gSlot g : KPi fun t => P.GP (gradeOf I t)),
        (compHomeo (P := P) hG I (kiPt I g).2 : GPlus P.GP (extGrade (gradeOf I)))))⟩ := rfl

/-- **Source**: the class of `y`. -/
theorem oIArr_src (y : OIQ P I) (k : KC P I) : (oIArr B hG hV y k).src = B.oIToMay hG I hV y := by
  obtain ⟨hs, -, -, -⟩ := (B.RR hG).gradedMay_actionCategory_iso (n := n) hV
  apply ((B.RR hG).gradedObHomeomorph n hV).injective
  rw [hs, oIArr, Homeomorph.apply_symm_apply, oIToMay, Homeomorph.apply_symm_apply]
  rfl

/-- **The realized action of `KC I` on `|O_I|`**, through the action-category target. -/
def actQ (y : OIQ P I) (k : KC P I) : OIQ P I :=
  (B.oIFiber hG I).symm ((B.RR hG).tgtC (gradeOf I)
    (show (B.RR hG).MorPiece (gradeOf I) from (B.oIFiber hG I y, labC hG k)))

/-- **Target**: the class of `actQ y k`. -/
theorem oIArr_tgt (y : OIQ P I) (k : KC P I) :
    (oIArr B hG hV y k).tgt = B.oIToMay hG I hV (actQ B hG y k) := by
  obtain ⟨-, ht, -, -⟩ := (B.RR hG).gradedMay_actionCategory_iso (n := n) hV
  apply ((B.RR hG).gradedObHomeomorph n hV).injective
  rw [ht, oIArr, Homeomorph.apply_symm_apply, oIToMay, Homeomorph.apply_symm_apply, actQ,
    Homeomorph.apply_symm_apply]
  rfl

theorem oIToMay_injective : Function.Injective (B.oIToMay hG I hV) :=
  (B.oIToMay_isOpenEmbedding hG I hV).injective

include hV in
/-- **On coend generators `actQ` is the actual analytic action**: `[s, o, t]·g = [s, o·g, t]`. -/
theorem actQ_mk (s : SimplexCategory) (o : Pt (P.OIS I (op s) Finset.univ).hom) (g : Pt (P.KI I).hom)
    (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    actQ B hG (WithGeneratedByTopology.equiv.symm
        (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s o t)) (kiPt I g) =
      WithGeneratedByTopology.equiv.symm
        (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s (actOI (op s) o g) t) := by
  apply oIToMay_injective B hG hV
  rw [← oIArr_tgt]
  exact (B.oIArrow_src_tgt hG hV s o g t).2

/-! ### Identities and composition -/

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem cast_oneG' {a b : ℕ} (h : a = b) : cast (congrArg P.GP h) (1 : P.GP a) = 1 := by
  subst h; rfl

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem cast_mulG' {a b : ℕ} (h : a = b) (x y : P.GP a) :
    cast (congrArg P.GP h) (x * y) = cast (congrArg P.GP h) x * cast (congrArg P.GP h) y := by
  subst h; rfl

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem compHomeo_one (T : HigherSubsets n) : compHomeo (P := P) hG I (1 : KH (P := P) I) T = 1 := by
  change (toUnits (cast (congrArg P.GP (muI_slot I T)) (1 : P.GP _)) : (P.GP _)ˣ) = 1
  rw [cast_oneG' (muI_slot I T), map_one]

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem compHomeo_mul (h h' : KH (P := P) I) (T : HigherSubsets n) :
    compHomeo (P := P) hG I (h * h') T = compHomeo (P := P) hG I h T * compHomeo (P := P) hG I h' T := by
  change (toUnits (cast (congrArg P.GP (muI_slot I T)) (h _ * h' _)) : (P.GP _)ˣ) =
    toUnits (cast (congrArg P.GP (muI_slot I T)) (h _)) * toUnits (cast (congrArg P.GP (muI_slot I T)) (h' _))
  rw [cast_mulG' (muI_slot I T), map_mul]

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem labC_one : labC hG (1 : KC P I) =
    ((show KPi fun t => P.GP (gradeOf I t) from fun _ => 1),
      (show GPlus P.GP (extGrade (gradeOf I)) from fun _ => 1)) := by
  unfold labC
  congr 1
  exact funext fun T => compHomeo_one hG T

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem labC_mul (k k' : KC P I) : labC hG (k * k') =
    ((show KPi fun t => P.GP (gradeOf I t) from fun t =>
        (show ∀ t, P.GP (gradeOf I t) from (labC hG k).1) t * (show ∀ t, P.GP (gradeOf I t) from (labC hG k').1) t),
      (show GPlus P.GP (extGrade (gradeOf I)) from fun T =>
        (show ∀ T : HigherSubsets n, UnitsV (P.GP (gradeSum (extGrade (gradeOf I)) T.1)) from (labC hG k).2) T *
        (show ∀ T : HigherSubsets n, UnitsV (P.GP (gradeSum (extGrade (gradeOf I)) T.1)) from (labC hG k').2) T)) := by
  unfold labC
  congr 1
  exact funext fun T => compHomeo_mul hG k.2 k'.2 T

/-- **Identities**: the identity of the class of `y` is `oIArr y 1`. -/
theorem oIArr_ident (y : OIQ P I) : MayArr.ident (B.oIToMay hG I hV y) = oIArr B hG hV y 1 := by
  obtain ⟨-, -, hid, -⟩ := (B.RR hG).gradedMay_actionCategory_iso (n := n) hV
  apply ((B.RR hG).gradedMorHomeomorph n hV).injective
  refine (hid _).trans ?_
  rw [oIArr, Homeomorph.apply_symm_apply, oIToMay, Homeomorph.apply_symm_apply, labC_one]
  rfl

theorem compA_congr {R : GradedTPC.{0}} {p p' q q' : R.GradedMorTop n} (hp : p = p') (hq : q = q')
    (e : q.1 = p.1) (e' : q'.1 = p'.1) : R.compA n p q e = R.compA n p' q' e' := by
  subst hp hq; rfl

/-- **Composition**: `oIArr y k ∘ oIArr (y·k) k' = oIArr y (k k')`, the actual arrow composite. -/
theorem oIArr_comp (y : OIQ P I) (k k' : KC P I)
    (h : (oIArr B hG hV y k).tgt = (oIArr B hG hV (actQ B hG y k) k').src) :
    MayArr.comp (oIArr B hG hV y k) (oIArr B hG hV (actQ B hG y k) k') h = oIArr B hG hV y (k * k') := by
  obtain ⟨-, -, -, hc⟩ := (B.RR hG).gradedMay_actionCategory_iso (n := n) hV
  apply ((B.RR hG).gradedMorHomeomorph n hV).injective
  have e1 : (B.RR hG).gradedMorHomeomorph n hV (oIArr B hG hV y k) =
      ⟨gradeOf I, (B.oIFiber hG I y, labC hG k)⟩ := Homeomorph.apply_symm_apply _ _
  have e2 : (B.RR hG).gradedMorHomeomorph n hV (oIArr B hG hV (actQ B hG y k) k') =
      ⟨gradeOf I, (B.oIFiber hG I (actQ B hG y k), labC hG k')⟩ := Homeomorph.apply_symm_apply _ _
  have e3 : (B.RR hG).gradedMorHomeomorph n hV (oIArr B hG hV y (k * k')) =
      ⟨gradeOf I, (B.oIFiber hG I y, labC hG (k * k'))⟩ := Homeomorph.apply_symm_apply _ _
  refine (hc _ _ h).trans ((compA_congr e1 e2 _ rfl).trans (Eq.trans ?_ e3.symm))
  rw [labC_mul]
  rfl

/-- The composable pair condition always holds: the target of `oIArr y k` is the source of
`oIArr (y·k) k'`. -/
theorem oIArr_composable (y : OIQ P I) (k k' : KC P I) :
    (oIArr B hG hV y k).tgt = (oIArr B hG hV (actQ B hG y k) k').src :=
  (oIArr_tgt B hG hV y k).trans (oIArr_src B hG hV _ k').symm

/-! ### `actQ` is a right action -/

include hV in
theorem actQ_one (y : OIQ P I) : actQ B hG y 1 = y := by
  apply oIToMay_injective B hG hV
  rw [← oIArr_tgt, ← oIArr_ident]

theorem mayArr_comp_tgt {Q : PermCat.{0}} (f g : MayArr Q (Fin (n + 1)) 0) (h : f.tgt = g.src) :
    (MayArr.comp f g h).tgt = g.tgt := rfl

include hV in
theorem actQ_mul (y : OIQ P I) (k k' : KC P I) : actQ B hG y (k * k') = actQ B hG (actQ B hG y k) k' := by
  have hcomp := congrArg MayArr.tgt (oIArr_comp B hG hV y k k' (oIArr_composable B hG hV y k k'))
  exact oIToMay_injective B hG hV ((oIArr_tgt B hG hV y (k * k')).symm.trans
    (hcomp.symm.trans ((mayArr_comp_tgt _ _ _).trans (oIArr_tgt B hG hV (actQ B hG y k) k'))))

end StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay
