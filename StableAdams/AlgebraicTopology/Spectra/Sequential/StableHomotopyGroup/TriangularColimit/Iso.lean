module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.TriangularColimit.Naturality
public import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The triangular colimit is `π_q^{seq}`

The module docstring of `TriangularColimit/Naturality.lean` gives the overview. Here: finality of
the diagonal and of the tail, the identification of the diagonal restriction with the original
stable diagram, the isomorphism `triColimIso`, its formulas on representatives and its
naturality (`triColimIso_natural`).
-/

open CategoryTheory Limits
open scoped unitInterval Topology Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit

open StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup

/-! ### The diagonal and the tail -/

/-- The diagonal `k ↦ (N + k, N + k)` of `T_q`. -/
def diagObj (q : ℤ) (k : ℕ) : Tq q := ⟨(triN q + k, triN q + k), Nat.le_add_right _ _, le_rfl⟩

theorem diagObj_mono (q : ℤ) : Monotone (diagObj q) := fun _ _ h =>
  ⟨Nat.add_le_add_left h _, Nat.add_le_add_left h _⟩

/-- The diagonal functor `ℕ ⥤ T_q`. -/
def diag (q : ℤ) : ℕ ⥤ Tq q := (diagObj_mono q).functor

/-- The offset `k₀ = N - max(0, 2 - q)` of the tail `n ≥ N` inside `n ≥ max(0, 2 - q)`. -/
def k0 (q : ℤ) : ℕ := triN q - stableN0 q

theorem stableN0_add_k0 (q : ℤ) : stableN0 q + k0 q = triN q := by
  unfold k0 triN stableN0; omega

/-- The tail inclusion `k ↦ k₀ + k`. -/
def shiftF (q : ℤ) : ℕ ⥤ ℕ := (show Monotone (fun k : ℕ => k0 q + k) from
  fun _ _ h => Nat.add_le_add_left h _).functor

instance (q : ℤ) : IsFiltered (Tq q) := isFiltered_of_directed_le_nonempty _

/-- **The diagonal is final.** -/
instance diag_final (q : ℤ) : (diag q).Final :=
  Functor.final_of_exists_of_isFiltered _
    (fun p => ⟨p.1.2 - triN q, ⟨homOfLE (by
      have := p.2.1; have := p.2.2
      exact ⟨by change p.1.1 ≤ triN q + (p.1.2 - triN q); omega,
        by change p.1.2 ≤ triN q + (p.1.2 - triN q); omega⟩)⟩⟩)
    (fun {_ c} _ _ => ⟨c, 𝟙 _, Subsingleton.elim _ _⟩)

/-- **The tail `n ≥ N` is final in `n ≥ max(0, 2 - q)`.** -/
instance shiftF_final (q : ℤ) : (shiftF q).Final :=
  Functor.final_of_exists_of_isFiltered _
    (fun k => ⟨k, ⟨homOfLE (by change k ≤ k0 q + k; omega)⟩⟩)
    (fun {_ c} _ _ => ⟨c, 𝟙 _, Subsingleton.elim _ _⟩)

/-! ### The diagonal restriction is the original stable diagram -/

variable (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}) (q : ℤ)

/-- `π_{d+2}(|Eₙ|, *)`, the index-defined objects of the stable diagram. -/
abbrev stObj (n d : ℕ) : AddCommGrpCat.{u} := triObj E n d 0

/-- The original stable transition `π_{d+2}(|Eₙ|) → π_{d+3}(|Eₙ₊₁|)`. -/
def stStep (n d : ℕ) : stObj E n d ⟶ stObj E (n + 1) (d + 1) :=
  AddCommGrpCat.ofHom (E.suspHom n d).toAdditive

theorem stableDiagram_obj_eq (j : ℕ) :
    (E.stableDiagram q).obj j = stObj E (stableN0 q + j) (stableS0 q + j) := rfl

theorem sStep_sigmaStep_zero (n d : ℕ) :
    sStep E n d 0 ≫ sigmaStep E n (d + 1) 0 = stStep E n d := by
  ext x
  induction x using Additive.rec with | _ x => ?_
  induction x using Quotient.inductionOn with | h p => rfl

theorem diag_aux (n d k d' k' n₂ s₂ : ℕ) (ek : k = 0) (ed : d' = d + 1) (ek' : k' = 0)
    (en : n₂ = n) (es : s₂ = d) {X Y : AddCommGrpCat.{u}}
    (a : triObj E n (d + 1) (k + 1) = X) (b : X = triObj E n d' (k' + 1))
    (c : triObj E (n + 1) d' k' = Y) (e₁ : Y = stObj E (n₂ + 1) (s₂ + 1))
    (e₀ : triObj E n d k = stObj E n₂ s₂) :
    ((sStep E n d k ≫ eqToHom a) ≫ (eqToHom b ≫ sigmaStep E n d' k') ≫ eqToHom c) ≫ eqToHom e₁ =
      eqToHom e₀ ≫ stStep E n₂ s₂ := by
  subst ek ed ek' en es b c
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact sStep_sigmaStep_zero E _ _

theorem path_one_one (n m : ℕ) (hn : triN q ≤ n) (hm : n ≤ m) (h : n + 1 ≤ m + 1) :
    path E q n m hn hm 1 1 h = mTrans E q n m hn hm ≫ nTrans E q n (m + 1) (by omega) := by
  simp [path, mIter, nIter]

theorem diag_path_aux (m : ℕ) (hm : triN q ≤ m) (i j n₂ s₂ : ℕ) (ei : i = 1) (ej : j = 1)
    (en : n₂ = m) (es : s₂ = triDeg q m) (h : m + i ≤ m + j) {X : AddCommGrpCat.{u}}
    (c : triG E q (m + i) (m + j) = X) (e₁ : X = stObj E (n₂ + 1) (s₂ + 1))
    (e₀ : triG E q m m = stObj E n₂ s₂) :
    (path E q m m hm le_rfl i j h ≫ eqToHom c) ≫ eqToHom e₁ = eqToHom e₀ ≫ stStep E n₂ s₂ := by
  subst ei ej
  rw [path_one_one]
  obtain ⟨h1, e1⟩ : ∃ h : triObj E m (triDeg q m + 1) (m - m + 1) = triG E q m (m + 1),
      mTrans E q m m hm le_rfl = sStep E m (triDeg q m) (m - m) ≫ eqToHom h :=
    ⟨by unfold triG; rw [triDeg_succ hm]; congr 1; omega, rfl⟩
  obtain ⟨h2, e2⟩ : ∃ h : triG E q m (m + 1) =
      triObj E m (triDeg q (m + 1)) (m + 1 - (m + 1) + 1),
      nTrans E q m (m + 1) (by omega) = eqToHom h ≫
        sigmaStep E m (triDeg q (m + 1)) (m + 1 - (m + 1)) :=
    ⟨by unfold triG; congr 1; omega, rfl⟩
  rw [e1, e2]
  exact diag_aux E m (triDeg q m) (m - m) (triDeg q (m + 1)) (m + 1 - (m + 1)) n₂ s₂
    (Nat.sub_self _) (triDeg_succ hm) (Nat.sub_self _) en es h1 h2 c e₁ e₀

/-- The identification of the diagonal group with the stable-diagram group. -/
theorem diagObjEq (k : ℕ) :
    (triFunctor E q).obj ((diag q).obj k) = (shiftF q ⋙ E.stableDiagram q).obj k := by
  change triObj E (triN q + k) (triDeg q (triN q + k)) (triN q + k - (triN q + k)) =
    stObj E (stableN0 q + (k0 q + k)) (stableS0 q + (k0 q + k))
  have h1 : triN q + k - (triN q + k) = 0 := Nat.sub_self _
  have h2 : stableN0 q + (k0 q + k) = triN q + k := by rw [← Nat.add_assoc, stableN0_add_k0]
  have h3 : stableS0 q + (k0 q + k) = triDeg q (triN q + k) := by
    have := stableN0_add_k0 q
    unfold stableS0 triDeg k0 triN stableN0 at *; omega
  rw [h1, h2, h3]

/-- **On the diagonal the triangular transition is the original stable transition.** -/
theorem diag_square (k : ℕ) :
    (diag q ⋙ triFunctor E q).map (homOfLE (Nat.le_add_right k 1)) ≫
        eqToHom (diagObjEq E q (k + 1)) =
      eqToHom (diagObjEq E q k) ≫
        (shiftF q ⋙ E.stableDiagram q).map (homOfLE (Nat.le_add_right k 1)) := by
  have hs : (shiftF q ⋙ E.stableDiagram q).map (homOfLE (Nat.le_add_right k 1)) =
      stStep E (stableN0 q + (k0 q + k)) (stableS0 q + (k0 q + k)) :=
    E.stableDiagram_map_succ q (k0 q + k)
  rw [hs]
  change triTrans E q (leOfHom ((diag q).map (homOfLE (Nat.le_add_right k 1)))) ≫ _ = _
  rw [triTrans_eq_path]
  exact diag_path_aux E q (triN q + k) (Nat.le_add_right _ _) _ _ _ _
    (by change triN q + (k + 1) - (triN q + k) = 1; omega)
    (by change triN q + (k + 1) - (triN q + k) = 1; omega)
    (by show stableN0 q + (k0 q + k) = triN q + k; rw [← Nat.add_assoc, stableN0_add_k0])
    (by
      show stableS0 q + (k0 q + k) = triDeg q (triN q + k)
      have := stableN0_add_k0 q; unfold stableS0 triDeg k0 triN stableN0 at *; omega) _ _ _ _

/-- **The diagonal restriction of the triangular diagram is the tail of the original stable
diagram**, by the index identifications. -/
def diagIso : diag q ⋙ triFunctor E q ≅ shiftF q ⋙ E.stableDiagram q :=
  have : ∀ k, IsIso ((NatTrans.ofSequence (F := diag q ⋙ triFunctor E q)
      (G := shiftF q ⋙ E.stableDiagram q) (fun k => eqToHom (diagObjEq E q k))
      (diag_square E q)).app k) := fun k => by
    rw [NatTrans.ofSequence_app]; infer_instance
  have : IsIso (NatTrans.ofSequence (F := diag q ⋙ triFunctor E q)
      (G := shiftF q ⋙ E.stableDiagram q) (fun k => eqToHom (diagObjEq E q k))
      (diag_square E q)) :=
    NatIso.isIso_of_isIso_app _
  asIso (NatTrans.ofSequence (fun k => eqToHom (diagObjEq E q k)) (diag_square E q))

theorem diagIso_hom_app (k : ℕ) : (diagIso E q).hom.app k = eqToHom (diagObjEq E q k) := rfl

/-! ### The isomorphism -/

/-- The composite `colim_{T_q} ≅ colim_ℕ (diag) ≅ colim_ℕ (tail) ≅ colim_ℕ (stable diagram)`. -/
def triColimIso' : colimit (triFunctor E q) ≅ colimit (E.stableDiagram q) :=
  (Functor.Final.colimitIso (diag q) (triFunctor E q)).symm ≪≫
    HasColimit.isoOfNatIso (diagIso E q) ≪≫ Functor.Final.colimitIso (shiftF q) (E.stableDiagram q)

/-- **`colim_{T_q} G_q(E) ≅ π_q^{seq}(E)`.** -/
def triColimIso : colimit (triFunctor E q) ≅ E.stableHomotopyGroup q := triColimIso' E q

/-- The diagonal index above `p`. -/
def diagIdx (p : Tq q) : ℕ := p.1.2 - triN q

theorem le_diag (p : Tq q) : p ≤ (diag q).obj (diagIdx q p) := by
  have := p.2.1; have := p.2.2
  exact ⟨by change p.1.1 ≤ triN q + (p.1.2 - triN q); omega,
    by change p.1.2 ≤ triN q + (p.1.2 - triN q); omega⟩

theorem ι_diag_triColimIso_hom (k : ℕ) :
    colimit.ι (triFunctor E q) ((diag q).obj k) ≫ (triColimIso E q).hom =
      eqToHom (diagObjEq E q k) ≫ colimit.ι (E.stableDiagram q) (k0 q + k) := by
  change colimit.ι (triFunctor E q) ((diag q).obj k) ≫ (triColimIso' E q).hom = _
  simp only [triColimIso', Iso.trans_hom, Iso.symm_hom]
  rw [Functor.Final.ι_colimitIso_inv_assoc, HasColimit.isoOfNatIso_ι_hom_assoc,
    Functor.Final.ι_colimitIso_hom, diagIso_hom_app]
  rfl

/-- **Formula on representatives**: `[n, m, a]` goes to the class, at stable level `m`, of the
image of `a` along the triangular transitions to the diagonal `(m, m)`. -/
theorem ι_triColimIso_hom (p : Tq q) :
    colimit.ι (triFunctor E q) p ≫ (triColimIso E q).hom =
      triTrans E q (le_diag q p) ≫ eqToHom (diagObjEq E q (diagIdx q p)) ≫
        colimit.ι (E.stableDiagram q) (k0 q + diagIdx q p) := by
  rw [← colimit.w (triFunctor E q) (homOfLE (le_diag q p)), Category.assoc,
    ι_diag_triColimIso_hom]
  rfl

/-! ### Naturality: exactly the original spectrum-map homomorphisms -/

variable {E} {E' : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}} (f : E ⟶ E')

theorem triObjMap_level_aux (n d n' s' : ℕ) (en : n = n') (es : d = s')
    (h : triObj E n d 0 = stObj E n' s') (h' : triObj E' n d 0 = stObj E' n' s') :
    triObjMap f n d 0 ≫ eqToHom h' =
      eqToHom h ≫ AddCommGrpCat.ofHom (levelHom f n' s').toAdditive := by
  subst en es
  simp only [eqToHom_refl, Category.comp_id]
  ext x
  induction x using Additive.rec with | _ x => ?_
  induction x using Quotient.inductionOn with | h p => rfl

theorem diagIso_natural (k : ℕ) :
    (triNat f q).app ((diag q).obj k) ≫ eqToHom (diagObjEq E' q k) =
      eqToHom (diagObjEq E q k) ≫ (stableDiagramMap f q).app (k0 q + k) := by
  change triObjMap f (triN q + k) (triDeg q (triN q + k)) (triN q + k - (triN q + k)) ≫ _ = _
  have h1 : triN q + k - (triN q + k) = 0 := Nat.sub_self _
  have key : ∀ (j : ℕ) (ej : j = 0) (h : triObj E (triN q + k) (triDeg q (triN q + k)) j =
        stObj E (stableN0 q + (k0 q + k)) (stableS0 q + (k0 q + k)))
      (h' : triObj E' (triN q + k) (triDeg q (triN q + k)) j =
        stObj E' (stableN0 q + (k0 q + k)) (stableS0 q + (k0 q + k))),
      triObjMap f (triN q + k) (triDeg q (triN q + k)) j ≫ eqToHom h' =
        eqToHom h ≫ (stableDiagramMap f q).app (k0 q + k) := by
    intro j ej h h'
    subst ej
    exact triObjMap_level_aux f _ _ _ _ (by rw [← Nat.add_assoc, stableN0_add_k0])
      (by have := stableN0_add_k0 q; unfold stableS0 triDeg k0 triN stableN0 at *; omega) h h'
  exact key _ h1 _ _

/-- **Naturality**: under `triColimIso`, the triangular colimit map of `f` is exactly the
original `π_q^{seq}(f) = stableHomotopyGroupMap f q`. -/
theorem triColimIso_natural :
    (triColimIso E q).hom ≫ stableHomotopyGroupMap f q = colimMap (triNat f q) ≫ (triColimIso E' q).hom := by
  apply colimit.hom_ext
  intro p
  have A := ι_triColimIso_hom E q p
  have B := ι_triColimIso_hom E' q p
  have C := triTrans_natural f q (le_diag q p)
  have D := diagIso_natural q f (diagIdx q p)
  have F := ι_colimMap (stableDiagramMap f q) (k0 q + diagIdx q p)
  have G := ι_colimMap (triNat f q) p
  calc colimit.ι (triFunctor E q) p ≫ (triColimIso E q).hom ≫ stableHomotopyGroupMap f q
      = (colimit.ι (triFunctor E q) p ≫ (triColimIso E q).hom) ≫ stableHomotopyGroupMap f q :=
        (Category.assoc _ _ _).symm
    _ = (triTrans E q (le_diag q p) ≫ eqToHom (diagObjEq E q (diagIdx q p)) ≫
          (stableDiagramMap f q).app (k0 q + diagIdx q p) ≫
            colimit.ι (E'.stableDiagram q) (k0 q + diagIdx q p) :
              (triFunctor E q).obj p ⟶ E'.stableHomotopyGroup q) := by
        exact (congrArg (· ≫ stableHomotopyGroupMap f q) A).trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) F))))
    _ = ((triTrans E q (le_diag q p) ≫ (triNat f q).app ((diag q).obj (diagIdx q p))) ≫
          eqToHom (diagObjEq E' q (diagIdx q p)) ≫
            colimit.ι (E'.stableDiagram q) (k0 q + diagIdx q p) :
              (triFunctor E q).obj p ⟶ E'.stableHomotopyGroup q) := by
        exact Eq.symm ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) D)).trans (Category.assoc _ _ _))))
    _ = (((triNat f q).app p ≫ triTrans E' q (le_diag q p)) ≫
          eqToHom (diagObjEq E' q (diagIdx q p)) ≫
            colimit.ι (E'.stableDiagram q) (k0 q + diagIdx q p) :
              (triFunctor E q).obj p ⟶ E'.stableHomotopyGroup q) :=
        congrArg (· ≫ _) C
    _ = (triNat f q).app p ≫ colimit.ι (triFunctor E' q) p ≫ (triColimIso E' q).hom := by
        exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) B.symm)
    _ = colimit.ι (triFunctor E q) p ≫ colimMap (triNat f q) ≫ (triColimIso E' q).hom := by
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) G.symm).trans
          (Category.assoc _ _ _))

end StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit
