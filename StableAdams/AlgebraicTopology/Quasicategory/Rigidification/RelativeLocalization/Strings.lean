module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.CubeWeight
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.FreeFactorLocalization
public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.DegreewiseLocalization
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.CubeFiltration
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Strings of the degreewise localization `S(𝔖K, 𝔖L)`

For a monomorphism `i : L ⟶ K` and a degree `q`, the level category `𝔖K_q` is free on the normal
beads (`phiF`/`psiF`), the `L`-beads generating the marked subcategory `markLq i q`.
Through the string category `SC` of the free pair we get:

* `Th q : 𝔖K_q[markLq⁻¹] ⥤ LC`, `Th' q` its inverse, and **`strF q = Th ⋙ Psi`**, a faithful
  functor to strings (`strF_inj`);
* `lets g` (the `E`-letters of the string of `g`), `μS g` (the total cube dimension of its
  letters);
* `μS_Q`: `μS (ℓ f) = muL (normal form of f)`; `lets_Q_nil`: `ℓ f` is letter-free iff `f` is an
  `L`-word; `strF_rz_single`: the string of a normal bead not in `L` is the one-letter string;
* **`μS_face`**, **`letterFree_face`**: faces and degeneracies (`Lop`) do not raise `μS` and
  preserve letter-freeness (generation of the localization by `ℓ` and inverses).
-/

open CategoryTheory Limits Opposite MonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration

open _root_.SSet StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair
  StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF
  StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord

variable {K L : SSet.{u}} (i : L ⟶ K) (q : ℕ)

lemma Th_inv : (markLq i q).IsInvertedBy (psiF ⋙ (WM (Mx i q) (Ex i q)).Q) :=
  fun _ _ f hf => MorphismProperty.Q_inverts _ _ (psiF_rel f hf)

lemma Th'_inv : (WM (Mx i q) (Ex i q)).IsInvertedBy (phiF ⋙ (markLq i q).Q) :=
  fun _ _ p hp => MorphismProperty.Q_inverts _ _ (phiF_rel p hp)

/-- `𝔖K_q[markLq⁻¹] ⥤ Path(Mx ⊔ Ex)[Mx⁻¹]`. -/
def Th : (markLq i q).Localization ⥤ LC (Mx i q) (Ex i q) :=
  Localization.Construction.lift _ (Th_inv i q)

/-- `Path(Mx ⊔ Ex)[Mx⁻¹] ⥤ 𝔖K_q[markLq⁻¹]`. -/
def Th' : LC (Mx i q) (Ex i q) ⥤ (markLq i q).Localization :=
  Localization.Construction.lift _ (Th'_inv i q)

lemma Th_Th' : Th i q ⋙ Th' i q = 𝟭 _ := by
  refine Localization.Construction.uniq _ _ ?_
  rw [← Functor.assoc, Th, Localization.Construction.fac, Functor.assoc, Th',
    Localization.Construction.fac, ← Functor.assoc, psiF_phiF, Functor.id_comp, Functor.comp_id]

lemma Th'_Th : Th' i q ⋙ Th i q = 𝟭 _ := by
  refine Localization.Construction.uniq _ _ ?_
  rw [← Functor.assoc, Th', Localization.Construction.fac, Functor.assoc, Th,
    Localization.Construction.fac, ← Functor.assoc, phiF_psiF, Functor.id_comp, Functor.comp_id]

/-- **The string of a morphism of `𝔖K_q[markLq⁻¹]`.** -/
def strF : (markLq i q).Localization ⥤ SC (Mx i q) (Ex i q) := Th i q ⋙ Psi _ _

lemma faithful_of_comp_id {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {G : D ⥤ C}
    (h : F ⋙ G = 𝟭 C) : F.Faithful := by
  have : (F ⋙ G).Faithful := h ▸ (inferInstance : (𝟭 C).Faithful)
  exact Functor.Faithful.of_comp F G

instance Th_faithful : (Th i q).Faithful := faithful_of_comp_id (Th_Th' i q)

instance Psi_faithful : (Psi (Mx i q) (Ex i q)).Faithful := faithful_of_comp_id (Psi_Ev)

instance strF_faithful : (strF i q).Faithful := by unfold strF; infer_instance

variable {i q}

/-- **Strings determine morphisms.** -/
lemma strF_inj {X Y : (markLq i q).Localization} {g g' : X ⟶ Y}
    (h : (strF i q).map g = (strF i q).map g') : g = g' := (strF i q).map_injective h

/-- The letters of a morphism. -/
def lets {X Y : (markLq i q).Localization} (g : X ⟶ Y) : List (Ltr (Ex i q)) :=
  ((strF i q).map g).1

lemma lets_comp {X Y Z : (markLq i q).Localization} (g : X ⟶ Y) (h : Y ⟶ Z) :
    lets (g ≫ h) = lets h ++ lets g := by
  unfold lets; rw [CategoryTheory.Functor.map_comp]; rfl

lemma lets_id (X : (markLq i q).Localization) : lets (𝟙 X) = [] := by
  unfold lets; rw [CategoryTheory.Functor.map_id]; rfl

lemma lets_iso {X Y : (markLq i q).Localization} (e : X ≅ Y) : lets e.hom = [] ∧ lets e.inv = [] := by
  have h := lets_comp e.hom e.inv
  rw [e.hom_inv_id, lets_id] at h
  exact (List.append_eq_nil_iff.1 h.symm).symm

/-- Total cube dimension of a list of letters. -/
def mS (σ : List (Ltr (Ex i q))) : ℕ := (σ.map fun l => l.2.2.1.m).sum

lemma mS_append (σ τ : List (Ltr (Ex i q))) : mS (σ ++ τ) = mS σ + mS τ := by
  unfold mS; rw [List.map_append, List.sum_append]

/-- **The measure of a morphism of `𝔖K_q[markLq⁻¹]`.** -/
def μS {X Y : (markLq i q).Localization} (g : X ⟶ Y) : ℕ := mS (lets g)

lemma μS_comp {X Y Z : (markLq i q).Localization} (g : X ⟶ Y) (h : Y ⟶ Z) :
    μS (g ≫ h) = μS g + μS h := by
  unfold μS; rw [lets_comp, mS_append, Nat.add_comm]

/-! ### Strings of paths -/

lemma Phi_cons {a b c : MEQ (Mx i q) (Ex i q)} (p : Quiver.Path a b) (e : b ⟶ c) :
    (Phi (Mx i q) (Ex i q)).map (p.cons e) =
      (Phi (Mx i q) (Ex i q)).map p ≫ (phiQ (Mx i q) (Ex i q)).map e :=
  Paths.lift_cons _ _ _

lemma mS_Phi {a b : MEQ (Mx i q) (Ex i q)} (p : Quiver.Path a b) :
    mS ((Phi (Mx i q) (Ex i q)).map p).1 = muL i (pl p) ∧
      (((Phi (Mx i q) (Ex i q)).map p).1 = [] ↔ ∀ b' ∈ pl p, InL i b') := by
  induction p with
  | nil => exact ⟨rfl, ⟨fun _ b' hb' => absurd hb' List.not_mem_nil, fun _ => rfl⟩⟩
  | cons p e ih =>
    rw [Phi_cons]
    change mS (((phiQ (Mx i q) (Ex i q)).map e).1 ++ ((Phi _ _).map p).1) = muL i (pl p ++ [lb e]) ∧
      (((phiQ (Mx i q) (Ex i q)).map e).1 ++ ((Phi _ _).map p).1 = [] ↔
        ∀ b' ∈ pl p ++ [lb e], InL i b')
    rw [mS_append, muL_append]
    rcases e with m | e
    · change mS [] + _ = _ + muL i [m.1] ∧ ([] ++ _ = [] ↔ _)
      have hm : muL i [m.1] = 0 := muL_eq_zero_of i (fun b' hb' => by
        rw [List.mem_singleton.1 hb']; exact m.2.2.1)
      rw [hm, ih.1]
      refine ⟨by simp [mS], ?_⟩
      rw [List.nil_append, ih.2]
      constructor
      · intro h b' hb'
        rcases List.mem_append.1 hb' with h' | h'
        · exact h b' h'
        · rw [List.mem_singleton.1 h']; exact m.2.2.1
      · intro h b' hb'; exact h b' (List.mem_append_left _ hb')
    · change mS [(⟨_, _, e⟩ : Ltr (Ex i q))] + _ = _ + muL i [e.1] ∧
        ([(⟨_, _, e⟩ : Ltr (Ex i q))] ++ _ = [] ↔ _)
      have he : muL i [e.1] = e.1.m := by
        rw [muL_cons, muL_nil]; simp [e.2.2.1]
      rw [he, ih.1]
      refine ⟨by simp [mS]; omega, ?_⟩
      constructor
      · intro h; exact absurd h (by simp)
      · intro h
        exact absurd (h e.1 (List.mem_append_right _ (List.mem_singleton.2 rfl))) e.2.2.1

variable (i q) in
lemma strF_Q {X Y : Deg (RigS K) q} (f : X ⟶ Y) :
    (strF i q).map ((markLq i q).Q.map f) = (Phi (Mx i q) (Ex i q)).map ((psiF (i := i)).map f) := by
  change (Psi _ _).map ((Localization.Construction.lift _ (Th_inv i q)).map
    ((markLq i q).Q.map f)) = _
  rw [lift_map_Q]
  change (Localization.Construction.lift (Phi (Mx i q) (Ex i q)) Phi_inverts).map
    ((WM (Mx i q) (Ex i q)).Q.map ((psiF (i := i)).map f)) = _
  rw [lift_map_Q]

/-- **The measure of `ℓ f`.** -/
lemma μS_Q {X Y : Deg (RigS K) q} (f : X ⟶ Y) :
    μS ((markLq i q).Q.map f) = muL i (nfl (f : mkO K q (dv X) ⟶ mkO K q (dv Y))) := by
  unfold μS lets
  rw [strF_Q]
  have := (mS_Phi (i := i) ((psiF (i := i)).map f)).1
  rw [pl_psiF] at this
  exact this

/-- **`ℓ f` is letter-free iff `f` is an `L`-word.** -/
lemma lets_Q_nil {X Y : Deg (RigS K) q} (f : X ⟶ Y) :
    lets ((markLq i q).Q.map f) = [] ↔ ∀ b ∈ nfl (f : mkO K q (dv X) ⟶ mkO K q (dv Y)), InL i b := by
  unfold lets
  rw [strF_Q]
  have := (mS_Phi (i := i) ((psiF (i := i)).map f)).2
  rw [pl_psiF] at this
  exact this

/-- The realization of a single bead, in the level category. -/
abbrev rzD (b : NB K q) : toDeg q (ForgetEnrichment.of SSet.{u} (Rig.mk b.src)) ⟶
    toDeg q (ForgetEnrichment.of SSet.{u} (Rig.mk b.tgt)) := rz [b] b.src b.tgt ⟨rfl, rfl⟩

/-- **The string of a normal bead not in `L`** is the one-letter string. -/
lemma strF_rz_single (b : NB K q) (hn : b.Normal) (hl : ¬ InL i b) :
    (strF i q).map ((markLq i q).Q.map (rzD b)) =
      str [⟨b.src, b.tgt, ⟨b, hn, hl, rfl, rfl⟩⟩] (single _) := by
  rw [strF_Q]
  let e : @Quiver.Hom (MEQ (Mx i q) (Ex i q)) _ b.src b.tgt :=
    (Sum.inr ⟨b, hn, hl, rfl, rfl⟩ : Mx i q _ _ ⊕ Ex i q _ _)
  have h1 : (phiF (i := i) (q := q)).map e.toPath = rzD b := phiF_map (i := i) e.toPath
  have h2 : (psiF (i := i) (q := q)).map (rzD b) = e.toPath :=
    (phiF_bijective (i := i) (q := q) _ _).1 ((phiF_psiE _).trans h1.symm)
  rw [h2]
  exact Phi_eArr _

/-! ### Faces and degeneracies -/

variable [Mono i] (hs : Function.Surjective (i.app (op (SimplexCategory.mk 0))))

/-- `θ^*` on the degreewise localizations of `(𝔖K, 𝔖L)`. -/
abbrev LopL {p : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) :
    (markLq i q).Localization ⥤ (markLq i p).Localization := Lop (markL i hs) θ

lemma LopL_map_Q {p : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    {X Y : Deg (RigS K) q} (f : X ⟶ Y) :
    (LopL hs θ).map ((markLq i q).Q.map f) = (markLq i p).Q.map ((StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock.opF θ).map f) :=
  Lop_map_Q (markL i hs) θ f

lemma Lop_iso {p : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    {X Y : (markLq i q).Localization} (e : X ≅ Y) :
    lets ((LopL hs θ).map e.inv) = [] :=
  (lets_iso ((LopL hs θ).mapIso e)).2

/-- **Faces and degeneracies do not raise `μS`.** -/
theorem μS_face {p : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    {X Y : (markLq i q).Localization} (g : X ⟶ Y) :
    μS ((LopL hs θ).map g) ≤ μS g := by
  let P : MorphismProperty (markLq i q).Localization :=
    fun _ _ g => μS ((LopL hs θ).map g) ≤ μS g
  have : P.IsStableUnderComposition := ⟨fun f g hf hg => by
    change μS ((LopL hs θ).map (f ≫ g)) ≤ μS (f ≫ g)
    rw [(LopL hs θ).map_comp, μS_comp, μS_comp]
    exact Nat.add_le_add hf hg⟩
  have hP : P = ⊤ := by
    refine Localization.Construction.morphismProperty_eq_top' P (fun X Y f => ?_) (fun X Y e _ => ?_)
    · change μS ((LopL hs θ).map ((markLq i q).Q.map f)) ≤ μS ((markLq i q).Q.map f)
      have e1 : μS ((LopL hs θ).map ((markLq i q).Q.map f)) =
          muL i (nfl ((StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock.opF θ).map f :
            mkO K p (dv X) ⟶ mkO K p (dv Y))) :=
        (congrArg μS (LopL_map_Q hs θ f)).trans (μS_Q _)
      rw [e1, μS_Q]
      exact muL_face i θ (x := dv X) (y := dv Y) f
    · change μS ((LopL hs θ).map e.inv) ≤ μS e.inv
      unfold μS
      rw [Lop_iso hs θ e]
      exact Nat.zero_le _
  have : P g := by rw [hP]; trivial
  exact this

/-- **Faces and degeneracies preserve letter-freeness.** -/
theorem letterFree_face {p : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    {X Y : (markLq i q).Localization} (g : X ⟶ Y) (hg : lets g = []) :
    lets ((LopL hs θ).map g) = [] := by
  let P : MorphismProperty (markLq i q).Localization :=
    fun _ _ g => lets g = [] → lets ((LopL hs θ).map g) = []
  have : P.IsStableUnderComposition := ⟨fun f g hf hg h => by
    rw [lets_comp] at h
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 h
    rw [(LopL hs θ).map_comp, lets_comp, hf h2, hg h1]
    rfl⟩
  have hP : P = ⊤ := by
    refine Localization.Construction.morphismProperty_eq_top' P (fun X Y f => ?_) (fun X Y e _ => ?_)
    · intro h
      have e1 : lets ((LopL hs θ).map ((markLq i q).Q.map f)) =
          lets ((markLq i p).Q.map ((StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock.opF θ).map f)) :=
        congrArg lets (LopL_map_Q hs θ f)
      rw [e1, lets_Q_nil]
      rw [lets_Q_nil] at h
      exact inL_face i θ (x := dv X) (y := dv Y) f h
    · intro _
      exact Lop_iso hs θ e
  have : P g := by rw [hP]; trivial
  exact this hg

end StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration
