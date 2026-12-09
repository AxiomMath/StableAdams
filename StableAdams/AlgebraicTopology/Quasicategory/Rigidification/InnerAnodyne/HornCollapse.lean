module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.InnerAnodyne.BeadCount
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.LetterCalculus
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.FlankedWordNormalForm
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The horn part collapses; every simplex of `𝔖B(f x, f y)` is a composite

* `prepend`: precomposing `π β t` with an image under `𝔖 f` is again of the form `π β t'`;
* **`collapse`**: on the horn part `Qr x y α`, `π α` factors through a shorter list of cells
  (a cube coordinate in the cubical horn comes from `A`, `κ_of_H`);
* `letter_cases`: a letter of `𝔖B` starting at `f x` is the image of a letter of `𝔖A`, or a
  cube element `κ i c` (the reindexing relation along the characteristic maps);
* **`cover_all`**: every simplex of `𝔖B(f x, f y)` is `π β t` for some list `β` of cells.
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory

namespace StableAdams.GammaSpaceHomotopyTheory.HomwiseAnodyneRigidification

universe u

open SSet StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction
open StableAdams.SectionedFibrationClassification.Binerve (T)

namespace CellData

variable {A B : SSet.{u}} {f : A ⟶ B} (D : CellData f)

/-- Composition of simplices of homs of `𝔖A`. -/
abbrev cmpA {q : ℕ} {u v w : A _⦋0⦌} (g : (HA u v).obj (op ⦋q⦌)) (h : (HA v w).obj (op ⦋q⦌)) :
    (HA u w).obj (op ⦋q⦌) :=
  (g : mkO A q u ⟶ mkO A q v) ≫ (h : mkO A q v ⟶ mkO A q w)

lemma rigMap_cmpA {q : ℕ} {u v w : A _⦋0⦌} (g : (HA u v).obj (op ⦋q⦌)) (h : (HA v w).obj (op ⦋q⦌)) :
    ((rigMap f).map (Rig.mk u) (Rig.mk w)).app _ (cmpA g h) =
      cmpE (((rigMap f).map (Rig.mk u) (Rig.mk v)).app _ g)
        (((rigMap f).map (Rig.mk v) (Rig.mk w)).app _ h) :=
  ((rigData f).lev q).map_comp (X := mkO A q u) (Y := mkO A q v) (Z := mkO A q w) g h

lemma cmpE_assoc {q : ℕ} {u v w z : B _⦋0⦌} (g : (HB u v).obj (op ⦋q⦌)) (h : (HB v w).obj (op ⦋q⦌))
    (k : (HB w z).obj (op ⦋q⦌)) : cmpE (cmpE g h) k = cmpE g (cmpE h k) :=
  Category.assoc (W := mkO B q u) (X := mkO B q v) (Y := mkO B q w) (Z := mkO B q z) g h k

/-- **Prepending an image under `𝔖 f`.** -/
lemma prepend {q : ℕ} (β : List D.I) (x x' y : A _⦋0⦌) (w : (HA x x').obj (op ⦋q⦌))
    (t : (D.Pr x' y β).obj (op ⦋q⦌)) :
    ∃ t' : (D.Pr x y β).obj (op ⦋q⦌),
      (D.π x y β).app _ t' = cmpE (((rigMap f).map (Rig.mk x) (Rig.mk x')).app _ w)
        ((D.π x' y β).app _ t) := by
  cases β with
  | nil => exact ⟨cmpA w t, rigMap_cmpA w t⟩
  | cons i β =>
    obtain ⟨w₁, c, t₂⟩ := t
    refine ⟨((cmpA w w₁, c, t₂) : (HA x (D.s0 i) ⊗ (D.Cub i ⊗ D.Pr (D.s1 i) y β)).obj (op ⦋q⦌)), ?_⟩
    exact (congrArg (cmpE · _) (rigMap_cmpA w w₁)).trans (cmpE_assoc _ _ _)

/-- **The horn part collapses to shorter lists of cells.** -/
theorem collapse {q : ℕ} (α : List D.I) : ∀ (x y : A _⦋0⦌) (t : (D.Pr x y α).obj (op ⦋q⦌)),
    t ∈ (D.Qr x y α).obj _ →
    ∃ (β : List D.I) (_ : β.length < α.length) (t' : (D.Pr x y β).obj (op ⦋q⦌)),
      (D.π x y β).app _ t' = (D.π x y α).app _ t := by
  induction α with
  | nil => intro x y t ht; exact ht.elim
  | cons i α ih =>
    intro x y t ht
    have hq := (D.mem_Qr_cons x y i α t).1 ht
    obtain ⟨w, c, t₂⟩ := t
    rcases hq with hc | ht₂
    · obtain ⟨w'', hw''⟩ := D.κ_of_H i c hc
      obtain ⟨t', ht'⟩ := D.prepend α x (D.s1 i) y (cmpA w w'') t₂
      refine ⟨α, by simp, t', ?_⟩
      exact ht'.trans ((congrArg (cmpE · _) (rigMap_cmpA w w'')).trans ((cmpE_assoc _ _ _).trans
        (congrArg (fun z => cmpE _ (cmpE z _)) hw'')))
    · obtain ⟨β, hβ, t₃, ht₃⟩ := ih (D.s1 i) y t₂ ht₂
      refine ⟨i :: β, by simp only [List.length_cons]; omega,
        ((w, c, t₃) : (HA x (D.s0 i) ⊗ (D.Cub i ⊗ D.Pr (D.s1 i) y β)).obj (op ⦋q⦌)), ?_⟩
      exact congrArg (fun z => cmpE (((rigMap f).map (Rig.mk x) (Rig.mk (D.s0 i))).app _ w)
        (cmpE ((D.κ i).app _ c) z)) ht₃

/-! ### Letters of `𝔖B` -/

lemma z_eq {n : ℕ} (i : D.I) (z : (Δ[D.N i + 2] : SSet.{u}) _⦋n⦌) :
    z = (Δ[D.N i + 2] : SSet.{u}).map (stdSimplex.objEquiv z).op (RigidificationAdjunction.topS (D.N i + 2)) := by
  rw [topS_eq, stdSimplex.map_objEquiv_symm]
  simp

lemma χ_eq {n : ℕ} (i : D.I) (z : (Δ[D.N i + 2] : SSet.{u}) _⦋n⦌) :
    (D.χ i).app _ z = B.map (stdSimplex.objEquiv z).op (D.τ i) := by
  unfold τ
  rw [← NatTrans.naturality_apply (D.χ i)]
  exact congrArg _ (D.z_eq i z)

/-- **A letter on a cell is a letter of its top simplex** (the reindexing relation). -/
lemma gen_cell {q n : ℕ} (i : D.I) (z : (Δ[D.N i + 2] : SSet.{u}) _⦋n⦌) (a b : T.{u} n)
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌)) {x y : B _⦋0⦌}
    (h : vtx B ((D.χ i).app _ z) a = x ∧ vtx B ((D.χ i).app _ z) b = y)
    (h' : vtx B (D.τ i) ((tf (stdSimplex.objEquiv z)).obj a) = x ∧
      vtx B (D.τ i) ((tf (stdSimplex.objEquiv z)).obj b) = y) :
    gen (⟨⟨n, (D.χ i).app _ z, a, b, p⟩, h⟩ : @Quiver.Hom (Q B q) _ x y) =
      gen (⟨⟨_, D.τ i, (tf (stdSimplex.objEquiv z)).obj a, (tf (stdSimplex.objEquiv z)).obj b,
        ((tf (stdSimplex.objEquiv z)).map a b).app _ p⟩, h'⟩ : @Quiver.Hom (Q B q) _ x y) :=
  (gen_congrσ (D.χ_eq i z) p h ⟨(vtx_map _ _ a).trans h'.1, (vtx_map _ _ b).trans h'.2⟩).trans
    (gen_reidx _ (D.τ i) a b p _ h')

/-- A cube element as a letter with propositionally equal endpoints. -/
lemma κ_heq {q : ℕ} (i : D.I) (a'' b'' : T.{u} (D.N i + 2))
    (pp : (EnrichedCategory.Hom (V := SSet.{u}) a'' b'').obj (op ⦋q⦌))
    (ha : a''.as.down = 0) (hb : b''.as.down = Fin.last _) {x y : B _⦋0⦌}
    (h : vtx B (D.τ i) a'' = x ∧ vtx B (D.τ i) b'' = y) :
    ∃ c : (D.Cub i).obj (op ⦋q⦌), HEq ((D.κ i).app _ c)
      (gen (⟨⟨_, D.τ i, a'', b'', pp⟩, h⟩ : @Quiver.Hom (Q B q) _ x y)) := by
  obtain ⟨⟨a0⟩⟩ := a''
  obtain ⟨⟨b0⟩⟩ := b''
  simp only at ha hb
  subst ha hb
  exact ⟨pp, gen_heq ((D.vtx_τ i 0).symm.trans h.1) ((D.vtx_τ i _).symm.trans h.2) _ _ _⟩

/-- **Letters of `𝔖B` starting at a vertex of `A`**: images of letters of `𝔖A`, or cube
elements of cells. -/
theorem letter_cases {q : ℕ} (e : Letter B q) (x : A _⦋0⦌) (hx : e.src = f.app _ x) :
    ∃ (x' : A _⦋0⦌) (hx' : e.tgt = f.app _ x'),
      (∃ w : (HA x x').obj (op ⦋q⦌), ((rigMap f).map (Rig.mk x) (Rig.mk x')).app _ w =
        gen (⟨e, hx, hx'⟩ : @Quiver.Hom (Q B q) _ _ _)) ∨
      (∃ (i : D.I) (c : (D.Cub i).obj (op ⦋q⦌)) (_ : x = D.s0 i) (_ : x' = D.s1 i),
        HEq ((D.κ i).app _ c) (gen (⟨e, hx, hx'⟩ : @Quiver.Hom (Q B q) _ _ _))) := by
  have := D.mono
  obtain ⟨n, σ, a, b, p⟩ := e
  rcases D.cover n σ with ⟨σ', rfl⟩ | ⟨i, z, rfl⟩
  · have hxA : vtx A σ' a = x := app_inj_of_mono f _ ((vtx_push f σ' a).symm.trans hx)
    refine ⟨vtx A σ' b, vtx_push f σ' b, Or.inl ⟨gen (⟨⟨n, σ', a, b, p⟩, hxA, rfl⟩ :
      @Quiver.Hom (Q A q) _ x (vtx A σ' b)), ?_⟩⟩
    exact (rigData f).lev_gen q _
  · set θ := stdSimplex.objEquiv z with hθ
    have e0 : vtx B ((D.χ i).app _ z) a = vtx B (D.τ i) ((tf θ).obj a) := by
      rw [D.χ_eq i z]; exact vtx_map _ _ a
    have e1 : vtx B ((D.χ i).app _ z) b = vtx B (D.τ i) ((tf θ).obj b) := by
      rw [D.χ_eq i z]; exact vtx_map _ _ b
    have hxa : x = D.av i ((tf θ).obj a).as.down :=
      app_inj_of_mono f _ (hx.symm.trans (e0.trans (D.vtx_τ i _)))
    subst hxa
    refine ⟨D.av i ((tf θ).obj b).as.down, e1.trans (D.vtx_τ i _), ?_⟩
    have hg := D.gen_cell i z a b p (x := f.app _ (D.av i ((tf θ).obj a).as.down))
      (y := f.app _ (D.av i ((tf θ).obj b).as.down)) ⟨hx, e1.trans (D.vtx_τ i _)⟩
      ⟨D.vtx_τ i _, D.vtx_τ i _⟩
    by_cases hpp : ((tf θ).map a b).app _ p ∈
        (InnerHornRigidification.SB (D.hk0 i) (D.hkm i) ((tf θ).obj a) ((tf θ).obj b)).obj _
    · obtain ⟨w, hw⟩ := D.fac i _ _ _ hpp
      exact Or.inl ⟨w, hw.trans hg.symm⟩
    · have hnp : InnerHornRigidification.NP ((tf θ).obj a) ((tf θ).obj b) := by
        by_contra hn
        exact hpp (InnerHornRigidification.mem_SB_of_proper (D.hk0 i) (D.hkm i) hn _)
      obtain ⟨c, hc⟩ := D.κ_heq i _ _ (((tf θ).map a b).app _ p) hnp.1 hnp.2
        ⟨D.vtx_τ i _, D.vtx_τ i _⟩
      refine Or.inr ⟨i, c, ?_, ?_, hc.trans (heq_of_eq hg.symm)⟩
      · exact congrArg (D.av i) hnp.1
      · exact congrArg (D.av i) hnp.2

/-- **Every simplex of `𝔖B(f x, f y)` is a composite along cells.** -/
theorem cover_word {q : ℕ} (l : List (NB B q)) : ∀ (x y : A _⦋0⦌) (h : Chn (f.app _ x) (f.app _ y) l),
    ∃ (β : List D.I) (t : (D.Pr x y β).obj (op ⦋q⦌)), (D.π x y β).app _ t = rz l _ _ h := by
  have := D.mono
  induction l with
  | nil =>
    intro x y h
    obtain rfl : x = y := app_inj_of_mono f _ h
    exact ⟨[], 𝟙 (mkO A q x), ((rigData f).lev q).map_id _⟩
  | cons b l ih =>
    intro x y h
    obtain ⟨x', hx', hcase⟩ := D.letter_cases b.lt x h.1
    obtain ⟨β, t, ht⟩ := ih x' y (chn_src hx' h.2)
    have hrz : rz (b :: l) (f.app _ x) (f.app _ y) h =
        cmpE (gen (⟨b.lt, h.1, hx'⟩ : @Quiver.Hom (Q B q) _ _ _)) (rz l _ _ (chn_src hx' h.2)) := by
      change gen _ ≫ rz l b.tgt (f.app _ y) h.2 = _
      rw [rz_src hx'.symm l h.2 (chn_src hx' h.2)]
      change _ = (gen (⟨b.lt, h.1, hx'⟩ : @Quiver.Hom (Q B q) _ _ _) : mkO B q _ ⟶ mkO B q _) ≫ _
      rw [← Category.assoc, FlaggedNecklaceCategory.gen_eqToHom' _ _ hx'.symm]
      rfl
    rw [hrz]
    rcases hcase with ⟨w, hw⟩ | ⟨i, c, h0, h1, hc⟩
    · obtain ⟨t', ht'⟩ := D.prepend β x x' y w t
      exact ⟨β, t', ht'.trans (by rw [hw, ht])⟩
    · subst h0 h1
      have hid : ((rigMap f).map (Rig.mk (D.s0 i)) (Rig.mk (D.s0 i))).app (op ⦋q⦌)
          (𝟙 (mkO A q (D.s0 i)) : (HA (D.s0 i) (D.s0 i)).obj (op ⦋q⦌)) =
          (𝟙 (mkO B q (f.app _ (D.s0 i))) : (HB _ _).obj (op ⦋q⦌)) := ((rigData f).lev q).map_id _
      refine ⟨i :: β, ((𝟙 (mkO A q (D.s0 i)), c, t) :
        (HA (D.s0 i) (D.s0 i) ⊗ (D.Cub i ⊗ D.Pr (D.s1 i) y β)).obj (op ⦋q⦌)), ?_⟩
      exact ((congrArg (cmpE · _) hid).trans (Category.id_comp _)).trans
        (congrArg₂ cmpE (eq_of_heq hc) ht)

theorem cover_all {q : ℕ} (x y : A _⦋0⦌) (s : (HB (f.app _ x) (f.app _ y)).obj (op ⦋q⦌)) :
    ∃ (β : List D.I) (t : (D.Pr x y β).obj (op ⦋q⦌)), (D.π x y β).app _ t = s := by
  obtain ⟨⟨l, -, h⟩, rfl⟩ := (nfEquiv q _ _).surjective s
  exact D.cover_word l x y h

end CellData

end StableAdams.GammaSpaceHomotopyTheory.HomwiseAnodyneRigidification
