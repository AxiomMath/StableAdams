module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.EtaleRefinement
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.EtaleHomotopy.Hypercover.MatchingObjectEtale
import StableAdams.AlgebraicGeometry.Morphisms.SigmaSeparated
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Étale hypercoverings are refined by ones with separated matching maps

Let `K` be a simplicial object of `Sch/X` whose matching maps
`K_{n+1} ⟶ M_{n+1} K = (cosk_n K)_{n+1}` are étale. We construct, degree by degree, a simplicial
object `K'` of `Sch/X` with a map `K' ⟶ K`, such that `K'₀ = K₀` and every matching map of `K'` is
étale and **separated**, and surjective if those of `K` are (`exists_separated_refinement`).

Given an `n`-truncated `V` with `φ : V ⟶ K|_{≤ n}`, let `M = (cosk_n V)_{n+1}` and
`P = M ×_{M_{n+1} K} K_{n+1}`. The new term is

`V_{n+1} = ∐_{O} O`, over the open subschemes `O ⊆ P` that are separated over `M`.

Each term of `V` comes with a presentation as a coproduct of *pieces*, and every degeneracy maps
each piece isomorphically onto a piece (`PiecesOnto`). For an epimorphism `e : [n+1] ⟶ [b]`, the
map `g_e = (cone_e, K(e) ∘ φ_b) : V_b ⟶ P` is étale and a monomorphism (the degeneracy cone is
split by a face projection), hence an open immersion. So each piece `Aᵢ` of `V_b` maps
isomorphically onto an open `g_e(Aᵢ)`, which is separated over `M` since `Aᵢ ⟶ M` is a
monomorphism. The degeneracy `V_b ⟶ V_{n+1}` sends `Aᵢ` onto the summand `g_e(Aᵢ)`. The
simplicial identities among degeneracies hold because the summands are indexed by the open
subsets themselves and `g_{e ≫ t} = V(t) ≫ g_e`. The matching map `∐ O ⟶ M` is étale, and
separated as a coproduct of separated maps (`isSeparated_sigmaDesc`). It is surjective when
`P ⟶ M` is, since affine opens of `P` are among the `O`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
open StableAdams.EtaleHomotopyType.TruncMatching StableAdams.EtaleHomotopyType.RigidStep StableAdams.EtaleHomotopyType.RigidToHypercover

namespace StableAdams.EtaleHomotopyType

namespace SeparatedRefine

/-- A presentation of a scheme as a coproduct of pieces. -/
structure Pres (T : Scheme.{u}) where
  /-- The index type. -/
  I : Type u
  /-- The pieces. -/
  A : I → Scheme.{u}
  /-- The identification. -/
  iso : T ≅ ∐ A

/-- The inclusion of a piece. -/
abbrev Pres.ι {T : Scheme.{u}} (p : Pres T) (i : p.I) : p.A i ⟶ T := Sigma.ι p.A i ≫ p.iso.inv

/-- Transport of a presentation along an isomorphism. -/
def Pres.ofIso {T T' : Scheme.{u}} (e : T ≅ T') (p : Pres T') : Pres T := ⟨p.I, p.A, e ≪≫ p.iso⟩

/-- A map sends every piece isomorphically (surjectively suffices) onto a piece. -/
def PiecesOnto {T W : Scheme.{u}} (a : T ⟶ W) (p : Pres T) (q : Pres W) : Prop :=
  ∀ i, ∃ k, ∃ h : p.A i ⟶ q.A k, Function.Surjective h ∧ p.ι i ≫ a = h ≫ q.ι k

lemma piecesOnto_id {T : Scheme.{u}} (p : Pres T) : PiecesOnto (𝟙 T) p p :=
  fun i => ⟨i, 𝟙 _, fun x => ⟨x, rfl⟩, by simp⟩


lemma PiecesOnto.ofIso {T W T' W' : Scheme.{u}} {a : T ⟶ W} {a' : T' ⟶ W'} (eT : T' ≅ T)
    (eW : W' ≅ W) (h' : a' = eT.hom ≫ a ≫ eW.inv) {p : Pres T} {q : Pres W}
    (ha : PiecesOnto a p q) : PiecesOnto a' (p.ofIso eT) (q.ofIso eW) := by
  intro i
  obtain ⟨k, h, hs, hh⟩ := ha i
  refine ⟨k, h, hs, ?_⟩
  show (Sigma.ι p.A i ≫ (eT ≪≫ p.iso).inv) ≫ a' = h ≫ Sigma.ι q.A k ≫ (eW ≪≫ q.iso).inv
  have hh' := congrArg (· ≫ eW.inv) hh
  simp only [Pres.ι, Category.assoc] at hh'
  simp only [Iso.trans_inv, h', Category.assoc, Iso.inv_hom_id_assoc, hh']

variable {X : Scheme.{u}}

/-- An `n`-truncated *separated stage*: presentations of all terms such that degeneracies send
pieces onto pieces, with all terms étale over `X`. -/
structure SepStage (n : ℕ) (V : SimplicialObject.Truncated (Over X) n) where
  /-- The presentations. -/
  pres : ∀ (j : ℕ) (hj : j ≤ n), Pres (V.obj (op ⟨⦋j⦌, hj⟩)).left
  onto : ∀ (j b : ℕ) (hj : j ≤ n) (hb : b ≤ n) (e : ⦋j⦌ ⟶ ⦋b⦌), Epi e →
    PiecesOnto (tMap V (b := ⦋j⦌) (b' := ⦋b⦌) hj hb e).left (pres b hb) (pres j hj)
  etale : ∀ j, Etale (V.obj j).hom

variable {K : SimplicialObject (Over X)} {n : ℕ} {V : SimplicialObject.Truncated (Over X) n}
  (S : SepStage n V) (φ : V ⟶ (SimplicialObject.truncation n).obj K)

/-! ### The open immersions `g_e` -/

/-- `P = M ×_{M K} K_{n+1}`. -/
abbrev P := pullback (Mφ φ) (matchingHom K n)

/-- The map `g_e = (cone_e, K(e) ∘ φ_b) : V_b ⟶ P`. -/
def gE {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) : (tObj V hb).left ⟶ P φ :=
  pullback.lift (cone V hb e).left ((φ.app (op ⟨b, hb⟩)).left ≫ (Kdeg K hb e).left) (by
    rw [Category.assoc]
    exact (degen_matching_left φ hb e).symm)

@[reassoc (attr := simp)]
lemma gE_fst {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) :
    gE φ hb e ≫ pullback.fst _ _ = (cone V hb e).left := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma gE_snd {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) :
    gE φ hb e ≫ pullback.snd _ _ = (φ.app (op ⟨b, hb⟩)).left ≫ (Kdeg K hb e).left :=
  pullback.lift_snd _ _ _

lemma tMap_gE {b b' : SimplexCategory} (hb : b.len ≤ n) (hb' : b'.len ≤ n)
    (e : ⦋n + 1⦌ ⟶ b) (t : b ⟶ b') :
    (tMap V hb hb' t).left ≫ gE φ hb e = gE φ hb' (e ≫ t) := by
  apply pullback.hom_ext
  · rw [Category.assoc, gE_fst, gE_fst, ← Over.comp_left, tMap_cone]
  · rw [Category.assoc, gE_snd, gE_snd, ← Category.assoc, ← Over.comp_left,
      tMap_naturality φ hb hb' t, Over.comp_left, Category.assoc, ← Over.comp_left]
    congr 2
    exact (K.map_comp t.op e.op).symm

omit φ in
/-- Degeneracy cones of epimorphisms are split monomorphisms. -/
lemma cone_comp_π_section {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) [Epi e] :
    cone V hb e ≫ π V hb (haveI := isSplitEpi_of_epi e; section_ e) = 𝟙 _ := by
  have : IsSplitEpi e := isSplitEpi_of_epi e
  rw [cone_π, IsSplitEpi.id]
  exact tMap_id' hb

omit φ in
instance mono_cone_left {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) [Epi e] :
    Mono (cone V hb e).left :=
  have : IsSplitMono (cone V hb e).left :=
    ⟨⟨⟨(π V hb (haveI := isSplitEpi_of_epi e; section_ e)).left, by
      rw [← Over.comp_left, cone_comp_π_section]; rfl⟩⟩⟩
  inferInstance

instance mono_gE {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) [Epi e] :
    Mono (gE φ hb e) :=
  mono_of_mono_fac (gE_fst φ hb e)

lemma etale_M' (S : SepStage n V) : Etale (M V).hom := etale_cosk_obj V S.etale _

variable [Etale (matchingHom K n)]

/-- The structure map of `P`. -/
abbrev PX : P φ ⟶ X := pullback.fst (Mφ φ) (matchingHom K n) ≫ (M V).hom

lemma etale_PX (S : SepStage n V) : Etale (PX φ) := by
  have := etale_M' S
  infer_instance

/-- The piece maps `Aᵢ ⟶ V_b ⟶ P`. -/
abbrev fP {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b)
    (i : (S.pres b.len hb).I) : (S.pres b.len hb).A i ⟶ P φ :=
  (S.pres b.len hb).ι i ≫ gE φ hb e

instance etale_fP {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b)
    (i : (S.pres b.len hb).I) : Etale (fP S φ hb e i) := by
  have := S.etale (op ⟨b, hb⟩)
  have h : fP S φ hb e i ≫ PX φ = (S.pres b.len hb).ι i ≫ (tObj V hb).hom := by
    rw [fP, Category.assoc, PX, gE_fst_assoc, Over.w]
  have : Etale (fP S φ hb e i ≫ PX φ) := by rw [h]; infer_instance
  have := etale_PX φ S
  exact Etale.of_comp _ (PX φ)

instance isOpenImmersion_fP {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) [Epi e]
    (i : (S.pres b.len hb).I) : IsOpenImmersion (fP S φ hb e i) :=
  IsOpenImmersion.of_flat_of_mono _

/-! ### The new term -/

omit [Etale (matchingHom K n)] in
variable {φ} in
/-- The index set: open subschemes of `P` separated over `M`. -/
abbrev SepOpens := {O : (P φ).Opens // IsSeparated (O.ι ≫ pullback.fst (Mφ φ) (matchingHom K n))}

/-- The open `g_e(Aᵢ)`. -/
abbrev Opiece {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) [Epi e]
    (i : (S.pres b.len hb).I) : SepOpens (φ := φ) :=
  ⟨(fP S φ hb e i).opensRange, by
    have h : fP S φ hb e i ≫ pullback.fst _ _ = (S.pres b.len hb).ι i ≫ (cone V hb e).left :=
      (Category.assoc _ _ _).trans (congrArg _ (gE_fst φ hb e))
    rw [← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc, h]
    infer_instance⟩

omit [Etale (matchingHom K n)] in
/-- The new term `Q = ∐ O`. -/
abbrev Q := ∐ fun O : SepOpens (φ := φ) => (O.1 : Scheme.{u})

omit [Etale (matchingHom K n)] in
/-- `Q ⟶ P`. -/
abbrev qP : Q φ ⟶ P φ := Sigma.desc fun O => O.1.ι

/-- The new term as an object over `X`. -/
abbrev Ynew : Over X := Over.mk (qP φ ≫ PX φ)

/-- The new matching map. -/
abbrev mO : Ynew φ ⟶ M V := Over.homMk (qP φ ≫ pullback.fst _ _) (by simp [PX])

/-- The lift of a piece. -/
def lPiece {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) [Epi e]
    (i : (S.pres b.len hb).I) : (S.pres b.len hb).A i ⟶ Q φ :=
  (fP S φ hb e i).isoOpensRange.hom ≫ Sigma.ι (fun O : SepOpens (φ := φ) => (O.1 : Scheme.{u}))
    (Opiece S φ hb e i)

@[reassoc]
lemma lPiece_qP {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) [Epi e]
    (i : (S.pres b.len hb).I) : lPiece S φ hb e i ≫ qP φ = fP S φ hb e i := by
  simp only [lPiece, Category.assoc, Sigma.ι_desc, Scheme.Hom.isoOpensRange_hom_ι]

omit [Etale (matchingHom K n)] in
lemma sigma_ι_congr {T : Scheme.{u}} {O O' : SepOpens (φ := φ)} (hO : O = O') (x : T ⟶ O.1)
    (y : T ⟶ O'.1) (h : x ≫ O.1.ι = y ≫ O'.1.ι) :
    x ≫ Sigma.ι (fun O : SepOpens (φ := φ) => (O.1 : Scheme.{u})) O =
      y ≫ Sigma.ι (fun O : SepOpens (φ := φ) => (O.1 : Scheme.{u})) O' := by
  subst hO
  rw [cancel_mono] at h
  rw [h]

/-- Two pieces with the same image have the same lift. -/
lemma lPiece_ext {b b' : SimplexCategory} (hb : b.len ≤ n) (hb' : b'.len ≤ n)
    (e : ⦋n + 1⦌ ⟶ b) [Epi e] (e' : ⦋n + 1⦌ ⟶ b') [Epi e'] (i : (S.pres b.len hb).I)
    (k : (S.pres b'.len hb').I) (h : (S.pres b.len hb).A i ⟶ (S.pres b'.len hb').A k)
    (hs : Function.Surjective h) (hf : fP S φ hb e i = h ≫ fP S φ hb' e' k) :
    lPiece S φ hb e i = h ≫ lPiece S φ hb' e' k := by
  have hO : Opiece S φ hb e i = Opiece S φ hb' e' k := by
    apply Subtype.ext
    apply TopologicalSpace.Opens.ext
    change Set.range (fP S φ hb e i) = Set.range (fP S φ hb' e' k)
    rw [hf]
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨h a, (Scheme.Hom.comp_apply _ _ _).symm⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨c, rfl⟩ := hs a
      exact ⟨c, Scheme.Hom.comp_apply _ _ _⟩
  rw [lPiece, lPiece, ← Category.assoc]
  refine sigma_ι_congr φ hO _ _ ?_
  rw [Scheme.Hom.isoOpensRange_hom_ι, Category.assoc, Scheme.Hom.isoOpensRange_hom_ι, hf]

/-- The degeneracy lift on underlying schemes. -/
def liftL {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) [Epi e] :
    (tObj V hb).left ⟶ Q φ :=
  (S.pres b.len hb).iso.hom ≫ Sigma.desc (lPiece S φ hb e)

@[reassoc]
lemma ι_liftL {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) [Epi e]
    (i : (S.pres b.len hb).I) : (S.pres b.len hb).ι i ≫ liftL S φ hb e = lPiece S φ hb e i := by
  simp [Pres.ι, liftL]

@[reassoc]
lemma liftL_qP {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) [Epi e] :
    liftL S φ hb e ≫ qP φ = gE φ hb e := by
  rw [← cancel_epi (S.pres b.len hb).iso.inv]
  refine Sigma.hom_ext _ _ fun i => ?_
  rw [← Category.assoc, ← Category.assoc, ← Pres.ι, ι_liftL, lPiece_qP, fP, Category.assoc]

/-- The degeneracy lift. -/
def liftE {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) (he : Epi e) :
    tObj V hb ⟶ Ynew φ :=
  Over.homMk (liftL S φ hb e) (by
    change liftL S φ hb e ≫ qP φ ≫ PX φ = _
    rw [liftL_qP_assoc, PX, gE_fst_assoc, Over.w])

lemma liftE_mO {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) (he : Epi e) :
    liftE S φ hb e he ≫ mO φ = cone V hb e := by
  apply Over.OverMorphism.ext
  change liftL S φ hb e ≫ qP φ ≫ pullback.fst _ _ = _
  rw [liftL_qP_assoc, gE_fst]

lemma liftE_epi {b b' : SimplexCategory} (hb : b.len ≤ n) (hb' : b'.len ≤ n)
    (e : ⦋n + 1⦌ ⟶ b) (he : Epi e) (t : b ⟶ b') (ht : Epi t) :
    liftE S φ hb' (e ≫ t) (epi_comp e t) = tMap V hb hb' t ≫ liftE S φ hb e he := by
  apply Over.OverMorphism.ext
  change liftL S φ hb' (e ≫ t) = (tMap V hb hb' t).left ≫ liftL S φ hb e
  rw [← cancel_epi (S.pres b'.len hb').iso.inv]
  refine Sigma.hom_ext _ _ fun i => ?_
  rw [← Category.assoc, ← Pres.ι, ι_liftL, ← Category.assoc, ← Category.assoc, ← Pres.ι]
  obtain ⟨k, h, hs, hh⟩ := S.onto b.len b'.len hb hb' t ht i
  change (S.pres b'.len hb').ι i ≫ (tMap V hb hb' t).left = h ≫ (S.pres b.len hb).ι k at hh
  rw [hh, Category.assoc, ι_liftL]
  refine lPiece_ext S φ hb' hb (e ≫ t) e i k h hs ?_
  rw [fP, fP, ← tMap_gE φ hb hb' e t, ← Category.assoc, hh, Category.assoc]

lemma liftE_m_π {a b : SimplexCategory} (ha : a.len ≤ n) (hb : b.len ≤ n)
    (e : ⦋n + 1⦌ ⟶ b) (he : Epi e) (β : a ⟶ ⦋n + 1⦌) :
    liftE S φ hb e he ≫ mO φ ≫ π V ha β = tMap V ha hb (β ≫ e) := by
  rw [← Category.assoc, liftE_mO, cone_π]

/-- **The one-step extension data.** -/
def data : OneStep.Data V where
  M := M V
  π hb β := π V hb β
  π_nat hb hb' t β := π_nat V hb hb' t β
  Y := Ynew φ
  m := mO φ
  lift hb e he := liftE S φ hb e he
  lift_epi hb hb' e he t ht := liftE_epi S φ hb hb' e he t ht
  lift_m ha hb e he β := liftE_m_π S φ ha hb e he β
/-! ### The map to `K` -/

/-- The new component of the map to `K`. -/
def psi : Ynew φ ⟶ K.obj (op ⦋n + 1⦌) :=
  Over.homMk (qP φ ≫ pullback.snd _ _) (by
    have hw := Over.w (((SimplicialObject.coskAdj n).unit.app K).app (op ⦋n + 1⦌))
    have hM := Over.w ((coskMap φ).app (op ⦋n + 1⦌))
    change (qP φ ≫ pullback.snd _ _) ≫ (K.obj (op ⦋n + 1⦌)).hom =
      qP φ ≫ pullback.fst _ _ ≫ (M V).hom
    have e1 : (qP φ ≫ pullback.snd _ _) ≫ (K.obj (op ⦋n + 1⦌)).hom =
        (qP φ ≫ pullback.snd _ _) ≫ matchingHom K n ≫ _ := congrArg _ hw.symm
    rw [e1, Category.assoc]
    rw [← Category.assoc (pullback.snd _ _), ← pullback.condition, Category.assoc]
    exact congrArg (fun z => qP φ ≫ pullback.fst _ _ ≫ z) hM)

omit [Etale (matchingHom K n)] in
lemma psi_unit : psi φ ≫ ((SimplicialObject.coskAdj n).unit.app K).app (op ⦋n + 1⦌) =
    mO φ ≫ (coskMap φ).app (op ⦋n + 1⦌) := by
  apply Over.OverMorphism.ext
  change (qP φ ≫ pullback.snd _ _) ≫ matchingHom K n = (qP φ ≫ pullback.fst _ _) ≫ Mφ φ
  rw [Category.assoc, Category.assoc, pullback.condition]

lemma psi_face {b : SimplexCategory} (hb : b.len ≤ n) (β : b ⟶ ⦋n + 1⦌) :
    psi φ ≫ OneStep.Data.Wm (W := (SimplicialObject.truncation (n + 1)).obj K)
      (by omega) le_rfl β =
      (data S φ).m ≫ (data S φ).π hb β ≫ OneStep.Data.φa φ hb := by
  have h1 := coskAdj_unit_π K hb β
  have h2 := coskMap_π φ (m := ⦋n + 1⦌) hb β
  change psi φ ≫ K.map β.op = mO φ ≫ π V hb β ≫ φ.app (op ⟨b, hb⟩)
  exact (congrArg (psi φ ≫ ·) h1.symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ π _ hb β) (psi_unit φ)).trans ((Category.assoc _ _ _).trans
      (congrArg (mO φ ≫ ·) h2))))

lemma psi_degen {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) (he : Epi e) :
    (data S φ).lift hb e he ≫ psi φ = OneStep.Data.φa φ hb ≫
      OneStep.Data.Wm (W := (SimplicialObject.truncation (n + 1)).obj K) le_rfl (by omega) e := by
  change liftE S φ hb e he ≫ psi φ = φ.app (op ⟨b, hb⟩) ≫ Kdeg K hb e
  apply Over.OverMorphism.ext
  change liftL S φ hb e ≫ qP φ ≫ pullback.snd _ _ = (φ.app (op ⟨b, hb⟩)).left ≫ (Kdeg K hb e).left
  rw [liftL_qP_assoc, gE_snd]

/-- The extension. -/
abbrev Z : SimplicialObject.Truncated (Over X) (n + 1) := (data S φ).extend

/-- **The extended map to `K`.** -/
def φnext : Z S φ ⟶ (SimplicialObject.truncation (n + 1)).obj K :=
  (data S φ).extendHom (W := (SimplicialObject.truncation (n + 1)).obj K) φ (psi φ)
    (fun hb β => psi_face S φ hb β) (fun hb e he => psi_degen S φ hb e he)

lemma trunc_φnext :
    (SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).map (φnext S φ) =
      eqToHom (data S φ).trunc_extend ≫ φ :=
  (data S φ).trunc_map_extendHom (W := (SimplicialObject.truncation (n + 1)).obj K)
    φ (psi φ) (fun hb β => psi_face S φ hb β) (fun hb e he => psi_degen S φ hb e he)

/-! ### The extended stage -/

omit [Etale (matchingHom K n)] in
/-- The presentation of the new term. -/
def topPres : Pres (Q φ) := ⟨SepOpens (φ := φ), fun O => O.1, Iso.refl _⟩

/-- The presentations of the extension. -/
def presZ (j : ℕ) (hj : j ≤ n + 1) : Pres ((Z S φ).obj (op ⟨⦋j⦌, hj⟩)).left :=
  if h : j ≤ n then (S.pres j h).ofIso (eqToIso (congrArg Over.left ((data S φ).objE_low h)))
  else (topPres φ).ofIso (eqToIso (congrArg Over.left ((data S φ).objE_top h)))

lemma presZ_low (j : ℕ) (hj : j ≤ n + 1) (h : j ≤ n) : presZ S φ j hj =
    (S.pres j h).ofIso (eqToIso (congrArg Over.left ((data S φ).objE_low h))) := by
  simp only [presZ, h, ↓reduceDIte]; rfl

lemma presZ_top : presZ S φ (n + 1) le_rfl =
    (topPres φ).ofIso (eqToIso (congrArg Over.left ((data S φ).objE_top (k := n + 1) (by omega)))) := by
  simp only [presZ, show ¬ n + 1 ≤ n by omega, ↓reduceDIte]; rfl

lemma liftL_onto {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) [Epi e] :
    PiecesOnto (liftL S φ hb e) (S.pres b.len hb) (topPres φ) := by
  intro i
  refine ⟨Opiece S φ hb e i, (fP S φ hb e i).isoOpensRange.hom,
    ((fP S φ hb e i).isoOpensRange.hom).surjective, ?_⟩
  rw [ι_liftL]
  simp [lPiece, topPres, Pres.ι]

lemma Z_onto (j b : ℕ) (hj : j ≤ n + 1) (hb : b ≤ n + 1) (e : ⦋j⦌ ⟶ ⦋b⦌) (he : Epi e) :
    PiecesOnto (tMap (Z S φ) (b := ⦋j⦌) (b' := ⦋b⦌) hj hb e).left (presZ S φ b hb)
      (presZ S φ j hj) := by
  have := he
  have hbj : b ≤ j := SimplexCategory.le_of_epi e
  rcases Nat.lt_or_ge n j with hj' | hj'
  · obtain rfl : j = n + 1 := by omega
    rcases Nat.lt_or_ge n b with hb' | hb'
    · obtain rfl : b = n + 1 := by omega
      obtain rfl := SimplexCategory.eq_id_of_epi e
      rw [tMap_id', Over.id_left]
      exact piecesOnto_id _
    · have hmap : tMap (Z S φ) (b := ⦋n + 1⦌) (b' := ⦋b⦌) le_rfl hb e =
          eqToHom ((data S φ).objE_low hb') ≫ liftE S φ (b := ⦋b⦌) hb' e he ≫
            eqToHom (data S φ).extend_obj_top.symm :=
        (data S φ).extend_map_low_top (b := ⦋b⦌) hb' e
      rw [presZ_low S φ b hb hb', presZ_top]
      refine PiecesOnto.ofIso _ _ ?_ (liftL_onto S φ (b := ⦋b⦌) hb' e)
      rw [hmap]
      erw [Over.comp_left, Over.comp_left, Over.eqToHom_left, Over.eqToHom_left]
      rfl
  · have hb' : b ≤ n := by omega
    have hmap : tMap (Z S φ) (b := ⦋j⦌) (b' := ⦋b⦌) hj hb e =
        eqToHom ((data S φ).objE_low hb') ≫ tMap V (b := ⦋j⦌) (b' := ⦋b⦌) hj' hb' e ≫
          eqToHom ((data S φ).objE_low hj').symm :=
      (data S φ).mapE_LL hj' hb' e
    rw [presZ_low S φ b hb hb', presZ_low S φ j hj hj']
    refine PiecesOnto.ofIso _ _ ?_ (S.onto j b hj' hb' e he)
    rw [hmap]
    erw [Over.comp_left, Over.comp_left, Over.eqToHom_left, Over.eqToHom_left]
    rfl

omit [Etale (matchingHom K n)] in
lemma etale_qP : Etale (qP φ) :=
  haveI : IsZariskiLocalAtSource @Etale := HasRingHomProperty.instIsZariskiLocalAtSource
  IsZariskiLocalAtSource.sigmaDesc fun _ => inferInstance

lemma etale_Ynew (S : SepStage n V) : Etale (Ynew φ).hom := by
  have := etale_qP φ
  have := etale_PX φ S
  exact inferInstanceAs (Etale (qP φ ≫ PX φ))

lemma Z_etale (x) : Etale ((Z S φ).obj x).hom := by
  obtain ⟨⟨⟨m⟩, hm⟩⟩ := x
  change Etale ((data S φ).objE m).hom
  by_cases h : m ≤ n
  · rw [(data S φ).objE_low h]
    exact S.etale _
  · rw [(data S φ).objE_top h]
    exact etale_Ynew φ S

/-- **The extended stage.** -/
def Snext : SepStage (n + 1) (Z S φ) := ⟨presZ S φ, Z_onto S φ, Z_etale S φ⟩

/-! ### The new matching map -/

lemma hBo : M V = (coskV ((SimplicialObject.Truncated.trunc (Over X) (n + 1) n
    (by omega)).obj (Z S φ))).obj (op ⦋n + 1⦌) :=
  congrArg (fun U => (coskV U).obj (op ⦋n + 1⦌)) (data S φ).trunc_extend.symm

lemma top_matching_eq_over :
    eqToHom (data S φ).extend_obj_top ≫ (data S φ).m ≫ eqToHom (hBo S φ) =
      (SimplicialObject.Truncated.truncCoskUnit (show n ≤ n + 1 by omega) (Z S φ)).app
        (op ⟨⦋n + 1⦌, le_rfl⟩) := by
  refine hom_ext_cosk _ _ _ fun b hb β => ?_
  refine Eq.trans ?_ (truncCoskUnit_π (show n ≤ n + 1 by omega) (Z S φ) (m := ⦋n + 1⦌)
    le_rfl hb β).symm
  refine Eq.trans ?_ ((data S φ).extend_map_top_low hb β).symm
  have key := eqToHom_π (data S φ).trunc_extend.symm ⦋n + 1⦌ hb β
  simp only [Category.assoc]
  erw [key]
  rfl

omit [Etale (matchingHom K n)] in
lemma qP_fst : qP φ ≫ pullback.fst _ _ =
    Sigma.desc fun O : SepOpens (φ := φ) => O.1.ι ≫ pullback.fst (Mφ φ) (matchingHom K n) := by
  refine Sigma.hom_ext _ _ fun O => ?_
  rw [Sigma.ι_desc_assoc, Sigma.ι_desc]

omit [Etale (matchingHom K n)] in
lemma isSeparated_qP_fst : IsSeparated (qP φ ≫ pullback.fst _ _) := by
  rw [qP_fst]
  have : ∀ O : SepOpens (φ := φ), IsSeparated (O.1.ι ≫ pullback.fst (Mφ φ) (matchingHom K n)) :=
    fun O => O.2
  exact isSeparated_sigmaDesc _

omit [Etale (matchingHom K n)] in
lemma surjective_qP : Surjective (qP φ) := by
  refine Surjective.sigmaDesc_of_union_range_eq_univ ?_
  refine Set.eq_univ_of_forall fun p => ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hp, -⟩ :=
    (P φ).isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ p) isOpen_univ
  have : IsAffine U := hU
  refine Set.mem_iUnion.2 ⟨⟨U, inferInstance⟩, ?_⟩
  rw [Scheme.Opens.range_ι]
  exact hp

/-- The matching map of the extension in its top degree is étale, separated, and surjective if
the matching map of `K` is. -/
lemma topLeft : ((Z S φ).obj (op ⟨⦋n + 1⦌, le_rfl⟩)).left = Q φ :=
  congrArg Over.left (data S φ).extend_obj_top

lemma tMatchHom_Z_eq : tMatchHom (Z S φ) n le_rfl =
    eqToHom (topLeft S φ) ≫ (qP φ ≫ pullback.fst _ _) ≫
      eqToHom (congrArg Over.left (hBo S φ)) := by
  rw [tMatchHom, ← top_matching_eq_over S φ]
  simp only [Over.comp_left, Over.eqToHom_left]
  erw [Over.eqToHom_left]
  rfl

lemma etale_tMatchHom_Z : Etale (tMatchHom (Z S φ) n le_rfl) := by
  rw [tMatchHom_Z_eq]
  have := etale_qP φ
  have h1 : Etale (eqToHom (topLeft S φ)) := inferInstance
  have h2 : Etale (eqToHom (congrArg Over.left (hBo S φ))) := inferInstance
  have h3 : Etale (qP φ ≫ pullback.fst (Mφ φ) (matchingHom K n)) := inferInstance
  exact Etale.etale_comp _ _

lemma isSeparated_tMatchHom_Z : IsSeparated (tMatchHom (Z S φ) n le_rfl) := by
  rw [tMatchHom_Z_eq, MorphismProperty.cancel_left_of_respectsIso @IsSeparated, MorphismProperty.cancel_right_of_respectsIso @IsSeparated]
  have := isSeparated_qP_fst φ
  infer_instance

lemma surjective_tMatchHom_Z [Surjective (matchingHom K n)] :
    Surjective (tMatchHom (Z S φ) n le_rfl) := by
  rw [tMatchHom_Z_eq, MorphismProperty.cancel_left_of_respectsIso @Surjective, MorphismProperty.cancel_right_of_respectsIso @Surjective]
  have := surjective_qP φ
  infer_instance
end SeparatedRefine

namespace SeparatedRefine

variable {X : Scheme.{u}} (K : SimplicialObject (Over X))

/-- A separated stage with a map to `K`. -/
structure KS (n : ℕ) where
  /-- The truncated simplicial object. -/
  V : SimplicialObject.Truncated (Over X) n
  /-- The stage. -/
  S : SepStage n V
  /-- The map to `K`. -/
  φ : V ⟶ (SimplicialObject.truncation n).obj K

variable [∀ n, Etale (matchingHom K n)]

variable {K} in
/-- The one-step extension of a stage with a map to `K`. -/
def KS.next {n : ℕ} (P : KS K n) : KS K (n + 1) :=
  ⟨Z P.S P.φ, Snext P.S P.φ, φnext P.S P.φ⟩

/-- The trivial presentation. -/
def unitPres (T : Scheme.{u}) : Pres T :=
  ⟨PUnit.{u + 1}, fun _ => T, (coproductUniqueIso (fun _ : PUnit.{u + 1} => T)).symm⟩

variable [Etale (K.obj (op ⦋0⦌)).hom]

/-- The base stage: the `0`-truncation of `K` itself. -/
def base : KS K 0 where
  V := (SimplicialObject.truncation 0).obj K
  S :=
    { pres := fun _ _ => unitPres _
      onto := fun j b hj hb e he => by
        obtain rfl : j = 0 := by omega
        obtain rfl : b = 0 := by omega
        obtain rfl := SimplexCategory.eq_id_of_epi e
        rw [tMap_id', Over.id_left]
        exact piecesOnto_id _
      etale := fun x => by
        obtain ⟨⟨⟨m⟩, hm⟩⟩ := x
        obtain rfl : m = 0 := by
          change m ≤ 0 at hm
          omega
        exact inferInstanceAs (Etale (K.obj (op ⦋0⦌)).hom) }
  φ := 𝟙 _

/-- The sequence of stages. -/
def kseq : (n : ℕ) → KS K n :=
  Nat.rec (motive := fun n => KS K n) (base K) fun _ P => P.next

/-- The tower. -/
def ktower : SimplicialObject.TruncatedTower (Over X) where
  level n := (kseq K n).V
  trunc_level_succ n := (data (kseq K n).S (kseq K n).φ).trunc_extend

/-- **The refinement with separated matching maps.** -/
abbrev Ksep : SimplicialObject (Over X) := (ktower K).assemble

lemma kpK (n : ℕ) : (kseq K n).V = (SimplicialObject.truncation n).obj (Ksep K) :=
  ((ktower K).truncation_obj_assemble n).symm

/-- The maps of truncations to `K`. -/
def kφ (n : ℕ) : (SimplicialObject.truncation n).obj (Ksep K) ⟶
    (SimplicialObject.truncation n).obj K :=
  eqToHom (kpK K n).symm ≫ (kseq K n).φ

lemma kφ_coherent (n : ℕ) :
    (SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).map (kφ K (n + 1)) =
      kφ K n := by
  rw [kφ, kφ, Functor.map_comp, eqToHom_map]
  erw [trunc_φnext]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (eqToHom_trans _ _))

/-- The refinement map `K' ⟶ K`. -/
def refinementMap : Ksep K ⟶ K :=
  towerHom (fun n => kφ K n) (kφ_coherent K)

lemma Ksep_obj_zero : (Ksep K).obj (op ⦋0⦌) = K.obj (op ⦋0⦌) :=
  (congrArg (fun W => W.obj (op ⟨⦋0⦌, le_rfl⟩)) (kpK K 0)).symm

lemma matchingHom_eq (W : SimplicialObject (Over X)) (n : ℕ) :
    tMatchHom ((SimplicialObject.truncation (n + 1)).obj W) n le_rfl = matchingHom W n :=
  congrArg CommaMorphism.left
    (SimplicialObject.Truncated.truncCoskUnit_app_eq_coskAdj_unit_app (show n ≤ n + 1 by omega)
      le_rfl W)

lemma tMatch_transport {n : ℕ} {V V' : SimplicialObject.Truncated (Over X) (n + 1)} (h : V = V')
    (Pr : ∀ {A B : Scheme.{u}}, (A ⟶ B) → Prop) (hV : Pr (tMatchHom V n le_rfl)) :
    Pr (tMatchHom V' n le_rfl) := by
  subst h
  exact hV

lemma etale_matchingHom_Ksep (n : ℕ) : Etale (matchingHom (Ksep K) n) := by
  rw [← matchingHom_eq]
  exact tMatch_transport (kpK K (n + 1)) (fun f => Etale f)
    (etale_tMatchHom_Z (kseq K n).S (kseq K n).φ)

lemma isSeparated_matchingHom_Ksep (n : ℕ) : IsSeparated (matchingHom (Ksep K) n) := by
  rw [← matchingHom_eq]
  exact tMatch_transport (kpK K (n + 1)) (fun f => IsSeparated f)
    (isSeparated_tMatchHom_Z (kseq K n).S (kseq K n).φ)

lemma surjective_matchingHom_Ksep [∀ n, Surjective (matchingHom K n)] (n : ℕ) :
    Surjective (matchingHom (Ksep K) n) := by
  rw [← matchingHom_eq]
  exact tMatch_transport (kpK K (n + 1)) (fun f => Surjective f)
    (surjective_tMatchHom_Z (kseq K n).S (kseq K n).φ)

end SeparatedRefine

variable {X : Scheme.{u}}

/-- **Every simplicial object over `X` with étale, surjective matching maps (and étale
surjective `K₀ ⟶ X`) is refined by one whose matching maps are moreover separated**, with the
same degree-`0` term. -/
theorem exists_separated_refinement (K : SimplicialObject (Over X))
    [Etale (K.obj (op ⦋0⦌)).hom] [∀ n, Etale (matchingHom K n)]
    [∀ n, Surjective (matchingHom K n)] :
    ∃ K' : SimplicialObject (Over X), K'.obj (op ⦋0⦌) = K.obj (op ⦋0⦌) ∧
      (∀ n, Etale (matchingHom K' n) ∧ Surjective (matchingHom K' n) ∧
        IsSeparated (matchingHom K' n)) ∧ Nonempty (K' ⟶ K) :=
  ⟨SeparatedRefine.Ksep K, SeparatedRefine.Ksep_obj_zero K,
    fun n => ⟨SeparatedRefine.etale_matchingHom_Ksep K n,
      SeparatedRefine.surjective_matchingHom_Ksep K n,
      SeparatedRefine.isSeparated_matchingHom_Ksep K n⟩,
    ⟨SeparatedRefine.refinementMap K⟩⟩

/-- **Pointed rigid hypercoverings refine étale hypercoverings**, with no separatedness
hypothesis: for `Ω` separably closed and `X` locally noetherian, if `K₀ ⟶ X` and all matching maps
of `K` are étale and surjective, some pointed rigid hypercovering maps to `K` over `X`. -/
theorem RigidHypercover.exists_pointed_hom_of_etale {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    [IsLocallyNoetherian X] (K : SimplicialObject (Over X)) [Etale (K.obj (op ⦋0⦌)).hom]
    [Surjective (K.obj (op ⦋0⦌)).hom] [∀ n, Etale (matchingHom K n)]
    [∀ n, Surjective (matchingHom K n)] :
    ∃ R : RigidHypercover Ω X, R.Pointed ∧ Nonempty (R.W ⟶ K) := by
  obtain ⟨K', h0, hm, ⟨f⟩⟩ := exists_separated_refinement K
  have : Etale (K'.obj (op ⦋0⦌)).hom := h0 ▸ inferInstance
  have : Surjective (K'.obj (op ⦋0⦌)).hom := h0 ▸ inferInstance
  have : ∀ n, Etale (matchingHom K' n) := fun n => (hm n).1
  have : ∀ n, Surjective (matchingHom K' n) := fun n => (hm n).2.1
  have : ∀ n, IsSeparated (matchingHom K' n) := fun n => (hm n).2.2
  obtain ⟨R, hR, ⟨g⟩⟩ := RigidHypercover.exists_pointed_hom (Ω := Ω) K'
  exact ⟨R, hR, ⟨g ≫ f⟩⟩

end StableAdams.EtaleHomotopyType
