module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.GammaObject
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.FixedSmashData
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.SingularNerve
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# The forward May internal category of a permutative category internal to k-spaces

The `MayTop`/`MayArrTop` topologies and `mayContPermCat` are stated for `ContPermCat`, whose
object and arrow spaces are weak Hausdorff. Continuous fixed-smash action data (`FixedSmashData`) are only
`KPermCat`s: no separation axiom. This file gives the same construction with the same formulas for every
`P : KPermCat`, without any weak Hausdorff hypothesis:

* family continuity of the tensor, symmetry, composition and shuffles (`KPC.*`), as for `ContPermCat`;
* `KMayTop P A a₀`: May objects with the k-ification of the topology induced by all subset objects `a_S` and all
  forward comparisons `i_{S,T}` (`mayCoords`); `KMayArrTop`: total arrows with both endpoint families and all
  components (`arrCoords`);
* continuity of restriction to singletons, the ordered-tensor section on objects, the iterated comparisons and
  the components of `γ`;
* **`mayK P A a₀ : KArrowCat`**, the forward May internal category `𝒜(A)`;
* **`mayReindexK d b₀`**, the reindexing `d^𝒜` as a continuous internal functor, with `mayReindexK_id`,
  `mayReindexK_comp`, unit preservation, and `𝒜(𝟎)` trivial.
-/

open CategoryTheory MonoidalCategory TopologicalSpace

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.MayGamma

universe u

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar RigidSubset Shuffle PermCat

/-! ### Families -/

namespace KPC

instance instTopOb (P : KPermCat.{u}) : TopologicalSpace P.Ob := P.topOb
instance instTopMor (P : KPermCat.{u}) : TopologicalSpace P.Mor := P.topMor

variable {P : KPermCat.{u}} {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]

lemma continuous_tensorOb_fam {g h : T → P.Ob} (hg : Continuous g) (hh : Continuous h) :
    Continuous fun t => P.tensorOb (g t) (h t) := by
  have : @Continuous T _ _ (compactlyGenerated.{u} (P.Ob × P.Ob)) fun t => (g t, h t) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T _ _).1 (hg.prodMk hh)
  exact @Continuous.comp _ _ _ _ (compactlyGenerated.{u} (P.Ob × P.Ob)) _ _ _ P.continuous_tensorOb this

lemma continuous_tensorMor_fam {g h : T → P.Mor} (hg : Continuous g) (hh : Continuous h) :
    Continuous fun t => P.tensorMor (g t) (h t) := by
  have : @Continuous T _ _ (compactlyGenerated.{u} (P.Mor × P.Mor)) fun t => (g t, h t) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T _ _).1 (hg.prodMk hh)
  exact @Continuous.comp _ _ _ _ (compactlyGenerated.{u} (P.Mor × P.Mor)) _ _ _ P.continuous_tensorMor this

lemma continuous_sym_fam {g h : T → P.Ob} (hg : Continuous g) (hh : Continuous h) :
    Continuous fun t => P.sym (g t) (h t) := by
  have : @Continuous T _ _ (compactlyGenerated.{u} (P.Ob × P.Ob)) fun t => (g t, h t) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T _ _).1 (hg.prodMk hh)
  exact @Continuous.comp _ _ _ _ (compactlyGenerated.{u} (P.Ob × P.Ob)) _ _ _ P.continuous_sym this

lemma continuous_comp_fam {g h : T → P.Mor} (hg : Continuous g) (hh : Continuous h)
    (hgh : ∀ t, P.tgt (g t) = P.src (h t)) :
    Continuous fun t => P.comp (g t) (h t) (hgh t) := by
  let k : T → {p : P.Mor × P.Mor // P.tgt p.1 = P.src p.2} := fun t => ⟨(g t, h t), hgh t⟩
  have hk : Continuous k := (hg.prodMk hh).subtype_mk _
  have : @Continuous T _ _ (compactlyGenerated.{u} {p : P.Mor × P.Mor // P.tgt p.1 = P.src p.2}) k :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T _ _).1 hk
  exact @Continuous.comp _ _ _ _ (compactlyGenerated.{u} _) _ _ _ P.continuous_comp this

omit [UCompactlyGeneratedSpace T] in
lemma continuous_ident_fam {g : T → P.Ob} (hg : Continuous g) :
    Continuous fun t => P.ident (g t) := P.continuous_ident.comp hg

variable {a b c : T → P.Obj}

lemma continuous_hom_comp {f : ∀ t, a t ⟶ b t} {g : ∀ t, b t ⟶ c t}
    (hf : Continuous fun t => ((f t : _ ⟶ _) : ArrowCat.Hom _ _ _).val)
    (hg : Continuous fun t => ((g t : _ ⟶ _) : ArrowCat.Hom _ _ _).val) :
    Continuous fun t => ((f t ≫ g t : _ ⟶ _) : ArrowCat.Hom _ _ _).val :=
  continuous_comp_fam hf hg _

lemma continuous_hom_whiskerRight {f : ∀ t, a t ⟶ b t}
    (hf : Continuous fun t => ((f t : _ ⟶ _) : ArrowCat.Hom _ _ _).val)
    (hc : Continuous fun t => (c t : P.Ob)) :
    Continuous fun t => ((f t ▷ c t : _ ⟶ _) : ArrowCat.Hom _ _ _).val :=
  continuous_tensorMor_fam hf (continuous_ident_fam hc)

lemma continuous_associator_hom (ha : Continuous fun t => (a t : P.Ob))
    (hb : Continuous fun t => (b t : P.Ob)) (hc : Continuous fun t => (c t : P.Ob)) :
    Continuous fun t => (((α_ (a t) (b t) (c t)).hom : _ ⟶ _) : ArrowCat.Hom _ _ _).val := by
  simp only [PermCat.associator_hom_val]
  exact continuous_ident_fam (continuous_tensorOb_fam (continuous_tensorOb_fam ha hb) hc)

lemma continuous_associator_inv (ha : Continuous fun t => (a t : P.Ob))
    (hb : Continuous fun t => (b t : P.Ob)) (hc : Continuous fun t => (c t : P.Ob)) :
    Continuous fun t => (((α_ (a t) (b t) (c t)).inv : _ ⟶ _) : ArrowCat.Hom _ _ _).val := by
  simp only [PermCat.associator_inv_val]
  exact continuous_ident_fam (continuous_tensorOb_fam ha (continuous_tensorOb_fam hb hc))

lemma continuous_braiding_hom (ha : Continuous fun t => (a t : P.Ob))
    (hb : Continuous fun t => (b t : P.Ob)) :
    Continuous fun t => (((β_ (a t) (b t)).hom : _ ⟶ _) : ArrowCat.Hom _ _ _).val :=
  continuous_sym_fam ha hb

section Shuffles

variable {ι : Type*} (x : T → ι → P.Obj) (hx : ∀ k, Continuous fun t => (x t k : P.Ob))
include hx

lemma continuous_tensorFam (l : List ι) : Continuous fun t => (tensorFam (x t) l : P.Ob) := by
  induction l with
  | nil => exact continuous_const
  | cons k l ih => exact continuous_tensorOb_fam (hx k) ih

lemma continuous_swapFam : ∀ (i : ℕ) (l : List ι),
    Continuous fun t => ((swapFam (x t) i l : _ ⟶ _) : ArrowCat.Hom _ _ _).val
  | 0, [] => continuous_ident_fam continuous_const
  | 0, [_] => continuous_ident_fam (continuous_tensorFam x hx _)
  | 0, a :: b :: l => by
    have hl := continuous_tensorFam x hx l
    exact continuous_hom_comp (continuous_associator_inv (hx a) (hx b) hl)
      (continuous_hom_comp (continuous_hom_whiskerRight (continuous_braiding_hom (hx a) (hx b)) hl)
        (continuous_associator_hom (hx b) (hx a) hl))
  | _ + 1, [] => continuous_ident_fam continuous_const
  | i + 1, a :: l => continuous_tensorMor_fam (continuous_ident_fam (hx a)) (continuous_swapFam i l)

theorem continuous_wordFam : ∀ (w : List ℕ) (l : List ι),
    Continuous fun t => ((wordFam (x t) w l : _ ⟶ _) : ArrowCat.Hom _ _ _).val
  | [], l => continuous_ident_fam (continuous_tensorFam x hx l)
  | i :: w, l => continuous_comp_fam (continuous_swapFam x hx i l) (continuous_wordFam w (swapAt i l)) _

end Shuffles

end KPC

/-! ### The object space -/

variable {P : KPermCat.{u}} {A : Type} [DecidableEq A] {a₀ : A}

variable (P A a₀) in
/-- May objects with their forward topology. -/
def KMayTop : Type u := MayObj P.toPermCat A a₀

open Classical in
/-- Object and comparison coordinates of a May object. -/
def mayCoords (a : KMayTop P A a₀) :
    (RigidSubset A a₀ → P.Ob) × (RigidSubset A a₀ → RigidSubset A a₀ → P.Mor) :=
  (fun S => (show MayObj P.toPermCat A a₀ from a).ob S, fun S T =>
    if h : Disj S T then (show MayObj P.toPermCat A a₀ from a).cmpVal S T h else P.ident P.unit)

instance : TopologicalSpace (KMayTop P A a₀) :=
  @compactlyGenerated.{u} (KMayTop P A a₀) (induced mayCoords inferInstance)

instance : UCompactlyGeneratedSpace.{u} (KMayTop P A a₀) :=
  @StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_generated (KMayTop P A a₀) (induced mayCoords inferInstance)

lemma continuous_mayCoords : Continuous (mayCoords (P := P) (A := A) (a₀ := a₀)) :=
  @Continuous.comp (KMayTop P A a₀) (KMayTop P A a₀) _ _ (induced mayCoords inferInstance) _ _ _
    continuous_induced_dom
    (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit (KMayTop P A a₀) (induced mayCoords inferInstance))

lemma continuous_ob (S : RigidSubset A a₀) :
    Continuous fun a : KMayTop P A a₀ => (show MayObj P.toPermCat A a₀ from a).ob S :=
  (continuous_apply S).comp (continuous_fst.comp continuous_mayCoords)

lemma continuous_cmpVal (S T : RigidSubset A a₀) (h : Disj S T) :
    Continuous fun a : KMayTop P A a₀ => (show MayObj P.toPermCat A a₀ from a).cmpVal S T h := by
  have := (continuous_apply T).comp ((continuous_apply S).comp (continuous_snd.comp
    (continuous_mayCoords (P := P) (A := A) (a₀ := a₀))))
  convert this using 1
  funext a
  simp [mayCoords, h]

/-- Maps from a compactly generated space into the object space are tested on coordinates. -/
lemma continuous_toMayTop {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    (g : T → KMayTop P A a₀)
    (hob : ∀ S, Continuous fun t => (show MayObj P.toPermCat A a₀ from g t).ob S)
    (hcmp : ∀ S T' h, Continuous fun t => (show MayObj P.toPermCat A a₀ from g t).cmpVal S T' h) :
    Continuous g := by
  refine (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T (KMayTop P A a₀) _
    (induced mayCoords inferInstance) _ g).1 (continuous_induced_rng.2 ?_)
  refine (continuous_pi hob).prodMk (continuous_pi fun S => continuous_pi fun T' => ?_)
  by_cases h : Disj S T'
  · convert hcmp S T' h using 1
    funext t
    simp [mayCoords, h]
  · convert (continuous_const : Continuous fun _ : T => P.ident P.unit) using 1
    funext t
    simp [mayCoords, h]

/-- Restriction to singletons is continuous. -/
theorem continuous_restriction_obj :
    Continuous fun a : KMayTop P A a₀ => (show KSpace ({s : A // s ≠ a₀} → P.Ob) from
      fun s => (show MayObj P.toPermCat A a₀ from a).ob (single s)) :=
  (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KMayTop P A a₀) ({s : A // s ≠ a₀} → P.Ob)
    (fun a s => (show MayObj P.toPermCat A a₀ from a).ob (single s))).1
      (continuous_pi fun s => continuous_ob _)

/-- Reindexing along a map of finite pointed sets is continuous on objects. -/
theorem continuous_reindexObj [Fintype A] {B : Type} [DecidableEq B] (d : A → B) (b₀ : B) :
    Continuous fun a : KMayTop P A a₀ => (show KMayTop P B b₀ from
      MayObj.reindexObj d b₀ (show MayObj P.toPermCat A a₀ from a)) := by
  refine continuous_toMayTop _ (fun S => continuous_ob _) (fun S T h => ?_)
  have : (fun a : KMayTop P A a₀ => (MayObj.reindexObj d b₀ (show MayObj P.toPermCat A a₀ from a)).cmpVal S T h) =
      fun a => (show MayObj P.toPermCat A a₀ from a).cmpVal _ _ (pullback_disj (a₀ := a₀) (d := d) h) :=
    funext fun a => MayObj.reindexObj_cmpVal d b₀ _ S T h
  rw [this]
  exact continuous_cmpVal _ _ _

section Ordered

variable [LinearOrder A]

/-- The ordered-tensor section `J` is continuous on objects. -/
theorem continuous_sectionObj :
    Continuous fun x : KSpace ({s : A // s ≠ a₀} → P.Ob) => (show KMayTop P A a₀ from
      sectionObj (P := P.toPermCat) (show {s : A // s ≠ a₀} → P.Obj from x)) := by
  have hx : ∀ k, Continuous fun x : KSpace ({s : A // s ≠ a₀} → P.Ob) =>
      ((show {s : A // s ≠ a₀} → P.Obj from x) k : P.Ob) :=
    fun k => (continuous_apply k).comp continuous_kspace_val
  refine continuous_toMayTop _ (fun S => KPC.continuous_tensorFam _ hx _) (fun S T h => ?_)
  exact KPC.continuous_wordFam _ hx _ _

/-- The iterated comparisons are continuous functions of the May object. -/
theorem continuous_itVal : ∀ (l : List {s : A // s ≠ a₀}) (hl : l.Nodup),
    Continuous fun a : KMayTop P A a₀ => itVal (P := P.toPermCat) (A := A) (a₀ := a₀) a l hl
  | [], hl => by
    have : (fun a : KMayTop P A a₀ => itVal (P := P.toPermCat) (A := A) (a₀ := a₀) a [] hl) =
        fun a => P.ident ((show MayObj P.toPermCat A a₀ from a).ob (ofList [])) :=
      funext fun a => itVal_nil (P := P.toPermCat) (A := A) (a₀ := a₀) a hl
    rw [this]
    exact KPC.continuous_ident_fam (continuous_ob _)
  | s :: l, hl => by
    have : (fun a : KMayTop P A a₀ => itVal (P := P.toPermCat) (A := A) (a₀ := a₀) a (s :: l) hl) =
        fun a => P.comp ((show MayObj P.toPermCat A a₀ from a).cmpVal (single s) (ofList l)
            (disj_single_ofList (List.nodup_cons.1 hl).1))
          (P.tensorMor (P.ident ((show MayObj P.toPermCat A a₀ from a).ob (single s)))
            (itVal (P := P.toPermCat) (A := A) (a₀ := a₀) a l (List.nodup_cons.1 hl).2))
          (by rw [MayObj.tgt_cmpVal, P.src_tensor, ArrowCat.src_ident, src_itVal]) := by
      funext a; exact itVal_cons _ s l hl
    rw [this]
    exact KPC.continuous_comp_fam (continuous_cmpVal _ _ _)
      (KPC.continuous_tensorMor_fam (KPC.continuous_ident_fam (continuous_ob _))
        (continuous_itVal l _)) _

/-- The components of May's transformation `γ` are continuous in the object. -/
theorem continuous_gammaApp (S : RigidSubset A a₀) :
    Continuous fun a : KMayTop P A a₀ =>
      ((gammaApp (P := P.toPermCat) (A := A) (a₀ := a₀) a S : _ ⟶ _) : ArrowCat.Hom _ _ _).val := by
  have : (fun a : KMayTop P A a₀ =>
      ((gammaApp (P := P.toPermCat) (A := A) (a₀ := a₀) a S : _ ⟶ _) : ArrowCat.Hom _ _ _).val) =
      fun a => itVal (P := P.toPermCat) (A := A) (a₀ := a₀) a (ordList S) (ordList_nodup S) :=
    funext fun a => gammaApp_val (P := P.toPermCat) (A := A) (a₀ := a₀) a S
  rw [this]
  exact continuous_itVal _ _

end Ordered

/-! ### The total-arrow space -/

variable (P A a₀) in
/-- Total arrows of May's category with their topology. -/
def KMayArrTop : Type u := MayArr P.toPermCat A a₀

/-- Source, target and component coordinates of a total arrow. -/
def arrCoords (f : KMayArrTop P A a₀) :
    KMayTop P A a₀ × KMayTop P A a₀ × (RigidSubset A a₀ → P.Mor) :=
  ((show MayArr P.toPermCat A a₀ from f).src, (show MayArr P.toPermCat A a₀ from f).tgt,
    fun S => (show MayArr P.toPermCat A a₀ from f).cv S)

instance : TopologicalSpace (KMayArrTop P A a₀) :=
  @compactlyGenerated.{u} (KMayArrTop P A a₀) (induced arrCoords inferInstance)

instance : UCompactlyGeneratedSpace.{u} (KMayArrTop P A a₀) :=
  @StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_generated (KMayArrTop P A a₀) (induced arrCoords inferInstance)

lemma continuous_arrCoords : Continuous (arrCoords (P := P) (A := A) (a₀ := a₀)) :=
  @Continuous.comp (KMayArrTop P A a₀) (KMayArrTop P A a₀) _ _ (induced arrCoords inferInstance) _ _ _
    continuous_induced_dom
    (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit (KMayArrTop P A a₀) (induced arrCoords inferInstance))

lemma continuous_arrSrc :
    Continuous fun f : KMayArrTop P A a₀ => (show KMayTop P A a₀ from (show MayArr P.toPermCat A a₀ from f).src) :=
  continuous_fst.comp continuous_arrCoords

lemma continuous_arrTgt :
    Continuous fun f : KMayArrTop P A a₀ => (show KMayTop P A a₀ from (show MayArr P.toPermCat A a₀ from f).tgt) :=
  continuous_fst.comp (continuous_snd.comp continuous_arrCoords)

lemma continuous_cv (S : RigidSubset A a₀) :
    Continuous fun f : KMayArrTop P A a₀ => (show MayArr P.toPermCat A a₀ from f).cv S :=
  (continuous_apply S).comp (continuous_snd.comp (continuous_snd.comp continuous_arrCoords))

/-- Maps into the total-arrow space are tested on the source, target and component coordinates. -/
lemma continuous_toMayArrTop {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    (g : T → KMayArrTop P A a₀)
    (hs : Continuous fun t => (show KMayTop P A a₀ from (show MayArr P.toPermCat A a₀ from g t).src))
    (ht : Continuous fun t => (show KMayTop P A a₀ from (show MayArr P.toPermCat A a₀ from g t).tgt))
    (hc : ∀ S, Continuous fun t => (show MayArr P.toPermCat A a₀ from g t).cv S) :
    Continuous g :=
  (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T (KMayArrTop P A a₀) _
    (induced arrCoords inferInstance) _ g).1
    (continuous_induced_rng.2 (hs.prodMk (ht.prodMk (continuous_pi hc))))

theorem continuous_mayIdent :
    Continuous fun a : KMayTop P A a₀ =>
      (show KMayArrTop P A a₀ from MayArr.ident (show MayObj P.toPermCat A a₀ from a)) :=
  continuous_toMayArrTop _ continuous_id continuous_id fun S => KPC.continuous_ident_fam (continuous_ob S)

theorem continuous_mayComp :
    Continuous fun p : KSpace {p : KMayArrTop P A a₀ × KMayArrTop P A a₀ //
        (show MayArr P.toPermCat A a₀ from p.1).tgt = (show MayArr P.toPermCat A a₀ from p.2).src} =>
      (show KMayArrTop P A a₀ from MayArr.comp (show MayArr P.toPermCat A a₀ from p.1.1)
        (show MayArr P.toPermCat A a₀ from p.1.2) p.2) := by
  have h₁ := continuous_fst.comp (continuous_subtype_val.comp (continuous_kspace_val (Y :=
    {p : KMayArrTop P A a₀ × KMayArrTop P A a₀ //
      (show MayArr P.toPermCat A a₀ from p.1).tgt = (show MayArr P.toPermCat A a₀ from p.2).src})))
  have h₂ := continuous_snd.comp (continuous_subtype_val.comp (continuous_kspace_val (Y :=
    {p : KMayArrTop P A a₀ × KMayArrTop P A a₀ //
      (show MayArr P.toPermCat A a₀ from p.1).tgt = (show MayArr P.toPermCat A a₀ from p.2).src})))
  refine continuous_toMayArrTop _ ?_ ?_ fun S => ?_
  · exact (continuous_arrSrc.comp h₁).congr fun _ => rfl
  · exact (continuous_arrTgt.comp h₂).congr fun _ => rfl
  · refine (continuous_congr fun p => (MayArr.cv_comp _ _ _ S).symm).mp ?_
    exact KPC.continuous_comp_fam ((continuous_cv S).comp h₁) ((continuous_cv S).comp h₂) _

/-! ### The internal category -/

variable (P A a₀) in
/-- **The forward May internal category `𝒜(A)`** of a permutative category internal to k-spaces. -/
def mayK : KArrowCat.{u} where
  toArrowCat := (mayPermCat P.toPermCat A a₀).toArrowCat
  topOb := (inferInstance : TopologicalSpace (KMayTop P A a₀))
  topMor := (inferInstance : TopologicalSpace (KMayArrTop P A a₀))
  cgOb := (inferInstance : UCompactlyGeneratedSpace.{u} (KMayTop P A a₀))
  cgMor := (inferInstance : UCompactlyGeneratedSpace.{u} (KMayArrTop P A a₀))
  continuous_src := continuous_arrSrc
  continuous_tgt := continuous_arrTgt
  continuous_ident := continuous_mayIdent
  continuous_comp := continuous_mayComp

/-! ### Reindexing -/

variable {B : Type} [DecidableEq B] [Fintype A]

theorem continuous_reindexArr (d : A → B) (b₀ : B) :
    Continuous fun f : KMayArrTop P A a₀ => (show KMayArrTop P B b₀ from
      MayArr.reindex d b₀ (show MayArr P.toPermCat A a₀ from f)) := by
  refine continuous_toMayArrTop _ ?_ ?_ fun S => ?_
  · exact ((continuous_reindexObj d b₀).comp continuous_arrSrc).congr fun _ => rfl
  · exact ((continuous_reindexObj d b₀).comp continuous_arrTgt).congr fun _ => rfl
  · exact (continuous_cv (pullback d b₀ S)).congr fun _ => rfl

variable (P) in
/-- **Reindexing `d^𝒜 : 𝒜(A) → 𝒜(B)` as a continuous internal functor.** -/
def mayReindexK (d : A → B) (b₀ : B) : KArrowFunctor (mayK P A a₀) (mayK P B b₀) where
  obMap := MayObj.reindexObj d b₀
  morMap := MayArr.reindex d b₀
  continuous_obMap := continuous_reindexObj d b₀
  continuous_morMap := continuous_reindexArr d b₀
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp f g h := MayArr.ext_cv rfl rfl fun S =>
    (MayArr.cv_comp f g h _).trans
      (MayArr.cv_comp (MayArr.reindex d b₀ f) (MayArr.reindex d b₀ g) (congrArg (MayObj.reindexObj d b₀) h) S).symm

lemma kfunctor_ext {C D : KArrowCat.{u}} {Φ Ψ : KArrowFunctor C D} (h₁ : Φ.obMap = Ψ.obMap)
    (h₂ : Φ.morMap = Ψ.morMap) : Φ = Ψ := by
  cases Φ; cases Ψ; subst h₁ h₂; rfl

theorem mayReindexK_id : mayReindexK P (a₀ := a₀) id a₀ = KArrowFunctor.id (mayK P A a₀) := by
  have hob : MayObj.reindexObj (P := P.toPermCat) (a₀ := a₀) id a₀ = fun a => a :=
    funext fun a => congrArg (fun F : MayObj P.toPermCat A a₀ ⥤ MayObj P.toPermCat A a₀ => F.obj a)
      (MayObj.reindex_id (P := P.toPermCat) (a₀ := a₀))
  refine kfunctor_ext hob (funext fun f => MayArr.ext_cv (congrFun hob _) (congrFun hob _) fun S => ?_)
  change (show MayArr P.toPermCat A a₀ from f).cv (pullback id a₀ S) = (show MayArr P.toPermCat A a₀ from f).cv S
  rw [pullback_id]

theorem mayReindexK_comp {C : Type} [DecidableEq C] [Fintype B] (d : A → B) (b₀ : B) (c : B → C)
    (c₀ : C) (hc : c b₀ = c₀) :
    mayReindexK P (a₀ := a₀) (c ∘ d) c₀ = (mayReindexK P d b₀).comp (mayReindexK P c c₀) := by
  have hob : MayObj.reindexObj (P := P.toPermCat) (a₀ := a₀) (c ∘ d) c₀ =
      MayObj.reindexObj c c₀ ∘ MayObj.reindexObj d b₀ :=
    funext fun a => congrArg (fun F : MayObj P.toPermCat A a₀ ⥤ MayObj P.toPermCat C c₀ => F.obj a)
      (MayObj.reindex_comp (P := P.toPermCat) (a₀ := a₀) d b₀ c c₀ hc)
  refine kfunctor_ext hob (funext fun f => MayArr.ext_cv (congrFun hob _) (congrFun hob _) fun S => ?_)
  change (show MayArr P.toPermCat A a₀ from f).cv (pullback (c ∘ d) c₀ S) =
    (show MayArr P.toPermCat A a₀ from f).cv (pullback d b₀ (pullback c c₀ S))
  rw [pullback_comp c hc]

/-- `𝒜(𝟎)` has one object and one arrow. -/
theorem mayK_zero_subsingleton :
    Subsingleton (mayK P (Fin 1) 0).Ob ∧ Subsingleton (mayK P (Fin 1) 0).Mor := by
  have hob : ∀ a b : MayObj P.toPermCat (Fin 1) 0, a = b := fun a b =>
    MayObj.ext_val (fun S => by rw [rigidSubset_fin_one_eq_bot S, a.ob_bot, b.ob_bot])
      fun S T h => by
        obtain rfl := rigidSubset_fin_one_eq_bot S
        obtain rfl := rigidSubset_fin_one_eq_bot T
        rw [MayObj.cmpVal_bot_left, MayObj.cmpVal_bot_left, bot_sup, a.ob_bot, b.ob_bot]
  refine ⟨⟨hob⟩, ⟨fun f g => MayArr.ext_cv (hob _ _) (hob _ _) fun S => ?_⟩⟩
  obtain rfl := rigidSubset_fin_one_eq_bot S
  change (((show MayArr P.toPermCat (Fin 1) 0 from f).hom.app ⊥ : _ ⟶ _) : ArrowCat.Hom _ _ _).val =
    (((show MayArr P.toPermCat (Fin 1) 0 from g).hom.app ⊥ : _ ⟶ _) : ArrowCat.Hom _ _ _).val
  rw [(show MayArr P.toPermCat (Fin 1) 0 from f).hom.app_bot, (show MayArr P.toPermCat (Fin 1) 0 from g).hom.app_bot,
    ArrowCat.eqToHom_val, ArrowCat.eqToHom_val, (show MayArr P.toPermCat (Fin 1) 0 from f).src.ob_bot,
    (show MayArr P.toPermCat (Fin 1) 0 from g).src.ob_bot]

end StableAdams.ConnectiveComplexKTheory.MayGamma
