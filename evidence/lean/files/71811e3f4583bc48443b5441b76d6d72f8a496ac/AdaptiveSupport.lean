import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

namespace AdaptiveSupport

/-- One tree can evaluate a single input or a fixed tuple of inputs. -/
inductive ProbeTree (Address Word Result : Type*)
  | halt (result : Result)
  | read (address : Address) (next : Word → ProbeTree Address Word Result)

namespace ProbeTree

variable {I W R : Type*} [DecidableEq I]

def eval (key : I → W) : ProbeTree I W R → R
  | .halt result => result
  | .read address next => eval key (next (key address))

def addresses (key : I → W) : ProbeTree I W R → Finset I
  | .halt _ => ∅
  | .read address next => insert address (addresses key (next (key address)))

/-- The stream records the first observed value of each new address. -/
def record (key : I → W) : ProbeTree I W R → Finset I → List W
  | .halt _, _ => []
  | .read address next, seen =>
    if address ∈ seen then record key (next (key address)) seen
    else key address :: record key (next (key address)) (insert address seen)

def replay : ProbeTree I W R → Finset I → (I → W) → List W → Option R
  | .halt result, _, _, _ => some result
  | .read address next, seen, cache, words =>
    if address ∈ seen then replay (next (cache address)) seen cache words
    else
      match words with
      | [] => none
      | word :: rest =>
        replay (next word) (insert address seen) (Function.update cache address word) rest

theorem length_record (key : I → W) (tree : ProbeTree I W R) (seen : Finset I) :
    (record key tree seen).length = (addresses key tree \ seen).card := by
  induction tree generalizing seen with
  | halt result => simp [record, addresses]
  | read i next ih =>
    by_cases hi : i ∈ seen
    · simp only [record, addresses, hi, if_true, ih]
      congr 1
      ext j
      by_cases hj : j = i
      · subst j
        simp [hi]
      · simp [hj]
    · simp only [record, addresses, hi, if_false, List.length_cons, ih]
      have hset : insert i (addresses key (next (key i))) \ seen =
          insert i (addresses key (next (key i)) \ insert i seen) := by
        ext j
        by_cases hj : j = i
        · subst j
          simp [hi]
        · simp [hj]
      rw [hset, Finset.card_insert_of_notMem]
      simp

private theorem replay_seen (i : I) (next : W → ProbeTree I W R)
    (seen : Finset I) (cache : I → W) (words : List W) (hi : i ∈ seen) :
    replay (.read i next) seen cache words = replay (next (cache i)) seen cache words := by
  cases words <;> simp [replay, hi]

theorem replay_record (key cache : I → W) (tree : ProbeTree I W R)
    (seen : Finset I) (extra : List W)
    (consistent : ∀ i ∈ seen, cache i = key i) :
    replay tree seen cache (record key tree seen ++ extra) = some (eval key tree) := by
  induction tree generalizing seen cache with
  | halt result => rfl
  | read i next ih =>
    by_cases hi : i ∈ seen
    · simp only [record, hi, if_true, replay_seen _ _ _ _ _ hi, eval, consistent i hi]
      exact ih (key i) _ _ consistent
    · simp only [record, hi, if_false, List.cons_append, replay, eval]
      apply ih
      intro j hj
      by_cases same : j = i
      · subst j
        simp
      · simp only [Function.update_of_ne same]
        exact consistent j (Finset.mem_insert.mp hj |>.resolve_left same)

private theorem list_ofFn_cast (l : List W) (n : ℕ) (h : l.length = n) :
    List.ofFn (fun j : Fin n => l.get (Fin.cast h.symm j)) = l := by
  subst n
  simp

omit [DecidableEq I] in
/-- The good runs of a joint adaptive evaluation have at most
`|W|^t` distinct outputs. -/
theorem output_card [Fintype I] [Fintype W] [Inhabited W] (tree : ProbeTree I W R)
    (t : ℕ) :
    let _ := Classical.decEq I
    let _ := Classical.decEq R
    ((Finset.univ.filter fun key => (addresses key tree).card ≤ t).image
      (fun key => eval key tree)).card ≤ Fintype.card W ^ t := by
  classical
  dsimp only
  let good := (Finset.univ : Finset (I → W)).filter fun key => (addresses key tree).card ≤ t
  let outputs := good.image fun key => eval key tree
  let runStream (words : Fin t → W) := replay tree ∅ (fun _ => default) (List.ofFn words)
  change outputs.card ≤ Fintype.card W ^ t
  have includes : outputs.image some ⊆ Finset.univ.image runStream := by
    intro result h
    rcases Finset.mem_image.mp h with ⟨value, hv, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨key, hk, rfl⟩
    have hlen : (record key tree ∅).length ≤ t := by
      simpa [length_record] using (Finset.mem_filter.mp hk).2
    let extra := List.replicate (t - (record key tree ∅).length) (default : W)
    let stream := record key tree ∅ ++ extra
    have size : stream.length = t := by
      simp [stream, extra, Nat.add_sub_of_le hlen]
    let words : Fin t → W := fun j => stream.get (Fin.cast size.symm j)
    have ofFn_words : List.ofFn words = stream := by
      exact list_ofFn_cast stream t size
    apply Finset.mem_image.mpr
    refine ⟨words, Finset.mem_univ _, ?_⟩
    change replay tree ∅ _ (List.ofFn words) = _
    rw [ofFn_words]
    exact replay_record key _ tree ∅ extra (by simp)
  calc
    outputs.card = (outputs.image some).card := by
      rw [Finset.card_image_of_injective _ (Option.some_injective R)]
    _ ≤ (Finset.univ.image runStream).card := Finset.card_le_card includes
    _ ≤ (Finset.univ : Finset (Fin t → W)).card := Finset.card_image_le
    _ = Fintype.card W ^ t := by simp

end ProbeTree
end AdaptiveSupport
