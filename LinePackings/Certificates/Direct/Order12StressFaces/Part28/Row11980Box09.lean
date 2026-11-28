module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11980 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11980_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11980Pattern row11980Cuts (207482242207841, 208221114021707)))).map Grid.toRows)
private def box11980_9_start : Option (Grid 12) := box11980_9_startRows.map Grid.ofRows
private theorem box11980_9_start_eq : (some (angleStart row11980Pattern row11980Cuts (207482242207841, 208221114021707))) = box11980_9_start := by decide +kernel

private def box11980_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_9_start.bind (run row11980Orientation.signs 32 0x917691a461a3a183a6719671a3616198a3b7a3b681a6a176a19461a38163b372917296b7a3b761a7a7b6a3b692b6a976b376a194b263b372917276326170213096b7a7b692b6a976b2763276b263b37276327032613096b792b73276b263b3726172763260323270))).map Grid.toRows)
private def box11980_9_gram0_run0 : Option (Grid 12) := box11980_9_gram0_run0Rows.map Grid.ofRows
private theorem box11980_9_gram0_run0_eq : (box11980_9_start.bind (run row11980Orientation.signs 32 0x917691a461a3a183a6719671a3616198a3b7a3b681a6a176a19461a38163b372917296b7a3b761a7a7b6a3b692b6a976b376a194b263b372917276326170213096b7a7b692b6a976b2763276b263b37276327032613096b792b73276b263b3726172763260323270)) = box11980_9_gram0_run0 := by decide +kernel

private def box11980_9_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_9_gram0_run0.bind (run row11980Orientation.signs 20 0x917691a461a3a183a6719671a3616198a3b7a3b681a6a176a19461a38163b372917296b7a3b761a7))).map Grid.toRows)
private def box11980_9_gram0_run32 : Option (Grid 12) := box11980_9_gram0_run32Rows.map Grid.ofRows
private theorem box11980_9_gram0_run32_eq : (box11980_9_gram0_run0.bind (run row11980Orientation.signs 20 0x917691a461a3a183a6719671a3616198a3b7a3b681a6a176a19461a38163b372917296b7a3b761a7)) = box11980_9_gram0_run32 := by decide +kernel

private theorem box11980_9_gram0_run : box11980_9_start.bind (run row11980Orientation.signs 52 0x917691a461a3a183a6719671a3616198a3b7a3b681a6a176a19461a38163b372917296b7a3b761a7a7b6a3b692b6a976b376a194b263b372917276326170213096b7a7b692b6a976b2763276b263b37276327032613096b792b73276b263b3726172763260323270) = box11980_9_gram0_run32 :=
  run_from_eq row11980Orientation.signs 32 20 0x917691a461a3a183a6719671a3616198a3b7a3b681a6a176a19461a38163b372917296b7a3b761a7a7b6a3b692b6a976b376a194b263b372917276326170213096b7a7b692b6a976b2763276b263b37276327032613096b792b73276b263b3726172763260323270 box11980_9_gram0_run0_eq (box11980_9_gram0_run32_eq)

def box11980_9_gram0 : Tree 12 := .close 52 0x917691a461a3a183a6719671a3616198a3b7a3b681a6a176a19461a38163b372917296b7a3b761a7a7b6a3b692b6a976b376a194b263b372917276326170213096b7a7b692b6a976b2763276b263b37276327032613096b792b73276b263b3726172763260323270
private theorem box11980_9_gram0_checked : box11980_9_gram0.checkToFrom row11980Orientation.signs (fun _ => false) box11980_9_start = true :=
  Tree.checkToFrom_close_eq box11980_9_gram0_run (by decide +kernel)

def box11980_9 : CoherenceTree 12 := .box box11980_9_gram0

theorem box11980_9_checked : box11980_9.withAngles row11980Pattern row11980Orientation.signs row11980Cuts
    (fun _ _ => false) (207482242207841, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11980Pattern) (s := row11980Orientation.signs) (cuts := row11980Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 208221114021707)) (t := box11980_9_gram0)
    box11980_9_start_eq box11980_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
