module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18887 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18887_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18887Pattern row18887Cuts (207482242207841, 208221114021707)))).map Grid.toRows)
private def box18887_10_start : Option (Grid 12) := box18887_10_startRows.map Grid.ofRows
private theorem box18887_10_start_eq : (some (angleStart row18887Pattern row18887Cuts (207482242207841, 208221114021707))) = box18887_10_start := by decide +kernel

private def box18887_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_10_start.bind (run row18887Orientation.signs 32 0x215375a174a154a12130321086a9647591a4a374a1749174215375a174a154a1a971547143512130321064a575a4a174215374a154a154712130321075a4a174215374a1547121303210a174b583b083215374a1))).map Grid.toRows)
private def box18887_10_gram0_run0 : Option (Grid 12) := box18887_10_gram0_run0Rows.map Grid.ofRows
private theorem box18887_10_gram0_run0_eq : (box18887_10_start.bind (run row18887Orientation.signs 32 0x215375a174a154a12130321086a9647591a4a374a1749174215375a174a154a1a971547143512130321064a575a4a174215374a154a154712130321075a4a174215374a1547121303210a174b583b083215374a1)) = box18887_10_gram0_run0 := by decide +kernel

private def box18887_10_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_10_gram0_run0.bind (run row18887Orientation.signs 10 0x215375a174a154a12130321086a9647591a4a374))).map Grid.toRows)
private def box18887_10_gram0_run32 : Option (Grid 12) := box18887_10_gram0_run32Rows.map Grid.ofRows
private theorem box18887_10_gram0_run32_eq : (box18887_10_gram0_run0.bind (run row18887Orientation.signs 10 0x215375a174a154a12130321086a9647591a4a374)) = box18887_10_gram0_run32 := by decide +kernel

private theorem box18887_10_gram0_run : box18887_10_start.bind (run row18887Orientation.signs 42 0x215375a174a154a12130321086a9647591a4a374a1749174215375a174a154a1a971547143512130321064a575a4a174215374a154a154712130321075a4a174215374a1547121303210a174b583b083215374a1) = box18887_10_gram0_run32 :=
  run_from_eq row18887Orientation.signs 32 10 0x215375a174a154a12130321086a9647591a4a374a1749174215375a174a154a1a971547143512130321064a575a4a174215374a154a154712130321075a4a174215374a1547121303210a174b583b083215374a1 box18887_10_gram0_run0_eq (box18887_10_gram0_run32_eq)

private def box18887_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_10_gram0_run32 0 0 3 10 (-130960738960028) false).map Grid.toRows)
private def box18887_10_gram0_left : Option (Grid 12) := box18887_10_gram0_leftRows.map Grid.ofRows
private theorem box18887_10_gram0_left_eq : splitChild? row18887Orientation.signs box18887_10_gram0_run32 0 0 3 10 (-130960738960028) false = box18887_10_gram0_left := by decide +kernel

private def box18887_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_10_gram0_run32 0 0 3 10 (-130960738960028) true).map Grid.toRows)
private def box18887_10_gram0_right : Option (Grid 12) := box18887_10_gram0_rightRows.map Grid.ofRows
private theorem box18887_10_gram0_right_eq : splitChild? row18887Orientation.signs box18887_10_gram0_run32 0 0 3 10 (-130960738960028) true = box18887_10_gram0_right := by decide +kernel

private def box18887_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_10_gram0_left.bind (run row18887Orientation.signs 22 0x61203210215350212130321021532130321021532130321021532130321063a8b194b493215343a121303210))).map Grid.toRows)
private def box18887_10_gram1_run0 : Option (Grid 12) := box18887_10_gram1_run0Rows.map Grid.ofRows
private theorem box18887_10_gram1_run0_eq : (box18887_10_gram0_left.bind (run row18887Orientation.signs 22 0x61203210215350212130321021532130321021532130321021532130321063a8b194b493215343a121303210)) = box18887_10_gram1_run0 := by decide +kernel

private theorem box18887_10_gram1_run : box18887_10_gram0_left.bind (run row18887Orientation.signs 22 0x61203210215350212130321021532130321021532130321021532130321063a8b194b493215343a121303210) = box18887_10_gram1_run0 :=
  box18887_10_gram1_run0_eq

private def box18887_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_10_gram1_run0 0 0 3 10 (-169590926490868) false).map Grid.toRows)
private def box18887_10_gram1_left : Option (Grid 12) := box18887_10_gram1_leftRows.map Grid.ofRows
private theorem box18887_10_gram1_left_eq : splitChild? row18887Orientation.signs box18887_10_gram1_run0 0 0 3 10 (-169590926490868) false = box18887_10_gram1_left := by decide +kernel

private def box18887_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_10_gram1_run0 0 0 3 10 (-169590926490868) true).map Grid.toRows)
private def box18887_10_gram1_right : Option (Grid 12) := box18887_10_gram1_rightRows.map Grid.ofRows
private theorem box18887_10_gram1_right_eq : splitChild? row18887Orientation.signs box18887_10_gram1_run0 0 0 3 10 (-169590926490868) true = box18887_10_gram1_right := by decide +kernel

private def box18887_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_10_gram1_left.bind (run row18887Orientation.signs 20 0x82a6825353a18671a26182306120a2103210618787a381a361a321a3a173a253603263a153a1a031))).map Grid.toRows)
private def box18887_10_gram2_run0 : Option (Grid 12) := box18887_10_gram2_run0Rows.map Grid.ofRows
private theorem box18887_10_gram2_run0_eq : (box18887_10_gram1_left.bind (run row18887Orientation.signs 20 0x82a6825353a18671a26182306120a2103210618787a381a361a321a3a173a253603263a153a1a031)) = box18887_10_gram2_run0 := by decide +kernel

private theorem box18887_10_gram2_run : box18887_10_gram1_left.bind (run row18887Orientation.signs 20 0x82a6825353a18671a26182306120a2103210618787a381a361a321a3a173a253603263a153a1a031) = box18887_10_gram2_run0 :=
  box18887_10_gram2_run0_eq

def box18887_10_gram2 : Tree 12 := .close 20 0x82a6825353a18671a26182306120a2103210618787a381a361a321a3a173a253603263a153a1a031
private theorem box18887_10_gram2_checked : box18887_10_gram2.checkToFrom row18887Orientation.signs (fun _ => false) box18887_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box18887_10_gram2_run (by decide +kernel)

private def box18887_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_10_gram1_right.bind (run row18887Orientation.signs 27 0xb320b084b263b453b532b52063a88673b263b0636352605263a1b2316120b0846574b1936052403164b863a886b793a743a7658787a3))).map Grid.toRows)
private def box18887_10_gram3_run0 : Option (Grid 12) := box18887_10_gram3_run0Rows.map Grid.ofRows
private theorem box18887_10_gram3_run0_eq : (box18887_10_gram1_right.bind (run row18887Orientation.signs 27 0xb320b084b263b453b532b52063a88673b263b0636352605263a1b2316120b0846574b1936052403164b863a886b793a743a7658787a3)) = box18887_10_gram3_run0 := by decide +kernel

private theorem box18887_10_gram3_run : box18887_10_gram1_right.bind (run row18887Orientation.signs 27 0xb320b084b263b453b532b52063a88673b263b0636352605263a1b2316120b0846574b1936052403164b863a886b793a743a7658787a3) = box18887_10_gram3_run0 :=
  box18887_10_gram3_run0_eq

def box18887_10_gram3 : Tree 12 := .close 27 0xb320b084b263b453b532b52063a88673b263b0636352605263a1b2316120b0846574b1936052403164b863a886b793a743a7658787a3
private theorem box18887_10_gram3_checked : box18887_10_gram3.checkToFrom row18887Orientation.signs (fun _ => false) box18887_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box18887_10_gram3_run (by decide +kernel)

def box18887_10_gram1 : Tree 12 := .split 22 0x61203210215350212130321021532130321021532130321021532130321063a8b194b493215343a121303210 3 10 (-169590926490868) box18887_10_gram2 box18887_10_gram3
private theorem box18887_10_gram1_checked : box18887_10_gram1.checkToFrom row18887Orientation.signs (fun _ => false) box18887_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box18887_10_gram1_run box18887_10_gram1_left_eq box18887_10_gram1_right_eq box18887_10_gram2_checked box18887_10_gram3_checked

private def box18887_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_10_gram0_right.bind (run row18887Orientation.signs 21 0x215353622130321063a4657421532130321064b863a843a886b763b743a7b487b78487a3215321303210))).map Grid.toRows)
private def box18887_10_gram4_run0 : Option (Grid 12) := box18887_10_gram4_run0Rows.map Grid.ofRows
private theorem box18887_10_gram4_run0_eq : (box18887_10_gram0_right.bind (run row18887Orientation.signs 21 0x215353622130321063a4657421532130321064b863a843a886b763b743a7b487b78487a3215321303210)) = box18887_10_gram4_run0 := by decide +kernel

private theorem box18887_10_gram4_run : box18887_10_gram0_right.bind (run row18887Orientation.signs 21 0x215353622130321063a4657421532130321064b863a843a886b763b743a7b487b78487a3215321303210) = box18887_10_gram4_run0 :=
  box18887_10_gram4_run0_eq

def box18887_10_gram4 : Tree 12 := .close 21 0x215353622130321063a4657421532130321064b863a843a886b763b743a7b487b78487a3215321303210
private theorem box18887_10_gram4_checked : box18887_10_gram4.checkToFrom row18887Orientation.signs (fun _ => false) box18887_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box18887_10_gram4_run (by decide +kernel)

def box18887_10_gram0 : Tree 12 := .split 42 0x215375a174a154a12130321086a9647591a4a374a1749174215375a174a154a1a971547143512130321064a575a4a174215374a154a154712130321075a4a174215374a1547121303210a174b583b083215374a1 3 10 (-130960738960028) box18887_10_gram1 box18887_10_gram4
private theorem box18887_10_gram0_checked : box18887_10_gram0.checkToFrom row18887Orientation.signs (fun _ => false) box18887_10_start = true :=
  Tree.checkToFrom_split_eq box18887_10_gram0_run box18887_10_gram0_left_eq box18887_10_gram0_right_eq box18887_10_gram1_checked box18887_10_gram4_checked

def box18887_10 : CoherenceTree 12 := .box box18887_10_gram0

theorem box18887_10_checked : box18887_10.withAngles row18887Pattern row18887Orientation.signs row18887Cuts
    (fun _ _ => false) (207482242207841, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18887Pattern) (s := row18887Orientation.signs) (cuts := row18887Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 208221114021707)) (t := box18887_10_gram0)
    box18887_10_start_eq box18887_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
