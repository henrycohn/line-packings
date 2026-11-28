module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30331 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30331_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30331Pattern row30331Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box30331_1_start : Option (Grid 12) := box30331_1_startRows.map Grid.ofRows
private theorem box30331_1_start_eq : (some (angleStart row30331Pattern row30331Cuts (205265626766245, 206004498580110))) = box30331_1_start := by decide +kernel

private def box30331_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_1_start.bind (run row30331Orientation.signs 16 0x2197a8949184719364a8329792a6a9b481b481b9a9b854984397a1b491b47493))).map Grid.toRows)
private def box30331_1_gram0_run0 : Option (Grid 12) := box30331_1_gram0_run0Rows.map Grid.ofRows
private theorem box30331_1_gram0_run0_eq : (box30331_1_start.bind (run row30331Orientation.signs 16 0x2197a8949184719364a8329792a6a9b481b481b9a9b854984397a1b491b47493)) = box30331_1_gram0_run0 := by decide +kernel

private theorem box30331_1_gram0_run : box30331_1_start.bind (run row30331Orientation.signs 16 0x2197a8949184719364a8329792a6a9b481b481b9a9b854984397a1b491b47493) = box30331_1_gram0_run0 :=
  box30331_1_gram0_run0_eq

private def box30331_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_1_gram0_run0 0 0 4 7 (-82200976939273) false).map Grid.toRows)
private def box30331_1_gram0_left : Option (Grid 12) := box30331_1_gram0_leftRows.map Grid.ofRows
private theorem box30331_1_gram0_left_eq : splitChild? row30331Orientation.signs box30331_1_gram0_run0 0 0 4 7 (-82200976939273) false = box30331_1_gram0_left := by decide +kernel

private def box30331_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_1_gram0_run0 0 0 4 7 (-82200976939273) true).map Grid.toRows)
private def box30331_1_gram0_right : Option (Grid 12) := box30331_1_gram0_rightRows.map Grid.ofRows
private theorem box30331_1_gram0_right_eq : splitChild? row30331Orientation.signs box30331_1_gram0_run0 0 0 4 7 (-82200976939273) true = box30331_1_gram0_right := by decide +kernel

private def box30331_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_1_gram0_left.bind (run row30331Orientation.signs 5 0x31b47193312043b8b374))).map Grid.toRows)
private def box30331_1_gram1_run0 : Option (Grid 12) := box30331_1_gram1_run0Rows.map Grid.ofRows
private theorem box30331_1_gram1_run0_eq : (box30331_1_gram0_left.bind (run row30331Orientation.signs 5 0x31b47193312043b8b374)) = box30331_1_gram1_run0 := by decide +kernel

private theorem box30331_1_gram1_run : box30331_1_gram0_left.bind (run row30331Orientation.signs 5 0x31b47193312043b8b374) = box30331_1_gram1_run0 :=
  box30331_1_gram1_run0_eq

private def box30331_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_1_gram1_run0 0 0 4 7 (-114348995444955) false).map Grid.toRows)
private def box30331_1_gram1_left : Option (Grid 12) := box30331_1_gram1_leftRows.map Grid.ofRows
private theorem box30331_1_gram1_left_eq : splitChild? row30331Orientation.signs box30331_1_gram1_run0 0 0 4 7 (-114348995444955) false = box30331_1_gram1_left := by decide +kernel

private def box30331_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_1_gram1_run0 0 0 4 7 (-114348995444955) true).map Grid.toRows)
private def box30331_1_gram1_right : Option (Grid 12) := box30331_1_gram1_rightRows.map Grid.ofRows
private theorem box30331_1_gram1_right_eq : splitChild? row30331Orientation.signs box30331_1_gram1_run0 0 0 4 7 (-114348995444955) true = box30331_1_gram1_right := by decide +kernel

private def box30331_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_1_gram1_left.bind (run row30331Orientation.signs 25 0xa862a2b1b29192318230213031203210b2a8829732972197927631b4719382739743804343b876a887b471b431b476a4b374))).map Grid.toRows)
private def box30331_1_gram2_run0 : Option (Grid 12) := box30331_1_gram2_run0Rows.map Grid.ofRows
private theorem box30331_1_gram2_run0_eq : (box30331_1_gram1_left.bind (run row30331Orientation.signs 25 0xa862a2b1b29192318230213031203210b2a8829732972197927631b4719382739743804343b876a887b471b431b476a4b374)) = box30331_1_gram2_run0 := by decide +kernel

private theorem box30331_1_gram2_run : box30331_1_gram1_left.bind (run row30331Orientation.signs 25 0xa862a2b1b29192318230213031203210b2a8829732972197927631b4719382739743804343b876a887b471b431b476a4b374) = box30331_1_gram2_run0 :=
  box30331_1_gram2_run0_eq

def box30331_1_gram2 : Tree 12 := .close 25 0xa862a2b1b29192318230213031203210b2a8829732972197927631b4719382739743804343b876a887b471b431b476a4b374
private theorem box30331_1_gram2_checked : box30331_1_gram2.checkToFrom row30331Orientation.signs (fun _ => false) box30331_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box30331_1_gram2_run (by decide +kernel)

private def box30331_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_1_gram1_right.bind (run row30331Orientation.signs 24 0x42a7a29674b592b572b5b29595b4b274b25442539543425153415431312054b73297219792a6a276a9b497b471a4ba74))).map Grid.toRows)
private def box30331_1_gram3_run0 : Option (Grid 12) := box30331_1_gram3_run0Rows.map Grid.ofRows
private theorem box30331_1_gram3_run0_eq : (box30331_1_gram1_right.bind (run row30331Orientation.signs 24 0x42a7a29674b592b572b5b29595b4b274b25442539543425153415431312054b73297219792a6a276a9b497b471a4ba74)) = box30331_1_gram3_run0 := by decide +kernel

private theorem box30331_1_gram3_run : box30331_1_gram1_right.bind (run row30331Orientation.signs 24 0x42a7a29674b592b572b5b29595b4b274b25442539543425153415431312054b73297219792a6a276a9b497b471a4ba74) = box30331_1_gram3_run0 :=
  box30331_1_gram3_run0_eq

def box30331_1_gram3 : Tree 12 := .close 24 0x42a7a29674b592b572b5b29595b4b274b25442539543425153415431312054b73297219792a6a276a9b497b471a4ba74
private theorem box30331_1_gram3_checked : box30331_1_gram3.checkToFrom row30331Orientation.signs (fun _ => false) box30331_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box30331_1_gram3_run (by decide +kernel)

def box30331_1_gram1 : Tree 12 := .split 5 0x31b47193312043b8b374 4 7 (-114348995444955) box30331_1_gram2 box30331_1_gram3
private theorem box30331_1_gram1_checked : box30331_1_gram1.checkToFrom row30331Orientation.signs (fun _ => false) box30331_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30331_1_gram1_run box30331_1_gram1_left_eq box30331_1_gram1_right_eq box30331_1_gram2_checked box30331_1_gram3_checked

private def box30331_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_1_gram0_right.bind (run row30331Orientation.signs 15 0xb374b3544351534154313120321043b854b73197219771a47193b3913120))).map Grid.toRows)
private def box30331_1_gram4_run0 : Option (Grid 12) := box30331_1_gram4_run0Rows.map Grid.ofRows
private theorem box30331_1_gram4_run0_eq : (box30331_1_gram0_right.bind (run row30331Orientation.signs 15 0xb374b3544351534154313120321043b854b73197219771a47193b3913120)) = box30331_1_gram4_run0 := by decide +kernel

private theorem box30331_1_gram4_run : box30331_1_gram0_right.bind (run row30331Orientation.signs 15 0xb374b3544351534154313120321043b854b73197219771a47193b3913120) = box30331_1_gram4_run0 :=
  box30331_1_gram4_run0_eq

def box30331_1_gram4 : Tree 12 := .close 15 0xb374b3544351534154313120321043b854b73197219771a47193b3913120
private theorem box30331_1_gram4_checked : box30331_1_gram4.checkToFrom row30331Orientation.signs (fun _ => false) box30331_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box30331_1_gram4_run (by decide +kernel)

def box30331_1_gram0 : Tree 12 := .split 16 0x2197a8949184719364a8329792a6a9b481b481b9a9b854984397a1b491b47493 4 7 (-82200976939273) box30331_1_gram1 box30331_1_gram4
private theorem box30331_1_gram0_checked : box30331_1_gram0.checkToFrom row30331Orientation.signs (fun _ => false) box30331_1_start = true :=
  Tree.checkToFrom_split_eq box30331_1_gram0_run box30331_1_gram0_left_eq box30331_1_gram0_right_eq box30331_1_gram1_checked box30331_1_gram4_checked

def box30331_1 : CoherenceTree 12 := .box box30331_1_gram0

theorem box30331_1_checked : box30331_1.withAngles row30331Pattern row30331Orientation.signs row30331Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30331Pattern) (s := row30331Orientation.signs) (cuts := row30331Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box30331_1_gram0)
    box30331_1_start_eq box30331_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
