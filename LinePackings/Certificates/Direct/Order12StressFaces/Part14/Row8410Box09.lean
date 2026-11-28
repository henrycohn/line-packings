module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8410 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8410_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8410Pattern row8410Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box8410_9_start : Option (Grid 12) := box8410_9_startRows.map Grid.ofRows
private theorem box8410_9_start_eq : (some (angleStart row8410Pattern row8410Cuts (207112806300908, 207482242207841))) = box8410_9_start := by decide +kernel

private def box8410_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_9_start.bind (run row8410Orientation.signs 32 0x3210403121303210b285a285b475a26543712130321076b9b5a865a895b7b5a682a664a5b685a285a8657143437121303210a4b965a8b5a682a6b685a475a865b19495746582))).map Grid.toRows)
private def box8410_9_gram0_run0 : Option (Grid 12) := box8410_9_gram0_run0Rows.map Grid.ofRows
private theorem box8410_9_gram0_run0_eq : (box8410_9_start.bind (run row8410Orientation.signs 32 0x3210403121303210b285a285b475a26543712130321076b9b5a865a895b7b5a682a664a5b685a285a8657143437121303210a4b965a8b5a682a6b685a475a865b19495746582)) = box8410_9_gram0_run0 := by decide +kernel

private def box8410_9_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_9_gram0_run0.bind (run row8410Orientation.signs 3 0x321040312130))).map Grid.toRows)
private def box8410_9_gram0_run32 : Option (Grid 12) := box8410_9_gram0_run32Rows.map Grid.ofRows
private theorem box8410_9_gram0_run32_eq : (box8410_9_gram0_run0.bind (run row8410Orientation.signs 3 0x321040312130)) = box8410_9_gram0_run32 := by decide +kernel

private theorem box8410_9_gram0_run : box8410_9_start.bind (run row8410Orientation.signs 35 0x3210403121303210b285a285b475a26543712130321076b9b5a865a895b7b5a682a664a5b685a285a8657143437121303210a4b965a8b5a682a6b685a475a865b19495746582) = box8410_9_gram0_run32 :=
  run_from_eq row8410Orientation.signs 32 3 0x3210403121303210b285a285b475a26543712130321076b9b5a865a895b7b5a682a664a5b685a285a8657143437121303210a4b965a8b5a682a6b685a475a865b19495746582 box8410_9_gram0_run0_eq (box8410_9_gram0_run32_eq)

private def box8410_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_9_gram0_run32 0 0 1 11 (74258262961043) false).map Grid.toRows)
private def box8410_9_gram0_left : Option (Grid 12) := box8410_9_gram0_leftRows.map Grid.ofRows
private theorem box8410_9_gram0_left_eq : splitChild? row8410Orientation.signs box8410_9_gram0_run32 0 0 1 11 (74258262961043) false = box8410_9_gram0_left := by decide +kernel

private def box8410_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_9_gram0_run32 0 0 1 11 (74258262961043) true).map Grid.toRows)
private def box8410_9_gram0_right : Option (Grid 12) := box8410_9_gram0_rightRows.map Grid.ofRows
private theorem box8410_9_gram0_right_eq : splitChild? row8410Orientation.signs box8410_9_gram0_run32 0 0 1 11 (74258262961043) true = box8410_9_gram0_right := by decide +kernel

private def box8410_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_9_gram0_left.bind (run row8410Orientation.signs 7 0x71434371403171434371715451b9))).map Grid.toRows)
private def box8410_9_gram1_run0 : Option (Grid 12) := box8410_9_gram1_run0Rows.map Grid.ofRows
private theorem box8410_9_gram1_run0_eq : (box8410_9_gram0_left.bind (run row8410Orientation.signs 7 0x71434371403171434371715451b9)) = box8410_9_gram1_run0 := by decide +kernel

private theorem box8410_9_gram1_run : box8410_9_gram0_left.bind (run row8410Orientation.signs 7 0x71434371403171434371715451b9) = box8410_9_gram1_run0 :=
  box8410_9_gram1_run0_eq

private def box8410_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_9_gram1_run0 0 0 1 11 (14618191546757) false).map Grid.toRows)
private def box8410_9_gram1_left : Option (Grid 12) := box8410_9_gram1_leftRows.map Grid.ofRows
private theorem box8410_9_gram1_left_eq : splitChild? row8410Orientation.signs box8410_9_gram1_run0 0 0 1 11 (14618191546757) false = box8410_9_gram1_left := by decide +kernel

private def box8410_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_9_gram1_run0 0 0 1 11 (14618191546757) true).map Grid.toRows)
private def box8410_9_gram1_right : Option (Grid 12) := box8410_9_gram1_rightRows.map Grid.ofRows
private theorem box8410_9_gram1_right_eq : splitChild? row8410Orientation.signs box8410_9_gram1_run0 0 0 1 11 (14618191546757) true = box8410_9_gram1_right := by decide +kernel

private def box8410_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_9_gram1_left.bind (run row8410Orientation.signs 7 0xa154a491a1b951b9a1b771b4b491))).map Grid.toRows)
private def box8410_9_gram2_run0 : Option (Grid 12) := box8410_9_gram2_run0Rows.map Grid.ofRows
private theorem box8410_9_gram2_run0_eq : (box8410_9_gram1_left.bind (run row8410Orientation.signs 7 0xa154a491a1b951b9a1b771b4b491)) = box8410_9_gram2_run0 := by decide +kernel

private theorem box8410_9_gram2_run : box8410_9_gram1_left.bind (run row8410Orientation.signs 7 0xa154a491a1b951b9a1b771b4b491) = box8410_9_gram2_run0 :=
  box8410_9_gram2_run0_eq

def box8410_9_gram2 : Tree 12 := .close 7 0xa154a491a1b951b9a1b771b4b491
private theorem box8410_9_gram2_checked : box8410_9_gram2.checkToFrom row8410Orientation.signs (fun _ => false) box8410_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box8410_9_gram2_run (by decide +kernel)

private def box8410_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_9_gram1_right.bind (run row8410Orientation.signs 28 0x657076506075607450746052703140755074715471437031432051a951b740755074a1547154a491703151b7a1547154a491a1b9a1b751b7))).map Grid.toRows)
private def box8410_9_gram3_run0 : Option (Grid 12) := box8410_9_gram3_run0Rows.map Grid.ofRows
private theorem box8410_9_gram3_run0_eq : (box8410_9_gram1_right.bind (run row8410Orientation.signs 28 0x657076506075607450746052703140755074715471437031432051a951b740755074a1547154a491703151b7a1547154a491a1b9a1b751b7)) = box8410_9_gram3_run0 := by decide +kernel

private theorem box8410_9_gram3_run : box8410_9_gram1_right.bind (run row8410Orientation.signs 28 0x657076506075607450746052703140755074715471437031432051a951b740755074a1547154a491703151b7a1547154a491a1b9a1b751b7) = box8410_9_gram3_run0 :=
  box8410_9_gram3_run0_eq

def box8410_9_gram3 : Tree 12 := .close 28 0x657076506075607450746052703140755074715471437031432051a951b740755074a1547154a491703151b7a1547154a491a1b9a1b751b7
private theorem box8410_9_gram3_checked : box8410_9_gram3.checkToFrom row8410Orientation.signs (fun _ => false) box8410_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box8410_9_gram3_run (by decide +kernel)

def box8410_9_gram1 : Tree 12 := .split 7 0x71434371403171434371715451b9 1 11 (14618191546757) box8410_9_gram2 box8410_9_gram3
private theorem box8410_9_gram1_checked : box8410_9_gram1.checkToFrom row8410Orientation.signs (fun _ => false) box8410_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box8410_9_gram1_run box8410_9_gram1_left_eq box8410_9_gram1_right_eq box8410_9_gram2_checked box8410_9_gram3_checked

private theorem box8410_9_gram4_run : box8410_9_gram0_right.bind (run row8410Orientation.signs 0 0x0) = box8410_9_gram0_right :=
  run_from_zero row8410Orientation.signs 0 box8410_9_gram0_right

private def box8410_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_9_gram0_right 0 0 1 11 (140870252584442) false).map Grid.toRows)
private def box8410_9_gram4_left : Option (Grid 12) := box8410_9_gram4_leftRows.map Grid.ofRows
private theorem box8410_9_gram4_left_eq : splitChild? row8410Orientation.signs box8410_9_gram0_right 0 0 1 11 (140870252584442) false = box8410_9_gram4_left := by decide +kernel

private def box8410_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_9_gram0_right 0 0 1 11 (140870252584442) true).map Grid.toRows)
private def box8410_9_gram4_right : Option (Grid 12) := box8410_9_gram4_rightRows.map Grid.ofRows
private theorem box8410_9_gram4_right_eq : splitChild? row8410Orientation.signs box8410_9_gram0_right 0 0 1 11 (140870252584442) true = box8410_9_gram4_right := by decide +kernel

private def box8410_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_9_gram4_left.bind (run row8410Orientation.signs 19 0x65707650607560745074605270315074715471435170514043204075507471434371703171b9))).map Grid.toRows)
private def box8410_9_gram5_run0 : Option (Grid 12) := box8410_9_gram5_run0Rows.map Grid.ofRows
private theorem box8410_9_gram5_run0_eq : (box8410_9_gram4_left.bind (run row8410Orientation.signs 19 0x65707650607560745074605270315074715471435170514043204075507471434371703171b9)) = box8410_9_gram5_run0 := by decide +kernel

private theorem box8410_9_gram5_run : box8410_9_gram4_left.bind (run row8410Orientation.signs 19 0x65707650607560745074605270315074715471435170514043204075507471434371703171b9) = box8410_9_gram5_run0 :=
  box8410_9_gram5_run0_eq

def box8410_9_gram5 : Tree 12 := .close 19 0x65707650607560745074605270315074715471435170514043204075507471434371703171b9
private theorem box8410_9_gram5_checked : box8410_9_gram5.checkToFrom row8410Orientation.signs (fun _ => false) box8410_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box8410_9_gram5_run (by decide +kernel)

private def box8410_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_9_gram4_right.bind (run row8410Orientation.signs 2 0x93bab341))).map Grid.toRows)
private def box8410_9_gram6_run0 : Option (Grid 12) := box8410_9_gram6_run0Rows.map Grid.ofRows
private theorem box8410_9_gram6_run0_eq : (box8410_9_gram4_right.bind (run row8410Orientation.signs 2 0x93bab341)) = box8410_9_gram6_run0 := by decide +kernel

private theorem box8410_9_gram6_run : box8410_9_gram4_right.bind (run row8410Orientation.signs 2 0x93bab341) = box8410_9_gram6_run0 :=
  box8410_9_gram6_run0_eq

private def box8410_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_9_gram6_run0 0 0 4 11 (76267582809873) false).map Grid.toRows)
private def box8410_9_gram6_left : Option (Grid 12) := box8410_9_gram6_leftRows.map Grid.ofRows
private theorem box8410_9_gram6_left_eq : splitChild? row8410Orientation.signs box8410_9_gram6_run0 0 0 4 11 (76267582809873) false = box8410_9_gram6_left := by decide +kernel

private def box8410_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_9_gram6_run0 0 0 4 11 (76267582809873) true).map Grid.toRows)
private def box8410_9_gram6_right : Option (Grid 12) := box8410_9_gram6_rightRows.map Grid.ofRows
private theorem box8410_9_gram6_right_eq : splitChild? row8410Orientation.signs box8410_9_gram6_run0 0 0 4 11 (76267582809873) true = box8410_9_gram6_right := by decide +kernel

private def box8410_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_9_gram6_left.bind (run row8410Orientation.signs 11 0xb19791b471b4b1747143b43174b943a9a4b793b7b341))).map Grid.toRows)
private def box8410_9_gram7_run0 : Option (Grid 12) := box8410_9_gram7_run0Rows.map Grid.ofRows
private theorem box8410_9_gram7_run0_eq : (box8410_9_gram6_left.bind (run row8410Orientation.signs 11 0xb19791b471b4b1747143b43174b943a9a4b793b7b341)) = box8410_9_gram7_run0 := by decide +kernel

private theorem box8410_9_gram7_run : box8410_9_gram6_left.bind (run row8410Orientation.signs 11 0xb19791b471b4b1747143b43174b943a9a4b793b7b341) = box8410_9_gram7_run0 :=
  box8410_9_gram7_run0_eq

def box8410_9_gram7 : Tree 12 := .close 11 0xb19791b471b4b1747143b43174b943a9a4b793b7b341
private theorem box8410_9_gram7_checked : box8410_9_gram7.checkToFrom row8410Orientation.signs (fun _ => false) box8410_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box8410_9_gram7_run (by decide +kernel)

private def box8410_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_9_gram6_right.bind (run row8410Orientation.signs 16 0xa24343a2a43232412130432042a5a265426532a4659443a2a4b964b942b995b4))).map Grid.toRows)
private def box8410_9_gram8_run0 : Option (Grid 12) := box8410_9_gram8_run0Rows.map Grid.ofRows
private theorem box8410_9_gram8_run0_eq : (box8410_9_gram6_right.bind (run row8410Orientation.signs 16 0xa24343a2a43232412130432042a5a265426532a4659443a2a4b964b942b995b4)) = box8410_9_gram8_run0 := by decide +kernel

private theorem box8410_9_gram8_run : box8410_9_gram6_right.bind (run row8410Orientation.signs 16 0xa24343a2a43232412130432042a5a265426532a4659443a2a4b964b942b995b4) = box8410_9_gram8_run0 :=
  box8410_9_gram8_run0_eq

def box8410_9_gram8 : Tree 12 := .close 16 0xa24343a2a43232412130432042a5a265426532a4659443a2a4b964b942b995b4
private theorem box8410_9_gram8_checked : box8410_9_gram8.checkToFrom row8410Orientation.signs (fun _ => false) box8410_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box8410_9_gram8_run (by decide +kernel)

def box8410_9_gram6 : Tree 12 := .split 2 0x93bab341 4 11 (76267582809873) box8410_9_gram7 box8410_9_gram8
private theorem box8410_9_gram6_checked : box8410_9_gram6.checkToFrom row8410Orientation.signs (fun _ => false) box8410_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box8410_9_gram6_run box8410_9_gram6_left_eq box8410_9_gram6_right_eq box8410_9_gram7_checked box8410_9_gram8_checked

def box8410_9_gram4 : Tree 12 := .split 0 0x0 1 11 (140870252584442) box8410_9_gram5 box8410_9_gram6
private theorem box8410_9_gram4_checked : box8410_9_gram4.checkToFrom row8410Orientation.signs (fun _ => false) box8410_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box8410_9_gram4_run box8410_9_gram4_left_eq box8410_9_gram4_right_eq box8410_9_gram5_checked box8410_9_gram6_checked

def box8410_9_gram0 : Tree 12 := .split 35 0x3210403121303210b285a285b475a26543712130321076b9b5a865a895b7b5a682a664a5b685a285a8657143437121303210a4b965a8b5a682a6b685a475a865b19495746582 1 11 (74258262961043) box8410_9_gram1 box8410_9_gram4
private theorem box8410_9_gram0_checked : box8410_9_gram0.checkToFrom row8410Orientation.signs (fun _ => false) box8410_9_start = true :=
  Tree.checkToFrom_split_eq box8410_9_gram0_run box8410_9_gram0_left_eq box8410_9_gram0_right_eq box8410_9_gram1_checked box8410_9_gram4_checked

def box8410_9 : CoherenceTree 12 := .box box8410_9_gram0

theorem box8410_9_checked : box8410_9.withAngles row8410Pattern row8410Orientation.signs row8410Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8410Pattern) (s := row8410Orientation.signs) (cuts := row8410Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box8410_9_gram0)
    box8410_9_start_eq box8410_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
