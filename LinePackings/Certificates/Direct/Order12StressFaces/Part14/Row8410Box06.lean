module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8410 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8410_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8410Pattern row8410Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box8410_6_start : Option (Grid 12) := box8410_6_startRows.map Grid.ofRows
private theorem box8410_6_start_eq : (some (angleStart row8410Pattern row8410Cuts (206004498580110, 206373934487043))) = box8410_6_start := by decide +kernel

private def box8410_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_6_start.bind (run row8410Orientation.signs 32 0x32102130b285a285b475a865a26582653210b5a865a882a6b685a285a865437140312130321065a8b5a682a67143437121303210a4b9a865b1947143658221303210))).map Grid.toRows)
private def box8410_6_gram0_run0 : Option (Grid 12) := box8410_6_gram0_run0Rows.map Grid.ofRows
private theorem box8410_6_gram0_run0_eq : (box8410_6_start.bind (run row8410Orientation.signs 32 0x32102130b285a285b475a865a26582653210b5a865a882a6b685a285a865437140312130321065a8b5a682a67143437121303210a4b9a865b1947143658221303210)) = box8410_6_gram0_run0 := by decide +kernel

private def box8410_6_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_6_gram0_run0.bind (run row8410Orientation.signs 1 0x3210))).map Grid.toRows)
private def box8410_6_gram0_run32 : Option (Grid 12) := box8410_6_gram0_run32Rows.map Grid.ofRows
private theorem box8410_6_gram0_run32_eq : (box8410_6_gram0_run0.bind (run row8410Orientation.signs 1 0x3210)) = box8410_6_gram0_run32 := by decide +kernel

private theorem box8410_6_gram0_run : box8410_6_start.bind (run row8410Orientation.signs 33 0x32102130b285a285b475a865a26582653210b5a865a882a6b685a285a865437140312130321065a8b5a682a67143437121303210a4b9a865b1947143658221303210) = box8410_6_gram0_run32 :=
  run_from_eq row8410Orientation.signs 32 1 0x32102130b285a285b475a865a26582653210b5a865a882a6b685a285a865437140312130321065a8b5a682a67143437121303210a4b9a865b1947143658221303210 box8410_6_gram0_run0_eq (box8410_6_gram0_run32_eq)

private def box8410_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_6_gram0_run32 0 0 1 11 (69375888930234) false).map Grid.toRows)
private def box8410_6_gram0_left : Option (Grid 12) := box8410_6_gram0_leftRows.map Grid.ofRows
private theorem box8410_6_gram0_left_eq : splitChild? row8410Orientation.signs box8410_6_gram0_run32 0 0 1 11 (69375888930234) false = box8410_6_gram0_left := by decide +kernel

private def box8410_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_6_gram0_run32 0 0 1 11 (69375888930234) true).map Grid.toRows)
private def box8410_6_gram0_right : Option (Grid 12) := box8410_6_gram0_rightRows.map Grid.ofRows
private theorem box8410_6_gram0_right_eq : splitChild? row8410Orientation.signs box8410_6_gram0_run32 0 0 1 11 (69375888930234) true = box8410_6_gram0_right := by decide +kernel

private theorem box8410_6_gram1_run : box8410_6_gram0_left.bind (run row8410Orientation.signs 0 0x0) = box8410_6_gram0_left :=
  run_from_zero row8410Orientation.signs 0 box8410_6_gram0_left

private def box8410_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_6_gram0_left 0 0 1 11 (950412085847) false).map Grid.toRows)
private def box8410_6_gram1_left : Option (Grid 12) := box8410_6_gram1_leftRows.map Grid.ofRows
private theorem box8410_6_gram1_left_eq : splitChild? row8410Orientation.signs box8410_6_gram0_left 0 0 1 11 (950412085847) false = box8410_6_gram1_left := by decide +kernel

private def box8410_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_6_gram0_left 0 0 1 11 (950412085847) true).map Grid.toRows)
private def box8410_6_gram1_right : Option (Grid 12) := box8410_6_gram1_rightRows.map Grid.ofRows
private theorem box8410_6_gram1_right_eq : splitChild? row8410Orientation.signs box8410_6_gram0_left 0 0 1 11 (950412085847) true = box8410_6_gram1_right := by decide +kernel

private def box8410_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_6_gram1_left.bind (run row8410Orientation.signs 8 0x7154754174b971b951b991b495b1b491))).map Grid.toRows)
private def box8410_6_gram2_run0 : Option (Grid 12) := box8410_6_gram2_run0Rows.map Grid.ofRows
private theorem box8410_6_gram2_run0_eq : (box8410_6_gram1_left.bind (run row8410Orientation.signs 8 0x7154754174b971b951b991b495b1b491)) = box8410_6_gram2_run0 := by decide +kernel

private theorem box8410_6_gram2_run : box8410_6_gram1_left.bind (run row8410Orientation.signs 8 0x7154754174b971b951b991b495b1b491) = box8410_6_gram2_run0 :=
  box8410_6_gram2_run0_eq

def box8410_6_gram2 : Tree 12 := .close 8 0x7154754174b971b951b991b495b1b491
private theorem box8410_6_gram2_checked : box8410_6_gram2.checkToFrom row8410Orientation.signs (fun _ => false) box8410_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box8410_6_gram2_run (by decide +kernel)

private def box8410_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_6_gram1_right.bind (run row8410Orientation.signs 5 0xa491a1b971b9a1b7b491))).map Grid.toRows)
private def box8410_6_gram3_run0 : Option (Grid 12) := box8410_6_gram3_run0Rows.map Grid.ofRows
private theorem box8410_6_gram3_run0_eq : (box8410_6_gram1_right.bind (run row8410Orientation.signs 5 0xa491a1b971b9a1b7b491)) = box8410_6_gram3_run0 := by decide +kernel

private theorem box8410_6_gram3_run : box8410_6_gram1_right.bind (run row8410Orientation.signs 5 0xa491a1b971b9a1b7b491) = box8410_6_gram3_run0 :=
  box8410_6_gram3_run0_eq

private def box8410_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_6_gram3_run0 0 0 4 11 (72467191393897) false).map Grid.toRows)
private def box8410_6_gram3_left : Option (Grid 12) := box8410_6_gram3_leftRows.map Grid.ofRows
private theorem box8410_6_gram3_left_eq : splitChild? row8410Orientation.signs box8410_6_gram3_run0 0 0 4 11 (72467191393897) false = box8410_6_gram3_left := by decide +kernel

private def box8410_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_6_gram3_run0 0 0 4 11 (72467191393897) true).map Grid.toRows)
private def box8410_6_gram3_right : Option (Grid 12) := box8410_6_gram3_rightRows.map Grid.ofRows
private theorem box8410_6_gram3_right_eq : splitChild? row8410Orientation.signs box8410_6_gram3_run0 0 0 4 11 (72467191393897) true = box8410_6_gram3_right := by decide +kernel

private def box8410_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_6_gram3_left.bind (run row8410Orientation.signs 14 0xb1a991b7a154715474a951a951b795a4b5749574a154a4b974b951b9))).map Grid.toRows)
private def box8410_6_gram4_run0 : Option (Grid 12) := box8410_6_gram4_run0Rows.map Grid.ofRows
private theorem box8410_6_gram4_run0_eq : (box8410_6_gram3_left.bind (run row8410Orientation.signs 14 0xb1a991b7a154715474a951a951b795a4b5749574a154a4b974b951b9)) = box8410_6_gram4_run0 := by decide +kernel

private theorem box8410_6_gram4_run : box8410_6_gram3_left.bind (run row8410Orientation.signs 14 0xb1a991b7a154715474a951a951b795a4b5749574a154a4b974b951b9) = box8410_6_gram4_run0 :=
  box8410_6_gram4_run0_eq

def box8410_6_gram4 : Tree 12 := .close 14 0xb1a991b7a154715474a951a951b795a4b5749574a154a4b974b951b9
private theorem box8410_6_gram4_checked : box8410_6_gram4.checkToFrom row8410Orientation.signs (fun _ => false) box8410_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box8410_6_gram4_run (by decide +kernel)

private def box8410_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_6_gram3_right.bind (run row8410Orientation.signs 17 0x312021a881b432a4b174a1547154b4914371a4b974b942b971b951b791b4b194b574))).map Grid.toRows)
private def box8410_6_gram5_run0 : Option (Grid 12) := box8410_6_gram5_run0Rows.map Grid.ofRows
private theorem box8410_6_gram5_run0_eq : (box8410_6_gram3_right.bind (run row8410Orientation.signs 17 0x312021a881b432a4b174a1547154b4914371a4b974b942b971b951b791b4b194b574)) = box8410_6_gram5_run0 := by decide +kernel

private theorem box8410_6_gram5_run : box8410_6_gram3_right.bind (run row8410Orientation.signs 17 0x312021a881b432a4b174a1547154b4914371a4b974b942b971b951b791b4b194b574) = box8410_6_gram5_run0 :=
  box8410_6_gram5_run0_eq

def box8410_6_gram5 : Tree 12 := .close 17 0x312021a881b432a4b174a1547154b4914371a4b974b942b971b951b791b4b194b574
private theorem box8410_6_gram5_checked : box8410_6_gram5.checkToFrom row8410Orientation.signs (fun _ => false) box8410_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box8410_6_gram5_run (by decide +kernel)

def box8410_6_gram3 : Tree 12 := .split 5 0xa491a1b971b9a1b7b491 4 11 (72467191393897) box8410_6_gram4 box8410_6_gram5
private theorem box8410_6_gram3_checked : box8410_6_gram3.checkToFrom row8410Orientation.signs (fun _ => false) box8410_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box8410_6_gram3_run box8410_6_gram3_left_eq box8410_6_gram3_right_eq box8410_6_gram4_checked box8410_6_gram5_checked

def box8410_6_gram1 : Tree 12 := .split 0 0x0 1 11 (950412085847) box8410_6_gram2 box8410_6_gram3
private theorem box8410_6_gram1_checked : box8410_6_gram1.checkToFrom row8410Orientation.signs (fun _ => false) box8410_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box8410_6_gram1_run box8410_6_gram1_left_eq box8410_6_gram1_right_eq box8410_6_gram2_checked box8410_6_gram3_checked

private theorem box8410_6_gram6_run : box8410_6_gram0_right.bind (run row8410Orientation.signs 0 0x0) = box8410_6_gram0_right :=
  run_from_zero row8410Orientation.signs 0 box8410_6_gram0_right

private def box8410_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_6_gram0_right 0 0 1 11 (137874911708638) false).map Grid.toRows)
private def box8410_6_gram6_left : Option (Grid 12) := box8410_6_gram6_leftRows.map Grid.ofRows
private theorem box8410_6_gram6_left_eq : splitChild? row8410Orientation.signs box8410_6_gram0_right 0 0 1 11 (137874911708638) false = box8410_6_gram6_left := by decide +kernel

private def box8410_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_6_gram0_right 0 0 1 11 (137874911708638) true).map Grid.toRows)
private def box8410_6_gram6_right : Option (Grid 12) := box8410_6_gram6_rightRows.map Grid.ofRows
private theorem box8410_6_gram6_right_eq : splitChild? row8410Orientation.signs box8410_6_gram0_right 0 0 1 11 (137874911708638) true = box8410_6_gram6_right := by decide +kernel

private def box8410_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_6_gram6_left.bind (run row8410Orientation.signs 19 0xa052a042a031a1b742a5a1547154a2437143a432324051404320421040755074a073703171b9))).map Grid.toRows)
private def box8410_6_gram7_run0 : Option (Grid 12) := box8410_6_gram7_run0Rows.map Grid.ofRows
private theorem box8410_6_gram7_run0_eq : (box8410_6_gram6_left.bind (run row8410Orientation.signs 19 0xa052a042a031a1b742a5a1547154a2437143a432324051404320421040755074a073703171b9)) = box8410_6_gram7_run0 := by decide +kernel

private theorem box8410_6_gram7_run : box8410_6_gram6_left.bind (run row8410Orientation.signs 19 0xa052a042a031a1b742a5a1547154a2437143a432324051404320421040755074a073703171b9) = box8410_6_gram7_run0 :=
  box8410_6_gram7_run0_eq

def box8410_6_gram7 : Tree 12 := .close 19 0xa052a042a031a1b742a5a1547154a2437143a432324051404320421040755074a073703171b9
private theorem box8410_6_gram7_checked : box8410_6_gram7.checkToFrom row8410Orientation.signs (fun _ => false) box8410_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box8410_6_gram7_run (by decide +kernel)

private def box8410_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_6_gram6_right.bind (run row8410Orientation.signs 3 0x93baa1b9b341))).map Grid.toRows)
private def box8410_6_gram8_run0 : Option (Grid 12) := box8410_6_gram8_run0Rows.map Grid.ofRows
private theorem box8410_6_gram8_run0_eq : (box8410_6_gram6_right.bind (run row8410Orientation.signs 3 0x93baa1b9b341)) = box8410_6_gram8_run0 := by decide +kernel

private theorem box8410_6_gram8_run : box8410_6_gram6_right.bind (run row8410Orientation.signs 3 0x93baa1b9b341) = box8410_6_gram8_run0 :=
  box8410_6_gram8_run0_eq

private def box8410_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_6_gram8_run0 0 0 4 11 (78772856389540) false).map Grid.toRows)
private def box8410_6_gram8_left : Option (Grid 12) := box8410_6_gram8_leftRows.map Grid.ofRows
private theorem box8410_6_gram8_left_eq : splitChild? row8410Orientation.signs box8410_6_gram8_run0 0 0 4 11 (78772856389540) false = box8410_6_gram8_left := by decide +kernel

private def box8410_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_6_gram8_run0 0 0 4 11 (78772856389540) true).map Grid.toRows)
private def box8410_6_gram8_right : Option (Grid 12) := box8410_6_gram8_rightRows.map Grid.ofRows
private theorem box8410_6_gram8_right_eq : splitChild? row8410Orientation.signs box8410_6_gram8_run0 0 0 4 11 (78772856389540) true = box8410_6_gram8_right := by decide +kernel

private def box8410_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_6_gram8_left.bind (run row8410Orientation.signs 10 0xb174b193714343b1b341b43143a9a4b793b7b341))).map Grid.toRows)
private def box8410_6_gram9_run0 : Option (Grid 12) := box8410_6_gram9_run0Rows.map Grid.ofRows
private theorem box8410_6_gram9_run0_eq : (box8410_6_gram8_left.bind (run row8410Orientation.signs 10 0xb174b193714343b1b341b43143a9a4b793b7b341)) = box8410_6_gram9_run0 := by decide +kernel

private theorem box8410_6_gram9_run : box8410_6_gram8_left.bind (run row8410Orientation.signs 10 0xb174b193714343b1b341b43143a9a4b793b7b341) = box8410_6_gram9_run0 :=
  box8410_6_gram9_run0_eq

def box8410_6_gram9 : Tree 12 := .close 10 0xb174b193714343b1b341b43143a9a4b793b7b341
private theorem box8410_6_gram9_checked : box8410_6_gram9.checkToFrom row8410Orientation.signs (fun _ => false) box8410_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box8410_6_gram9_run (by decide +kernel)

private def box8410_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_6_gram8_right.bind (run row8410Orientation.signs 14 0xa173714343a2a13232412130432032a443a242a942a5a465a4b964b9))).map Grid.toRows)
private def box8410_6_gram10_run0 : Option (Grid 12) := box8410_6_gram10_run0Rows.map Grid.ofRows
private theorem box8410_6_gram10_run0_eq : (box8410_6_gram8_right.bind (run row8410Orientation.signs 14 0xa173714343a2a13232412130432032a443a242a942a5a465a4b964b9)) = box8410_6_gram10_run0 := by decide +kernel

private theorem box8410_6_gram10_run : box8410_6_gram8_right.bind (run row8410Orientation.signs 14 0xa173714343a2a13232412130432032a443a242a942a5a465a4b964b9) = box8410_6_gram10_run0 :=
  box8410_6_gram10_run0_eq

def box8410_6_gram10 : Tree 12 := .close 14 0xa173714343a2a13232412130432032a443a242a942a5a465a4b964b9
private theorem box8410_6_gram10_checked : box8410_6_gram10.checkToFrom row8410Orientation.signs (fun _ => false) box8410_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box8410_6_gram10_run (by decide +kernel)

def box8410_6_gram8 : Tree 12 := .split 3 0x93baa1b9b341 4 11 (78772856389540) box8410_6_gram9 box8410_6_gram10
private theorem box8410_6_gram8_checked : box8410_6_gram8.checkToFrom row8410Orientation.signs (fun _ => false) box8410_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box8410_6_gram8_run box8410_6_gram8_left_eq box8410_6_gram8_right_eq box8410_6_gram9_checked box8410_6_gram10_checked

def box8410_6_gram6 : Tree 12 := .split 0 0x0 1 11 (137874911708638) box8410_6_gram7 box8410_6_gram8
private theorem box8410_6_gram6_checked : box8410_6_gram6.checkToFrom row8410Orientation.signs (fun _ => false) box8410_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box8410_6_gram6_run box8410_6_gram6_left_eq box8410_6_gram6_right_eq box8410_6_gram7_checked box8410_6_gram8_checked

def box8410_6_gram0 : Tree 12 := .split 33 0x32102130b285a285b475a865a26582653210b5a865a882a6b685a285a865437140312130321065a8b5a682a67143437121303210a4b9a865b1947143658221303210 1 11 (69375888930234) box8410_6_gram1 box8410_6_gram6
private theorem box8410_6_gram0_checked : box8410_6_gram0.checkToFrom row8410Orientation.signs (fun _ => false) box8410_6_start = true :=
  Tree.checkToFrom_split_eq box8410_6_gram0_run box8410_6_gram0_left_eq box8410_6_gram0_right_eq box8410_6_gram1_checked box8410_6_gram6_checked

def box8410_6 : CoherenceTree 12 := .box box8410_6_gram0

theorem box8410_6_checked : box8410_6.withAngles row8410Pattern row8410Orientation.signs row8410Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8410Pattern) (s := row8410Orientation.signs) (cuts := row8410Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box8410_6_gram0)
    box8410_6_start_eq box8410_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
