module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8410 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8410_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8410Pattern row8410Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box8410_0_start : Option (Grid 12) := box8410_0_startRows.map Grid.ofRows
private theorem box8410_0_start_eq : (some (angleStart row8410Pattern row8410Cuts (203787883138514, 204157319045446))) = box8410_0_start := by decide +kernel

private def box8410_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_0_start.bind (run row8410Orientation.signs 17 0x321071434371403121303210a4b9b475a475a265b194957471436582437121303210))).map Grid.toRows)
private def box8410_0_gram0_run0 : Option (Grid 12) := box8410_0_gram0_run0Rows.map Grid.ofRows
private theorem box8410_0_gram0_run0_eq : (box8410_0_start.bind (run row8410Orientation.signs 17 0x321071434371403121303210a4b9b475a475a265b194957471436582437121303210)) = box8410_0_gram0_run0 := by decide +kernel

private theorem box8410_0_gram0_run : box8410_0_start.bind (run row8410Orientation.signs 17 0x321071434371403121303210a4b9b475a475a265b194957471436582437121303210) = box8410_0_gram0_run0 :=
  box8410_0_gram0_run0_eq

private def box8410_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_0_gram0_run0 0 0 1 11 (60059071749934) false).map Grid.toRows)
private def box8410_0_gram0_left : Option (Grid 12) := box8410_0_gram0_leftRows.map Grid.ofRows
private theorem box8410_0_gram0_left_eq : splitChild? row8410Orientation.signs box8410_0_gram0_run0 0 0 1 11 (60059071749934) false = box8410_0_gram0_left := by decide +kernel

private def box8410_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_0_gram0_run0 0 0 1 11 (60059071749934) true).map Grid.toRows)
private def box8410_0_gram0_right : Option (Grid 12) := box8410_0_gram0_rightRows.map Grid.ofRows
private theorem box8410_0_gram0_right_eq : splitChild? row8410Orientation.signs box8410_0_gram0_run0 0 0 1 11 (60059071749934) true = box8410_0_gram0_right := by decide +kernel

private def box8410_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_0_gram0_left.bind (run row8410Orientation.signs 3 0x715451b9b574))).map Grid.toRows)
private def box8410_0_gram1_run0 : Option (Grid 12) := box8410_0_gram1_run0Rows.map Grid.ofRows
private theorem box8410_0_gram1_run0_eq : (box8410_0_gram0_left.bind (run row8410Orientation.signs 3 0x715451b9b574)) = box8410_0_gram1_run0 := by decide +kernel

private theorem box8410_0_gram1_run : box8410_0_gram0_left.bind (run row8410Orientation.signs 3 0x715451b9b574) = box8410_0_gram1_run0 :=
  box8410_0_gram1_run0_eq

private def box8410_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_0_gram1_run0 0 0 1 11 (-10174072076906) false).map Grid.toRows)
private def box8410_0_gram1_left : Option (Grid 12) := box8410_0_gram1_leftRows.map Grid.ofRows
private theorem box8410_0_gram1_left_eq : splitChild? row8410Orientation.signs box8410_0_gram1_run0 0 0 1 11 (-10174072076906) false = box8410_0_gram1_left := by decide +kernel

private def box8410_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_0_gram1_run0 0 0 1 11 (-10174072076906) true).map Grid.toRows)
private def box8410_0_gram1_right : Option (Grid 12) := box8410_0_gram1_rightRows.map Grid.ofRows
private theorem box8410_0_gram1_right_eq : splitChild? row8410Orientation.signs box8410_0_gram1_run0 0 0 1 11 (-10174072076906) true = box8410_0_gram1_right := by decide +kernel

private def box8410_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_0_gram1_left.bind (run row8410Orientation.signs 7 0x754171b951b974a9a4b791b4b491))).map Grid.toRows)
private def box8410_0_gram2_run0 : Option (Grid 12) := box8410_0_gram2_run0Rows.map Grid.ofRows
private theorem box8410_0_gram2_run0_eq : (box8410_0_gram1_left.bind (run row8410Orientation.signs 7 0x754171b951b974a9a4b791b4b491)) = box8410_0_gram2_run0 := by decide +kernel

private theorem box8410_0_gram2_run : box8410_0_gram1_left.bind (run row8410Orientation.signs 7 0x754171b951b974a9a4b791b4b491) = box8410_0_gram2_run0 :=
  box8410_0_gram2_run0_eq

def box8410_0_gram2 : Tree 12 := .close 7 0x754171b951b974a9a4b791b4b491
private theorem box8410_0_gram2_checked : box8410_0_gram2.checkToFrom row8410Orientation.signs (fun _ => false) box8410_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box8410_0_gram2_run (by decide +kernel)

private def box8410_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_0_gram1_right.bind (run row8410Orientation.signs 29 0x403242a132a1a231a42132402140432042104075a154a49170312130321051a9a1547154a491514021404075507470314031a1b971b9a1b74371))).map Grid.toRows)
private def box8410_0_gram3_run0 : Option (Grid 12) := box8410_0_gram3_run0Rows.map Grid.ofRows
private theorem box8410_0_gram3_run0_eq : (box8410_0_gram1_right.bind (run row8410Orientation.signs 29 0x403242a132a1a231a42132402140432042104075a154a49170312130321051a9a1547154a491514021404075507470314031a1b971b9a1b74371)) = box8410_0_gram3_run0 := by decide +kernel

private theorem box8410_0_gram3_run : box8410_0_gram1_right.bind (run row8410Orientation.signs 29 0x403242a132a1a231a42132402140432042104075a154a49170312130321051a9a1547154a491514021404075507470314031a1b971b9a1b74371) = box8410_0_gram3_run0 :=
  box8410_0_gram3_run0_eq

def box8410_0_gram3 : Tree 12 := .close 29 0x403242a132a1a231a42132402140432042104075a154a49170312130321051a9a1547154a491514021404075507470314031a1b971b9a1b74371
private theorem box8410_0_gram3_checked : box8410_0_gram3.checkToFrom row8410Orientation.signs (fun _ => false) box8410_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box8410_0_gram3_run (by decide +kernel)

def box8410_0_gram1 : Tree 12 := .split 3 0x715451b9b574 1 11 (-10174072076906) box8410_0_gram2 box8410_0_gram3
private theorem box8410_0_gram1_checked : box8410_0_gram1.checkToFrom row8410Orientation.signs (fun _ => false) box8410_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box8410_0_gram1_run box8410_0_gram1_left_eq box8410_0_gram1_right_eq box8410_0_gram2_checked box8410_0_gram3_checked

private theorem box8410_0_gram4_run : box8410_0_gram0_right.bind (run row8410Orientation.signs 0 0x0) = box8410_0_gram0_right :=
  run_from_zero row8410Orientation.signs 0 box8410_0_gram0_right

private def box8410_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_0_gram0_right 0 0 1 11 (132108195397690) false).map Grid.toRows)
private def box8410_0_gram4_left : Option (Grid 12) := box8410_0_gram4_leftRows.map Grid.ofRows
private theorem box8410_0_gram4_left_eq : splitChild? row8410Orientation.signs box8410_0_gram0_right 0 0 1 11 (132108195397690) false = box8410_0_gram4_left := by decide +kernel

private def box8410_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_0_gram0_right 0 0 1 11 (132108195397690) true).map Grid.toRows)
private def box8410_0_gram4_right : Option (Grid 12) := box8410_0_gram4_rightRows.map Grid.ofRows
private theorem box8410_0_gram4_right_eq : splitChild? row8410Orientation.signs box8410_0_gram0_right 0 0 1 11 (132108195397690) true = box8410_0_gram4_right := by decide +kernel

private def box8410_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_0_gram4_left.bind (run row8410Orientation.signs 10 0x42a3a243a43232404320421040755074703171b9))).map Grid.toRows)
private def box8410_0_gram5_run0 : Option (Grid 12) := box8410_0_gram5_run0Rows.map Grid.ofRows
private theorem box8410_0_gram5_run0_eq : (box8410_0_gram4_left.bind (run row8410Orientation.signs 10 0x42a3a243a43232404320421040755074703171b9)) = box8410_0_gram5_run0 := by decide +kernel

private theorem box8410_0_gram5_run : box8410_0_gram4_left.bind (run row8410Orientation.signs 10 0x42a3a243a43232404320421040755074703171b9) = box8410_0_gram5_run0 :=
  box8410_0_gram5_run0_eq

def box8410_0_gram5 : Tree 12 := .close 10 0x42a3a243a43232404320421040755074703171b9
private theorem box8410_0_gram5_checked : box8410_0_gram5.checkToFrom row8410Orientation.signs (fun _ => false) box8410_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box8410_0_gram5_run (by decide +kernel)

private def box8410_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_0_gram4_right.bind (run row8410Orientation.signs 1 0xa1b9))).map Grid.toRows)
private def box8410_0_gram6_run0 : Option (Grid 12) := box8410_0_gram6_run0Rows.map Grid.ofRows
private theorem box8410_0_gram6_run0_eq : (box8410_0_gram4_right.bind (run row8410Orientation.signs 1 0xa1b9)) = box8410_0_gram6_run0 := by decide +kernel

private theorem box8410_0_gram6_run : box8410_0_gram4_right.bind (run row8410Orientation.signs 1 0xa1b9) = box8410_0_gram6_run0 :=
  box8410_0_gram6_run0_eq

private def box8410_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_0_gram6_run0 0 0 4 11 (82161518035930) false).map Grid.toRows)
private def box8410_0_gram6_left : Option (Grid 12) := box8410_0_gram6_leftRows.map Grid.ofRows
private theorem box8410_0_gram6_left_eq : splitChild? row8410Orientation.signs box8410_0_gram6_run0 0 0 4 11 (82161518035930) false = box8410_0_gram6_left := by decide +kernel

private def box8410_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_0_gram6_run0 0 0 4 11 (82161518035930) true).map Grid.toRows)
private def box8410_0_gram6_right : Option (Grid 12) := box8410_0_gram6_rightRows.map Grid.ofRows
private theorem box8410_0_gram6_right_eq : splitChild? row8410Orientation.signs box8410_0_gram6_run0 0 0 4 11 (82161518035930) true = box8410_0_gram6_right := by decide +kernel

private def box8410_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_0_gram6_left.bind (run row8410Orientation.signs 8 0x743171b971a943b7a1b771b4b174b341))).map Grid.toRows)
private def box8410_0_gram7_run0 : Option (Grid 12) := box8410_0_gram7_run0Rows.map Grid.ofRows
private theorem box8410_0_gram7_run0_eq : (box8410_0_gram6_left.bind (run row8410Orientation.signs 8 0x743171b971a943b7a1b771b4b174b341)) = box8410_0_gram7_run0 := by decide +kernel

private theorem box8410_0_gram7_run : box8410_0_gram6_left.bind (run row8410Orientation.signs 8 0x743171b971a943b7a1b771b4b174b341) = box8410_0_gram7_run0 :=
  box8410_0_gram7_run0_eq

def box8410_0_gram7 : Tree 12 := .close 8 0x743171b971a943b7a1b771b4b174b341
private theorem box8410_0_gram7_checked : box8410_0_gram7.checkToFrom row8410Orientation.signs (fun _ => false) box8410_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box8410_0_gram7_run (by decide +kernel)

private def box8410_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_0_gram6_right.bind (run row8410Orientation.signs 22 0x21404230213043204210407532a4507443a143717031a1b942a971a9a1b742a57154a4b9518787b587b4b574))).map Grid.toRows)
private def box8410_0_gram8_run0 : Option (Grid 12) := box8410_0_gram8_run0Rows.map Grid.ofRows
private theorem box8410_0_gram8_run0_eq : (box8410_0_gram6_right.bind (run row8410Orientation.signs 22 0x21404230213043204210407532a4507443a143717031a1b942a971a9a1b742a57154a4b9518787b587b4b574)) = box8410_0_gram8_run0 := by decide +kernel

private theorem box8410_0_gram8_run : box8410_0_gram6_right.bind (run row8410Orientation.signs 22 0x21404230213043204210407532a4507443a143717031a1b942a971a9a1b742a57154a4b9518787b587b4b574) = box8410_0_gram8_run0 :=
  box8410_0_gram8_run0_eq

def box8410_0_gram8 : Tree 12 := .close 22 0x21404230213043204210407532a4507443a143717031a1b942a971a9a1b742a57154a4b9518787b587b4b574
private theorem box8410_0_gram8_checked : box8410_0_gram8.checkToFrom row8410Orientation.signs (fun _ => false) box8410_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box8410_0_gram8_run (by decide +kernel)

def box8410_0_gram6 : Tree 12 := .split 1 0xa1b9 4 11 (82161518035930) box8410_0_gram7 box8410_0_gram8
private theorem box8410_0_gram6_checked : box8410_0_gram6.checkToFrom row8410Orientation.signs (fun _ => false) box8410_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box8410_0_gram6_run box8410_0_gram6_left_eq box8410_0_gram6_right_eq box8410_0_gram7_checked box8410_0_gram8_checked

def box8410_0_gram4 : Tree 12 := .split 0 0x0 1 11 (132108195397690) box8410_0_gram5 box8410_0_gram6
private theorem box8410_0_gram4_checked : box8410_0_gram4.checkToFrom row8410Orientation.signs (fun _ => false) box8410_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box8410_0_gram4_run box8410_0_gram4_left_eq box8410_0_gram4_right_eq box8410_0_gram5_checked box8410_0_gram6_checked

def box8410_0_gram0 : Tree 12 := .split 17 0x321071434371403121303210a4b9b475a475a265b194957471436582437121303210 1 11 (60059071749934) box8410_0_gram1 box8410_0_gram4
private theorem box8410_0_gram0_checked : box8410_0_gram0.checkToFrom row8410Orientation.signs (fun _ => false) box8410_0_start = true :=
  Tree.checkToFrom_split_eq box8410_0_gram0_run box8410_0_gram0_left_eq box8410_0_gram0_right_eq box8410_0_gram1_checked box8410_0_gram4_checked

def box8410_0 : CoherenceTree 12 := .box box8410_0_gram0

theorem box8410_0_checked : box8410_0.withAngles row8410Pattern row8410Orientation.signs row8410Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8410Pattern) (s := row8410Orientation.signs) (cuts := row8410Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box8410_0_gram0)
    box8410_0_start_eq box8410_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
