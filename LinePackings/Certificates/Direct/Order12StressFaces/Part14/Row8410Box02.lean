module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8410 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8410_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8410Pattern row8410Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box8410_2_start : Option (Grid 12) := box8410_2_startRows.map Grid.ofRows
private theorem box8410_2_start_eq : (some (angleStart row8410Pattern row8410Cuts (204526754952379, 204896190859312))) = box8410_2_start := by decide +kernel

private def box8410_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_2_start.bind (run row8410Orientation.signs 13 0x403121303210a4b953a7b475a475b19495747143437121303210))).map Grid.toRows)
private def box8410_2_gram0_run0 : Option (Grid 12) := box8410_2_gram0_run0Rows.map Grid.ofRows
private theorem box8410_2_gram0_run0_eq : (box8410_2_start.bind (run row8410Orientation.signs 13 0x403121303210a4b953a7b475a475b19495747143437121303210)) = box8410_2_gram0_run0 := by decide +kernel

private theorem box8410_2_gram0_run : box8410_2_start.bind (run row8410Orientation.signs 13 0x403121303210a4b953a7b475a475b19495747143437121303210) = box8410_2_gram0_run0 :=
  box8410_2_gram0_run0_eq

private def box8410_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_2_gram0_run0 0 0 1 11 (63101753785096) false).map Grid.toRows)
private def box8410_2_gram0_left : Option (Grid 12) := box8410_2_gram0_leftRows.map Grid.ofRows
private theorem box8410_2_gram0_left_eq : splitChild? row8410Orientation.signs box8410_2_gram0_run0 0 0 1 11 (63101753785096) false = box8410_2_gram0_left := by decide +kernel

private def box8410_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_2_gram0_run0 0 0 1 11 (63101753785096) true).map Grid.toRows)
private def box8410_2_gram0_right : Option (Grid 12) := box8410_2_gram0_rightRows.map Grid.ofRows
private theorem box8410_2_gram0_right_eq : splitChild? row8410Orientation.signs box8410_2_gram0_run0 0 0 1 11 (63101753785096) true = box8410_2_gram0_right := by decide +kernel

private def box8410_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_2_gram0_left.bind (run row8410Orientation.signs 3 0x715451b9b574))).map Grid.toRows)
private def box8410_2_gram1_run0 : Option (Grid 12) := box8410_2_gram1_run0Rows.map Grid.ofRows
private theorem box8410_2_gram1_run0_eq : (box8410_2_gram0_left.bind (run row8410Orientation.signs 3 0x715451b9b574)) = box8410_2_gram1_run0 := by decide +kernel

private theorem box8410_2_gram1_run : box8410_2_gram0_left.bind (run row8410Orientation.signs 3 0x715451b9b574) = box8410_2_gram1_run0 :=
  box8410_2_gram1_run0_eq

private def box8410_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_2_gram1_run0 0 0 1 11 (-7795464752012) false).map Grid.toRows)
private def box8410_2_gram1_left : Option (Grid 12) := box8410_2_gram1_leftRows.map Grid.ofRows
private theorem box8410_2_gram1_left_eq : splitChild? row8410Orientation.signs box8410_2_gram1_run0 0 0 1 11 (-7795464752012) false = box8410_2_gram1_left := by decide +kernel

private def box8410_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_2_gram1_run0 0 0 1 11 (-7795464752012) true).map Grid.toRows)
private def box8410_2_gram1_right : Option (Grid 12) := box8410_2_gram1_rightRows.map Grid.ofRows
private theorem box8410_2_gram1_right_eq : splitChild? row8410Orientation.signs box8410_2_gram1_run0 0 0 1 11 (-7795464752012) true = box8410_2_gram1_right := by decide +kernel

private def box8410_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_2_gram1_left.bind (run row8410Orientation.signs 8 0x754171b951b974a9a4b791b495b1b491))).map Grid.toRows)
private def box8410_2_gram2_run0 : Option (Grid 12) := box8410_2_gram2_run0Rows.map Grid.ofRows
private theorem box8410_2_gram2_run0_eq : (box8410_2_gram1_left.bind (run row8410Orientation.signs 8 0x754171b951b974a9a4b791b495b1b491)) = box8410_2_gram2_run0 := by decide +kernel

private theorem box8410_2_gram2_run : box8410_2_gram1_left.bind (run row8410Orientation.signs 8 0x754171b951b974a9a4b791b495b1b491) = box8410_2_gram2_run0 :=
  box8410_2_gram2_run0_eq

def box8410_2_gram2 : Tree 12 := .close 8 0x754171b951b974a9a4b791b495b1b491
private theorem box8410_2_gram2_checked : box8410_2_gram2.checkToFrom row8410Orientation.signs (fun _ => false) box8410_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box8410_2_gram2_run (by decide +kernel)

private def box8410_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_2_gram1_right.bind (run row8410Orientation.signs 4 0xa491a1b9a1b7b491))).map Grid.toRows)
private def box8410_2_gram3_run0 : Option (Grid 12) := box8410_2_gram3_run0Rows.map Grid.ofRows
private theorem box8410_2_gram3_run0_eq : (box8410_2_gram1_right.bind (run row8410Orientation.signs 4 0xa491a1b9a1b7b491)) = box8410_2_gram3_run0 := by decide +kernel

private theorem box8410_2_gram3_run : box8410_2_gram1_right.bind (run row8410Orientation.signs 4 0xa491a1b9a1b7b491) = box8410_2_gram3_run0 :=
  box8410_2_gram3_run0_eq

private def box8410_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_2_gram3_run0 0 0 4 11 (69637269234728) false).map Grid.toRows)
private def box8410_2_gram3_left : Option (Grid 12) := box8410_2_gram3_leftRows.map Grid.ofRows
private theorem box8410_2_gram3_left_eq : splitChild? row8410Orientation.signs box8410_2_gram3_run0 0 0 4 11 (69637269234728) false = box8410_2_gram3_left := by decide +kernel

private def box8410_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_2_gram3_run0 0 0 4 11 (69637269234728) true).map Grid.toRows)
private def box8410_2_gram3_right : Option (Grid 12) := box8410_2_gram3_rightRows.map Grid.ofRows
private theorem box8410_2_gram3_right_eq : splitChild? row8410Orientation.signs box8410_2_gram3_run0 0 0 4 11 (69637269234728) true = box8410_2_gram3_right := by decide +kernel

private def box8410_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_2_gram3_left.bind (run row8410Orientation.signs 11 0xb1a7a15471547143437174a971a951a995a4a154a4b9))).map Grid.toRows)
private def box8410_2_gram4_run0 : Option (Grid 12) := box8410_2_gram4_run0Rows.map Grid.ofRows
private theorem box8410_2_gram4_run0_eq : (box8410_2_gram3_left.bind (run row8410Orientation.signs 11 0xb1a7a15471547143437174a971a951a995a4a154a4b9)) = box8410_2_gram4_run0 := by decide +kernel

private theorem box8410_2_gram4_run : box8410_2_gram3_left.bind (run row8410Orientation.signs 11 0xb1a7a15471547143437174a971a951a995a4a154a4b9) = box8410_2_gram4_run0 :=
  box8410_2_gram4_run0_eq

def box8410_2_gram4 : Tree 12 := .close 11 0xb1a7a15471547143437174a971a951a995a4a154a4b9
private theorem box8410_2_gram4_checked : box8410_2_gram4.checkToFrom row8410Orientation.signs (fun _ => false) box8410_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box8410_2_gram4_run (by decide +kernel)

private def box8410_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_2_gram3_right.bind (run row8410Orientation.signs 7 0x41a551a4a154a4b9518787b481b4))).map Grid.toRows)
private def box8410_2_gram5_run0 : Option (Grid 12) := box8410_2_gram5_run0Rows.map Grid.ofRows
private theorem box8410_2_gram5_run0_eq : (box8410_2_gram3_right.bind (run row8410Orientation.signs 7 0x41a551a4a154a4b9518787b481b4)) = box8410_2_gram5_run0 := by decide +kernel

private theorem box8410_2_gram5_run : box8410_2_gram3_right.bind (run row8410Orientation.signs 7 0x41a551a4a154a4b9518787b481b4) = box8410_2_gram5_run0 :=
  box8410_2_gram5_run0_eq

def box8410_2_gram5 : Tree 12 := .close 7 0x41a551a4a154a4b9518787b481b4
private theorem box8410_2_gram5_checked : box8410_2_gram5.checkToFrom row8410Orientation.signs (fun _ => false) box8410_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box8410_2_gram5_run (by decide +kernel)

def box8410_2_gram3 : Tree 12 := .split 4 0xa491a1b9a1b7b491 4 11 (69637269234728) box8410_2_gram4 box8410_2_gram5
private theorem box8410_2_gram3_checked : box8410_2_gram3.checkToFrom row8410Orientation.signs (fun _ => false) box8410_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box8410_2_gram3_run box8410_2_gram3_left_eq box8410_2_gram3_right_eq box8410_2_gram4_checked box8410_2_gram5_checked

def box8410_2_gram1 : Tree 12 := .split 3 0x715451b9b574 1 11 (-7795464752012) box8410_2_gram2 box8410_2_gram3
private theorem box8410_2_gram1_checked : box8410_2_gram1.checkToFrom row8410Orientation.signs (fun _ => false) box8410_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box8410_2_gram1_run box8410_2_gram1_left_eq box8410_2_gram1_right_eq box8410_2_gram2_checked box8410_2_gram3_checked

private def box8410_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_2_gram0_right.bind (run row8410Orientation.signs 1 0xa265))).map Grid.toRows)
private def box8410_2_gram6_run0 : Option (Grid 12) := box8410_2_gram6_run0Rows.map Grid.ofRows
private theorem box8410_2_gram6_run0_eq : (box8410_2_gram0_right.bind (run row8410Orientation.signs 1 0xa265)) = box8410_2_gram6_run0 := by decide +kernel

private theorem box8410_2_gram6_run : box8410_2_gram0_right.bind (run row8410Orientation.signs 1 0xa265) = box8410_2_gram6_run0 :=
  box8410_2_gram6_run0_eq

private def box8410_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_2_gram6_run0 0 0 1 11 (133998972322204) false).map Grid.toRows)
private def box8410_2_gram6_left : Option (Grid 12) := box8410_2_gram6_leftRows.map Grid.ofRows
private theorem box8410_2_gram6_left_eq : splitChild? row8410Orientation.signs box8410_2_gram6_run0 0 0 1 11 (133998972322204) false = box8410_2_gram6_left := by decide +kernel

private def box8410_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_2_gram6_run0 0 0 1 11 (133998972322204) true).map Grid.toRows)
private def box8410_2_gram6_right : Option (Grid 12) := box8410_2_gram6_rightRows.map Grid.ofRows
private theorem box8410_2_gram6_right_eq : splitChild? row8410Orientation.signs box8410_2_gram6_run0 0 0 1 11 (133998972322204) true = box8410_2_gram6_right := by decide +kernel

private def box8410_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_2_gram6_left.bind (run row8410Orientation.signs 12 0x312032a4a243a432324021404320421040755074703171b9))).map Grid.toRows)
private def box8410_2_gram7_run0 : Option (Grid 12) := box8410_2_gram7_run0Rows.map Grid.ofRows
private theorem box8410_2_gram7_run0_eq : (box8410_2_gram6_left.bind (run row8410Orientation.signs 12 0x312032a4a243a432324021404320421040755074703171b9)) = box8410_2_gram7_run0 := by decide +kernel

private theorem box8410_2_gram7_run : box8410_2_gram6_left.bind (run row8410Orientation.signs 12 0x312032a4a243a432324021404320421040755074703171b9) = box8410_2_gram7_run0 :=
  box8410_2_gram7_run0_eq

def box8410_2_gram7 : Tree 12 := .close 12 0x312032a4a243a432324021404320421040755074703171b9
private theorem box8410_2_gram7_checked : box8410_2_gram7.checkToFrom row8410Orientation.signs (fun _ => false) box8410_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box8410_2_gram7_run (by decide +kernel)

private def box8410_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_2_gram6_right.bind (run row8410Orientation.signs 3 0x93baa1b9b341))).map Grid.toRows)
private def box8410_2_gram8_run0 : Option (Grid 12) := box8410_2_gram8_run0Rows.map Grid.ofRows
private theorem box8410_2_gram8_run0_eq : (box8410_2_gram6_right.bind (run row8410Orientation.signs 3 0x93baa1b9b341)) = box8410_2_gram8_run0 := by decide +kernel

private theorem box8410_2_gram8_run : box8410_2_gram6_right.bind (run row8410Orientation.signs 3 0x93baa1b9b341) = box8410_2_gram8_run0 :=
  box8410_2_gram8_run0_eq

private def box8410_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_2_gram8_run0 0 0 4 11 (81250000713389) false).map Grid.toRows)
private def box8410_2_gram8_left : Option (Grid 12) := box8410_2_gram8_leftRows.map Grid.ofRows
private theorem box8410_2_gram8_left_eq : splitChild? row8410Orientation.signs box8410_2_gram8_run0 0 0 4 11 (81250000713389) false = box8410_2_gram8_left := by decide +kernel

private def box8410_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_2_gram8_run0 0 0 4 11 (81250000713389) true).map Grid.toRows)
private def box8410_2_gram8_right : Option (Grid 12) := box8410_2_gram8_rightRows.map Grid.ofRows
private theorem box8410_2_gram8_right_eq : splitChild? row8410Orientation.signs box8410_2_gram8_run0 0 0 4 11 (81250000713389) true = box8410_2_gram8_right := by decide +kernel

private def box8410_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_2_gram8_left.bind (run row8410Orientation.signs 6 0xb43143a9a4b793b7b174b341))).map Grid.toRows)
private def box8410_2_gram9_run0 : Option (Grid 12) := box8410_2_gram9_run0Rows.map Grid.ofRows
private theorem box8410_2_gram9_run0_eq : (box8410_2_gram8_left.bind (run row8410Orientation.signs 6 0xb43143a9a4b793b7b174b341)) = box8410_2_gram9_run0 := by decide +kernel

private theorem box8410_2_gram9_run : box8410_2_gram8_left.bind (run row8410Orientation.signs 6 0xb43143a9a4b793b7b174b341) = box8410_2_gram9_run0 :=
  box8410_2_gram9_run0_eq

def box8410_2_gram9 : Tree 12 := .close 6 0xb43143a9a4b793b7b174b341
private theorem box8410_2_gram9_checked : box8410_2_gram9.checkToFrom row8410Orientation.signs (fun _ => false) box8410_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box8410_2_gram9_run (by decide +kernel)

private def box8410_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_2_gram8_right.bind (run row8410Orientation.signs 24 0x21a3a253324121305320a1b732a450744371703142a5a2656594715442a95187a4b964b953b781b787b587b495b4b574))).map Grid.toRows)
private def box8410_2_gram10_run0 : Option (Grid 12) := box8410_2_gram10_run0Rows.map Grid.ofRows
private theorem box8410_2_gram10_run0_eq : (box8410_2_gram8_right.bind (run row8410Orientation.signs 24 0x21a3a253324121305320a1b732a450744371703142a5a2656594715442a95187a4b964b953b781b787b587b495b4b574)) = box8410_2_gram10_run0 := by decide +kernel

private theorem box8410_2_gram10_run : box8410_2_gram8_right.bind (run row8410Orientation.signs 24 0x21a3a253324121305320a1b732a450744371703142a5a2656594715442a95187a4b964b953b781b787b587b495b4b574) = box8410_2_gram10_run0 :=
  box8410_2_gram10_run0_eq

def box8410_2_gram10 : Tree 12 := .close 24 0x21a3a253324121305320a1b732a450744371703142a5a2656594715442a95187a4b964b953b781b787b587b495b4b574
private theorem box8410_2_gram10_checked : box8410_2_gram10.checkToFrom row8410Orientation.signs (fun _ => false) box8410_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box8410_2_gram10_run (by decide +kernel)

def box8410_2_gram8 : Tree 12 := .split 3 0x93baa1b9b341 4 11 (81250000713389) box8410_2_gram9 box8410_2_gram10
private theorem box8410_2_gram8_checked : box8410_2_gram8.checkToFrom row8410Orientation.signs (fun _ => false) box8410_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box8410_2_gram8_run box8410_2_gram8_left_eq box8410_2_gram8_right_eq box8410_2_gram9_checked box8410_2_gram10_checked

def box8410_2_gram6 : Tree 12 := .split 1 0xa265 1 11 (133998972322204) box8410_2_gram7 box8410_2_gram8
private theorem box8410_2_gram6_checked : box8410_2_gram6.checkToFrom row8410Orientation.signs (fun _ => false) box8410_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box8410_2_gram6_run box8410_2_gram6_left_eq box8410_2_gram6_right_eq box8410_2_gram7_checked box8410_2_gram8_checked

def box8410_2_gram0 : Tree 12 := .split 13 0x403121303210a4b953a7b475a475b19495747143437121303210 1 11 (63101753785096) box8410_2_gram1 box8410_2_gram6
private theorem box8410_2_gram0_checked : box8410_2_gram0.checkToFrom row8410Orientation.signs (fun _ => false) box8410_2_start = true :=
  Tree.checkToFrom_split_eq box8410_2_gram0_run box8410_2_gram0_left_eq box8410_2_gram0_right_eq box8410_2_gram1_checked box8410_2_gram6_checked

def box8410_2 : CoherenceTree 12 := .box box8410_2_gram0

theorem box8410_2_checked : box8410_2.withAngles row8410Pattern row8410Orientation.signs row8410Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8410Pattern) (s := row8410Orientation.signs) (cuts := row8410Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box8410_2_gram0)
    box8410_2_start_eq box8410_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
