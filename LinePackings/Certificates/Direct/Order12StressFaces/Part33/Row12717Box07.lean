module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12717 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12717_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12717Pattern row12717Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box12717_7_start : Option (Grid 12) := box12717_7_startRows.map Grid.ofRows
private theorem box12717_7_start_eq : (some (angleStart row12717Pattern row12717Cuts (206373934487043, 206743370393976))) = box12717_7_start := by decide +kernel

private def box12717_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_7_start.bind (run row12717Orientation.signs 13 0x4398b49398438143213032102130321061a74395539495432130))).map Grid.toRows)
private def box12717_7_gram0_run0 : Option (Grid 12) := box12717_7_gram0_run0Rows.map Grid.ofRows
private theorem box12717_7_gram0_run0_eq : (box12717_7_start.bind (run row12717Orientation.signs 13 0x4398b49398438143213032102130321061a74395539495432130)) = box12717_7_gram0_run0 := by decide +kernel

private theorem box12717_7_gram0_run : box12717_7_start.bind (run row12717Orientation.signs 13 0x4398b49398438143213032102130321061a74395539495432130) = box12717_7_gram0_run0 :=
  box12717_7_gram0_run0_eq

private def box12717_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_7_gram0_run0 0 0 3 10 (-116139792878994) false).map Grid.toRows)
private def box12717_7_gram0_left : Option (Grid 12) := box12717_7_gram0_leftRows.map Grid.ofRows
private theorem box12717_7_gram0_left_eq : splitChild? row12717Orientation.signs box12717_7_gram0_run0 0 0 3 10 (-116139792878994) false = box12717_7_gram0_left := by decide +kernel

private def box12717_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_7_gram0_run0 0 0 3 10 (-116139792878994) true).map Grid.toRows)
private def box12717_7_gram0_right : Option (Grid 12) := box12717_7_gram0_rightRows.map Grid.ofRows
private theorem box12717_7_gram0_right_eq : splitChild? row12717Orientation.signs box12717_7_gram0_run0 0 0 3 10 (-116139792878994) true = box12717_7_gram0_right := by decide +kernel

private def box12717_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_7_gram0_left.bind (run row12717Orientation.signs 3 0x91a7a954a943))).map Grid.toRows)
private def box12717_7_gram1_run0 : Option (Grid 12) := box12717_7_gram1_run0Rows.map Grid.ofRows
private theorem box12717_7_gram1_run0_eq : (box12717_7_gram0_left.bind (run row12717Orientation.signs 3 0x91a7a954a943)) = box12717_7_gram1_run0 := by decide +kernel

private theorem box12717_7_gram1_run : box12717_7_gram0_left.bind (run row12717Orientation.signs 3 0x91a7a954a943) = box12717_7_gram1_run0 :=
  box12717_7_gram1_run0_eq

private def box12717_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_7_gram1_run0 0 0 3 10 (-161441581636485) false).map Grid.toRows)
private def box12717_7_gram1_left : Option (Grid 12) := box12717_7_gram1_leftRows.map Grid.ofRows
private theorem box12717_7_gram1_left_eq : splitChild? row12717Orientation.signs box12717_7_gram1_run0 0 0 3 10 (-161441581636485) false = box12717_7_gram1_left := by decide +kernel

private def box12717_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_7_gram1_run0 0 0 3 10 (-161441581636485) true).map Grid.toRows)
private def box12717_7_gram1_right : Option (Grid 12) := box12717_7_gram1_rightRows.map Grid.ofRows
private theorem box12717_7_gram1_right_eq : splitChild? row12717Orientation.signs box12717_7_gram1_run0 0 0 3 10 (-161441581636485) true = box12717_7_gram1_right := by decide +kernel

private def box12717_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_7_gram1_left.bind (run row12717Orientation.signs 3 0x817387a3a843))).map Grid.toRows)
private def box12717_7_gram2_run0 : Option (Grid 12) := box12717_7_gram2_run0Rows.map Grid.ofRows
private theorem box12717_7_gram2_run0_eq : (box12717_7_gram1_left.bind (run row12717Orientation.signs 3 0x817387a3a843)) = box12717_7_gram2_run0 := by decide +kernel

private theorem box12717_7_gram2_run : box12717_7_gram1_left.bind (run row12717Orientation.signs 3 0x817387a3a843) = box12717_7_gram2_run0 :=
  box12717_7_gram2_run0_eq

private def box12717_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_7_gram2_run0 0 0 3 4 (51183606822553) false).map Grid.toRows)
private def box12717_7_gram2_left : Option (Grid 12) := box12717_7_gram2_leftRows.map Grid.ofRows
private theorem box12717_7_gram2_left_eq : splitChild? row12717Orientation.signs box12717_7_gram2_run0 0 0 3 4 (51183606822553) false = box12717_7_gram2_left := by decide +kernel

private def box12717_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_7_gram2_run0 0 0 3 4 (51183606822553) true).map Grid.toRows)
private def box12717_7_gram2_right : Option (Grid 12) := box12717_7_gram2_rightRows.map Grid.ofRows
private theorem box12717_7_gram2_right_eq : splitChild? row12717Orientation.signs box12717_7_gram2_run0 0 0 3 4 (51183606822553) true = box12717_7_gram2_right := by decide +kernel

private def box12717_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_7_gram2_left.bind (run row12717Orientation.signs 29 0x643063a7649396a163a160a1a67164b961a296a121306120321021a660a26120a07360a27081b49861a77183a073984391438143a04370814031))).map Grid.toRows)
private def box12717_7_gram3_run0 : Option (Grid 12) := box12717_7_gram3_run0Rows.map Grid.ofRows
private theorem box12717_7_gram3_run0_eq : (box12717_7_gram2_left.bind (run row12717Orientation.signs 29 0x643063a7649396a163a160a1a67164b961a296a121306120321021a660a26120a07360a27081b49861a77183a073984391438143a04370814031)) = box12717_7_gram3_run0 := by decide +kernel

private theorem box12717_7_gram3_run : box12717_7_gram2_left.bind (run row12717Orientation.signs 29 0x643063a7649396a163a160a1a67164b961a296a121306120321021a660a26120a07360a27081b49861a77183a073984391438143a04370814031) = box12717_7_gram3_run0 :=
  box12717_7_gram3_run0_eq

def box12717_7_gram3 : Tree 12 := .close 29 0x643063a7649396a163a160a1a67164b961a296a121306120321021a660a26120a07360a27081b49861a77183a073984391438143a04370814031
private theorem box12717_7_gram3_checked : box12717_7_gram3.checkToFrom row12717Orientation.signs (fun _ => false) box12717_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box12717_7_gram3_run (by decide +kernel)

private def box12717_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_7_gram2_right.bind (run row12717Orientation.signs 1 0x9341))).map Grid.toRows)
private def box12717_7_gram4_run0 : Option (Grid 12) := box12717_7_gram4_run0Rows.map Grid.ofRows
private theorem box12717_7_gram4_run0_eq : (box12717_7_gram2_right.bind (run row12717Orientation.signs 1 0x9341)) = box12717_7_gram4_run0 := by decide +kernel

private theorem box12717_7_gram4_run : box12717_7_gram2_right.bind (run row12717Orientation.signs 1 0x9341) = box12717_7_gram4_run0 :=
  box12717_7_gram4_run0_eq

def box12717_7_gram4 : Tree 12 := .close 1 0x9341
private theorem box12717_7_gram4_checked : box12717_7_gram4.checkToFrom row12717Orientation.signs (fun _ => false) box12717_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box12717_7_gram4_run (by decide +kernel)

def box12717_7_gram2 : Tree 12 := .split 3 0x817387a3a843 3 4 (51183606822553) box12717_7_gram3 box12717_7_gram4
private theorem box12717_7_gram2_checked : box12717_7_gram2.checkToFrom row12717Orientation.signs (fun _ => false) box12717_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box12717_7_gram2_run box12717_7_gram2_left_eq box12717_7_gram2_right_eq box12717_7_gram3_checked box12717_7_gram4_checked

private def box12717_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_7_gram1_right.bind (run row12717Orientation.signs 5 0x90819143903193a763a7))).map Grid.toRows)
private def box12717_7_gram5_run0 : Option (Grid 12) := box12717_7_gram5_run0Rows.map Grid.ofRows
private theorem box12717_7_gram5_run0_eq : (box12717_7_gram1_right.bind (run row12717Orientation.signs 5 0x90819143903193a763a7)) = box12717_7_gram5_run0 := by decide +kernel

private theorem box12717_7_gram5_run : box12717_7_gram1_right.bind (run row12717Orientation.signs 5 0x90819143903193a763a7) = box12717_7_gram5_run0 :=
  box12717_7_gram5_run0_eq

private def box12717_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_7_gram5_run0 0 0 3 4 (57801714983490) false).map Grid.toRows)
private def box12717_7_gram5_left : Option (Grid 12) := box12717_7_gram5_leftRows.map Grid.ofRows
private theorem box12717_7_gram5_left_eq : splitChild? row12717Orientation.signs box12717_7_gram5_run0 0 0 3 4 (57801714983490) false = box12717_7_gram5_left := by decide +kernel

private def box12717_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_7_gram5_run0 0 0 3 4 (57801714983490) true).map Grid.toRows)
private def box12717_7_gram5_right : Option (Grid 12) := box12717_7_gram5_rightRows.map Grid.ofRows
private theorem box12717_7_gram5_right_eq : splitChild? row12717Orientation.signs box12717_7_gram5_run0 0 0 3 4 (57801714983490) true = box12717_7_gram5_right := by decide +kernel

private def box12717_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_7_gram5_left.bind (run row12717Orientation.signs 19 0x312032a621a6638486919681a671643161a0612060a2a073a054709350939143814390434031))).map Grid.toRows)
private def box12717_7_gram6_run0 : Option (Grid 12) := box12717_7_gram6_run0Rows.map Grid.ofRows
private theorem box12717_7_gram6_run0_eq : (box12717_7_gram5_left.bind (run row12717Orientation.signs 19 0x312032a621a6638486919681a671643161a0612060a2a073a054709350939143814390434031)) = box12717_7_gram6_run0 := by decide +kernel

private theorem box12717_7_gram6_run : box12717_7_gram5_left.bind (run row12717Orientation.signs 19 0x312032a621a6638486919681a671643161a0612060a2a073a054709350939143814390434031) = box12717_7_gram6_run0 :=
  box12717_7_gram6_run0_eq

def box12717_7_gram6 : Tree 12 := .close 19 0x312032a621a6638486919681a671643161a0612060a2a073a054709350939143814390434031
private theorem box12717_7_gram6_checked : box12717_7_gram6.checkToFrom row12717Orientation.signs (fun _ => false) box12717_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box12717_7_gram6_run (by decide +kernel)

private def box12717_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_7_gram5_right.bind (run row12717Orientation.signs 1 0x9341))).map Grid.toRows)
private def box12717_7_gram7_run0 : Option (Grid 12) := box12717_7_gram7_run0Rows.map Grid.ofRows
private theorem box12717_7_gram7_run0_eq : (box12717_7_gram5_right.bind (run row12717Orientation.signs 1 0x9341)) = box12717_7_gram7_run0 := by decide +kernel

private theorem box12717_7_gram7_run : box12717_7_gram5_right.bind (run row12717Orientation.signs 1 0x9341) = box12717_7_gram7_run0 :=
  box12717_7_gram7_run0_eq

def box12717_7_gram7 : Tree 12 := .close 1 0x9341
private theorem box12717_7_gram7_checked : box12717_7_gram7.checkToFrom row12717Orientation.signs (fun _ => false) box12717_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box12717_7_gram7_run (by decide +kernel)

def box12717_7_gram5 : Tree 12 := .split 5 0x90819143903193a763a7 3 4 (57801714983490) box12717_7_gram6 box12717_7_gram7
private theorem box12717_7_gram5_checked : box12717_7_gram5.checkToFrom row12717Orientation.signs (fun _ => false) box12717_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box12717_7_gram5_run box12717_7_gram5_left_eq box12717_7_gram5_right_eq box12717_7_gram6_checked box12717_7_gram7_checked

def box12717_7_gram1 : Tree 12 := .split 3 0x91a7a954a943 3 10 (-161441581636485) box12717_7_gram2 box12717_7_gram5
private theorem box12717_7_gram1_checked : box12717_7_gram1.checkToFrom row12717Orientation.signs (fun _ => false) box12717_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box12717_7_gram1_run box12717_7_gram1_left_eq box12717_7_gram1_right_eq box12717_7_gram2_checked box12717_7_gram5_checked

private def box12717_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_7_gram0_right.bind (run row12717Orientation.signs 4 0x63a791a7a954a953))).map Grid.toRows)
private def box12717_7_gram8_run0 : Option (Grid 12) := box12717_7_gram8_run0Rows.map Grid.ofRows
private theorem box12717_7_gram8_run0_eq : (box12717_7_gram0_right.bind (run row12717Orientation.signs 4 0x63a791a7a954a953)) = box12717_7_gram8_run0 := by decide +kernel

private theorem box12717_7_gram8_run : box12717_7_gram0_right.bind (run row12717Orientation.signs 4 0x63a791a7a954a953) = box12717_7_gram8_run0 :=
  box12717_7_gram8_run0_eq

private def box12717_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_7_gram8_run0 0 0 3 10 (-70838004121503) false).map Grid.toRows)
private def box12717_7_gram8_left : Option (Grid 12) := box12717_7_gram8_leftRows.map Grid.ofRows
private theorem box12717_7_gram8_left_eq : splitChild? row12717Orientation.signs box12717_7_gram8_run0 0 0 3 10 (-70838004121503) false = box12717_7_gram8_left := by decide +kernel

private def box12717_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_7_gram8_run0 0 0 3 10 (-70838004121503) true).map Grid.toRows)
private def box12717_7_gram8_right : Option (Grid 12) := box12717_7_gram8_rightRows.map Grid.ofRows
private theorem box12717_7_gram8_right_eq : splitChild? row12717Orientation.signs box12717_7_gram8_run0 0 0 3 10 (-70838004121503) true = box12717_7_gram8_right := by decide +kernel

private def box12717_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_7_gram8_left.bind (run row12717Orientation.signs 20 0x312032a6327663a2324121304210327643a5539472a1403143a55394a194a95442539543914343a5))).map Grid.toRows)
private def box12717_7_gram9_run0 : Option (Grid 12) := box12717_7_gram9_run0Rows.map Grid.ofRows
private theorem box12717_7_gram9_run0_eq : (box12717_7_gram8_left.bind (run row12717Orientation.signs 20 0x312032a6327663a2324121304210327643a5539472a1403143a55394a194a95442539543914343a5)) = box12717_7_gram9_run0 := by decide +kernel

private theorem box12717_7_gram9_run : box12717_7_gram8_left.bind (run row12717Orientation.signs 20 0x312032a6327663a2324121304210327643a5539472a1403143a55394a194a95442539543914343a5) = box12717_7_gram9_run0 :=
  box12717_7_gram9_run0_eq

def box12717_7_gram9 : Tree 12 := .close 20 0x312032a6327663a2324121304210327643a5539472a1403143a55394a194a95442539543914343a5
private theorem box12717_7_gram9_checked : box12717_7_gram9.checkToFrom row12717Orientation.signs (fun _ => false) box12717_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box12717_7_gram9_run (by decide +kernel)

private def box12717_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_7_gram8_right.bind (run row12717Orientation.signs 3 0x806363a232a1))).map Grid.toRows)
private def box12717_7_gram10_run0 : Option (Grid 12) := box12717_7_gram10_run0Rows.map Grid.ofRows
private theorem box12717_7_gram10_run0_eq : (box12717_7_gram8_right.bind (run row12717Orientation.signs 3 0x806363a232a1)) = box12717_7_gram10_run0 := by decide +kernel

private theorem box12717_7_gram10_run : box12717_7_gram8_right.bind (run row12717Orientation.signs 3 0x806363a232a1) = box12717_7_gram10_run0 :=
  box12717_7_gram10_run0_eq

def box12717_7_gram10 : Tree 12 := .close 3 0x806363a232a1
private theorem box12717_7_gram10_checked : box12717_7_gram10.checkToFrom row12717Orientation.signs (fun _ => false) box12717_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box12717_7_gram10_run (by decide +kernel)

def box12717_7_gram8 : Tree 12 := .split 4 0x63a791a7a954a953 3 10 (-70838004121503) box12717_7_gram9 box12717_7_gram10
private theorem box12717_7_gram8_checked : box12717_7_gram8.checkToFrom row12717Orientation.signs (fun _ => false) box12717_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box12717_7_gram8_run box12717_7_gram8_left_eq box12717_7_gram8_right_eq box12717_7_gram9_checked box12717_7_gram10_checked

def box12717_7_gram0 : Tree 12 := .split 13 0x4398b49398438143213032102130321061a74395539495432130 3 10 (-116139792878994) box12717_7_gram1 box12717_7_gram8
private theorem box12717_7_gram0_checked : box12717_7_gram0.checkToFrom row12717Orientation.signs (fun _ => false) box12717_7_start = true :=
  Tree.checkToFrom_split_eq box12717_7_gram0_run box12717_7_gram0_left_eq box12717_7_gram0_right_eq box12717_7_gram1_checked box12717_7_gram8_checked

def box12717_7 : CoherenceTree 12 := .box box12717_7_gram0

theorem box12717_7_checked : box12717_7.withAngles row12717Pattern row12717Orientation.signs row12717Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12717Pattern) (s := row12717Orientation.signs) (cuts := row12717Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12717_7_gram0)
    box12717_7_start_eq box12717_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
