module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12717 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12717_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12717Pattern row12717Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box12717_6_start : Option (Grid 12) := box12717_6_startRows.map Grid.ofRows
private theorem box12717_6_start_eq : (some (angleStart row12717Pattern row12717Cuts (206004498580110, 206373934487043))) = box12717_6_start := by decide +kernel

private def box12717_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_6_start.bind (run row12717Orientation.signs 14 0xb4939843814372a12130321061a743955394b3844253954321303210))).map Grid.toRows)
private def box12717_6_gram0_run0 : Option (Grid 12) := box12717_6_gram0_run0Rows.map Grid.ofRows
private theorem box12717_6_gram0_run0_eq : (box12717_6_start.bind (run row12717Orientation.signs 14 0xb4939843814372a12130321061a743955394b3844253954321303210)) = box12717_6_gram0_run0 := by decide +kernel

private theorem box12717_6_gram0_run : box12717_6_start.bind (run row12717Orientation.signs 14 0xb4939843814372a12130321061a743955394b3844253954321303210) = box12717_6_gram0_run0 :=
  box12717_6_gram0_run0_eq

private def box12717_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_6_gram0_run0 0 0 3 10 (-115447380884958) false).map Grid.toRows)
private def box12717_6_gram0_left : Option (Grid 12) := box12717_6_gram0_leftRows.map Grid.ofRows
private theorem box12717_6_gram0_left_eq : splitChild? row12717Orientation.signs box12717_6_gram0_run0 0 0 3 10 (-115447380884958) false = box12717_6_gram0_left := by decide +kernel

private def box12717_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_6_gram0_run0 0 0 3 10 (-115447380884958) true).map Grid.toRows)
private def box12717_6_gram0_right : Option (Grid 12) := box12717_6_gram0_rightRows.map Grid.ofRows
private theorem box12717_6_gram0_right_eq : splitChild? row12717Orientation.signs box12717_6_gram0_run0 0 0 3 10 (-115447380884958) true = box12717_6_gram0_right := by decide +kernel

private theorem box12717_6_gram1_run : box12717_6_gram0_left.bind (run row12717Orientation.signs 0 0x0) = box12717_6_gram0_left :=
  run_from_zero row12717Orientation.signs 0 box12717_6_gram0_left

private def box12717_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_6_gram0_left 0 0 3 10 (-160910657686001) false).map Grid.toRows)
private def box12717_6_gram1_left : Option (Grid 12) := box12717_6_gram1_leftRows.map Grid.ofRows
private theorem box12717_6_gram1_left_eq : splitChild? row12717Orientation.signs box12717_6_gram0_left 0 0 3 10 (-160910657686001) false = box12717_6_gram1_left := by decide +kernel

private def box12717_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_6_gram0_left 0 0 3 10 (-160910657686001) true).map Grid.toRows)
private def box12717_6_gram1_right : Option (Grid 12) := box12717_6_gram1_rightRows.map Grid.ofRows
private theorem box12717_6_gram1_right_eq : splitChild? row12717Orientation.signs box12717_6_gram0_left 0 0 3 10 (-160910657686001) true = box12717_6_gram1_right := by decide +kernel

private def box12717_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_6_gram1_left.bind (run row12717Orientation.signs 8 0x91a7a954a0737081817387a3a943a843))).map Grid.toRows)
private def box12717_6_gram2_run0 : Option (Grid 12) := box12717_6_gram2_run0Rows.map Grid.ofRows
private theorem box12717_6_gram2_run0_eq : (box12717_6_gram1_left.bind (run row12717Orientation.signs 8 0x91a7a954a0737081817387a3a943a843)) = box12717_6_gram2_run0 := by decide +kernel

private theorem box12717_6_gram2_run : box12717_6_gram1_left.bind (run row12717Orientation.signs 8 0x91a7a954a0737081817387a3a943a843) = box12717_6_gram2_run0 :=
  box12717_6_gram2_run0_eq

private def box12717_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_6_gram2_run0 0 0 3 4 (51626943919989) false).map Grid.toRows)
private def box12717_6_gram2_left : Option (Grid 12) := box12717_6_gram2_leftRows.map Grid.ofRows
private theorem box12717_6_gram2_left_eq : splitChild? row12717Orientation.signs box12717_6_gram2_run0 0 0 3 4 (51626943919989) false = box12717_6_gram2_left := by decide +kernel

private def box12717_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_6_gram2_run0 0 0 3 4 (51626943919989) true).map Grid.toRows)
private def box12717_6_gram2_right : Option (Grid 12) := box12717_6_gram2_rightRows.map Grid.ofRows
private theorem box12717_6_gram2_right_eq : splitChild? row12717Orientation.signs box12717_6_gram2_run0 0 0 3 4 (51626943919989) true = box12717_6_gram2_right := by decide +kernel

private def box12717_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_6_gram2_left.bind (run row12717Orientation.signs 27 0x643063a7649396a163a1a67164b961a296a121306120321021a660a16120a07360a270818731b49861a77183984391438143a0434031))).map Grid.toRows)
private def box12717_6_gram3_run0 : Option (Grid 12) := box12717_6_gram3_run0Rows.map Grid.ofRows
private theorem box12717_6_gram3_run0_eq : (box12717_6_gram2_left.bind (run row12717Orientation.signs 27 0x643063a7649396a163a1a67164b961a296a121306120321021a660a16120a07360a270818731b49861a77183984391438143a0434031)) = box12717_6_gram3_run0 := by decide +kernel

private theorem box12717_6_gram3_run : box12717_6_gram2_left.bind (run row12717Orientation.signs 27 0x643063a7649396a163a1a67164b961a296a121306120321021a660a16120a07360a270818731b49861a77183984391438143a0434031) = box12717_6_gram3_run0 :=
  box12717_6_gram3_run0_eq

def box12717_6_gram3 : Tree 12 := .close 27 0x643063a7649396a163a1a67164b961a296a121306120321021a660a16120a07360a270818731b49861a77183984391438143a0434031
private theorem box12717_6_gram3_checked : box12717_6_gram3.checkToFrom row12717Orientation.signs (fun _ => false) box12717_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box12717_6_gram3_run (by decide +kernel)

private def box12717_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_6_gram2_right.bind (run row12717Orientation.signs 1 0x9341))).map Grid.toRows)
private def box12717_6_gram4_run0 : Option (Grid 12) := box12717_6_gram4_run0Rows.map Grid.ofRows
private theorem box12717_6_gram4_run0_eq : (box12717_6_gram2_right.bind (run row12717Orientation.signs 1 0x9341)) = box12717_6_gram4_run0 := by decide +kernel

private theorem box12717_6_gram4_run : box12717_6_gram2_right.bind (run row12717Orientation.signs 1 0x9341) = box12717_6_gram4_run0 :=
  box12717_6_gram4_run0_eq

def box12717_6_gram4 : Tree 12 := .close 1 0x9341
private theorem box12717_6_gram4_checked : box12717_6_gram4.checkToFrom row12717Orientation.signs (fun _ => false) box12717_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box12717_6_gram4_run (by decide +kernel)

def box12717_6_gram2 : Tree 12 := .split 8 0x91a7a954a0737081817387a3a943a843 3 4 (51626943919989) box12717_6_gram3 box12717_6_gram4
private theorem box12717_6_gram2_checked : box12717_6_gram2.checkToFrom row12717Orientation.signs (fun _ => false) box12717_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box12717_6_gram2_run box12717_6_gram2_left_eq box12717_6_gram2_right_eq box12717_6_gram3_checked box12717_6_gram4_checked

private def box12717_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_6_gram1_right.bind (run row12717Orientation.signs 9 0x908190318193914393a763a791a7a954a953))).map Grid.toRows)
private def box12717_6_gram5_run0 : Option (Grid 12) := box12717_6_gram5_run0Rows.map Grid.ofRows
private theorem box12717_6_gram5_run0_eq : (box12717_6_gram1_right.bind (run row12717Orientation.signs 9 0x908190318193914393a763a791a7a954a953)) = box12717_6_gram5_run0 := by decide +kernel

private theorem box12717_6_gram5_run : box12717_6_gram1_right.bind (run row12717Orientation.signs 9 0x908190318193914393a763a791a7a954a953) = box12717_6_gram5_run0 :=
  box12717_6_gram5_run0_eq

private def box12717_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_6_gram5_run0 0 0 3 4 (59975782515143) false).map Grid.toRows)
private def box12717_6_gram5_left : Option (Grid 12) := box12717_6_gram5_leftRows.map Grid.ofRows
private theorem box12717_6_gram5_left_eq : splitChild? row12717Orientation.signs box12717_6_gram5_run0 0 0 3 4 (59975782515143) false = box12717_6_gram5_left := by decide +kernel

private def box12717_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_6_gram5_run0 0 0 3 4 (59975782515143) true).map Grid.toRows)
private def box12717_6_gram5_right : Option (Grid 12) := box12717_6_gram5_rightRows.map Grid.ofRows
private theorem box12717_6_gram5_right_eq : splitChild? row12717Orientation.signs box12717_6_gram5_run0 0 0 3 4 (59975782515143) true = box12717_6_gram5_right := by decide +kernel

private def box12717_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_6_gram5_left.bind (run row12717Orientation.signs 21 0x312032a621a6638486919681a6718631643161a0612060a2a073a0547093509398439143814390434031))).map Grid.toRows)
private def box12717_6_gram6_run0 : Option (Grid 12) := box12717_6_gram6_run0Rows.map Grid.ofRows
private theorem box12717_6_gram6_run0_eq : (box12717_6_gram5_left.bind (run row12717Orientation.signs 21 0x312032a621a6638486919681a6718631643161a0612060a2a073a0547093509398439143814390434031)) = box12717_6_gram6_run0 := by decide +kernel

private theorem box12717_6_gram6_run : box12717_6_gram5_left.bind (run row12717Orientation.signs 21 0x312032a621a6638486919681a6718631643161a0612060a2a073a0547093509398439143814390434031) = box12717_6_gram6_run0 :=
  box12717_6_gram6_run0_eq

def box12717_6_gram6 : Tree 12 := .close 21 0x312032a621a6638486919681a6718631643161a0612060a2a073a0547093509398439143814390434031
private theorem box12717_6_gram6_checked : box12717_6_gram6.checkToFrom row12717Orientation.signs (fun _ => false) box12717_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box12717_6_gram6_run (by decide +kernel)

private def box12717_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_6_gram5_right.bind (run row12717Orientation.signs 1 0x9341))).map Grid.toRows)
private def box12717_6_gram7_run0 : Option (Grid 12) := box12717_6_gram7_run0Rows.map Grid.ofRows
private theorem box12717_6_gram7_run0_eq : (box12717_6_gram5_right.bind (run row12717Orientation.signs 1 0x9341)) = box12717_6_gram7_run0 := by decide +kernel

private theorem box12717_6_gram7_run : box12717_6_gram5_right.bind (run row12717Orientation.signs 1 0x9341) = box12717_6_gram7_run0 :=
  box12717_6_gram7_run0_eq

def box12717_6_gram7 : Tree 12 := .close 1 0x9341
private theorem box12717_6_gram7_checked : box12717_6_gram7.checkToFrom row12717Orientation.signs (fun _ => false) box12717_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box12717_6_gram7_run (by decide +kernel)

def box12717_6_gram5 : Tree 12 := .split 9 0x908190318193914393a763a791a7a954a953 3 4 (59975782515143) box12717_6_gram6 box12717_6_gram7
private theorem box12717_6_gram5_checked : box12717_6_gram5.checkToFrom row12717Orientation.signs (fun _ => false) box12717_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box12717_6_gram5_run box12717_6_gram5_left_eq box12717_6_gram5_right_eq box12717_6_gram6_checked box12717_6_gram7_checked

def box12717_6_gram1 : Tree 12 := .split 0 0x0 3 10 (-160910657686001) box12717_6_gram2 box12717_6_gram5
private theorem box12717_6_gram1_checked : box12717_6_gram1.checkToFrom row12717Orientation.signs (fun _ => false) box12717_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box12717_6_gram1_run box12717_6_gram1_left_eq box12717_6_gram1_right_eq box12717_6_gram2_checked box12717_6_gram5_checked

private def box12717_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_6_gram0_right.bind (run row12717Orientation.signs 8 0x312032a6327663a232412130327663a7))).map Grid.toRows)
private def box12717_6_gram8_run0 : Option (Grid 12) := box12717_6_gram8_run0Rows.map Grid.ofRows
private theorem box12717_6_gram8_run0_eq : (box12717_6_gram0_right.bind (run row12717Orientation.signs 8 0x312032a6327663a232412130327663a7)) = box12717_6_gram8_run0 := by decide +kernel

private theorem box12717_6_gram8_run : box12717_6_gram0_right.bind (run row12717Orientation.signs 8 0x312032a6327663a232412130327663a7) = box12717_6_gram8_run0 :=
  box12717_6_gram8_run0_eq

def box12717_6_gram8 : Tree 12 := .close 8 0x312032a6327663a232412130327663a7
private theorem box12717_6_gram8_checked : box12717_6_gram8.checkToFrom row12717Orientation.signs (fun _ => false) box12717_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box12717_6_gram8_run (by decide +kernel)

def box12717_6_gram0 : Tree 12 := .split 14 0xb4939843814372a12130321061a743955394b3844253954321303210 3 10 (-115447380884958) box12717_6_gram1 box12717_6_gram8
private theorem box12717_6_gram0_checked : box12717_6_gram0.checkToFrom row12717Orientation.signs (fun _ => false) box12717_6_start = true :=
  Tree.checkToFrom_split_eq box12717_6_gram0_run box12717_6_gram0_left_eq box12717_6_gram0_right_eq box12717_6_gram1_checked box12717_6_gram8_checked

def box12717_6 : CoherenceTree 12 := .box box12717_6_gram0

theorem box12717_6_checked : box12717_6.withAngles row12717Pattern row12717Orientation.signs row12717Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12717Pattern) (s := row12717Orientation.signs) (cuts := row12717Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box12717_6_gram0)
    box12717_6_start_eq box12717_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
