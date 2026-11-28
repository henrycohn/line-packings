module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19925Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19925Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19925 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19925_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19925Pattern row19925Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box19925_6_start : Option (Grid 12) := box19925_6_startRows.map Grid.ofRows
private theorem box19925_6_start_eq : (some (angleStart row19925Pattern row19925Cuts (208590549928640, 208959985835573))) = box19925_6_start := by decide +kernel

private def box19925_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_6_start.bind (run row19925Orientation.signs 18 0x213063a8a387a18781a5a175a5b372a3a17395b8a3b863a7b265917485b375b3b0838573))).map Grid.toRows)
private def box19925_6_gram0_run0 : Option (Grid 12) := box19925_6_gram0_run0Rows.map Grid.ofRows
private theorem box19925_6_gram0_run0_eq : (box19925_6_start.bind (run row19925Orientation.signs 18 0x213063a8a387a18781a5a175a5b372a3a17395b8a3b863a7b265917485b375b3b0838573)) = box19925_6_gram0_run0 := by decide +kernel

private theorem box19925_6_gram0_run : box19925_6_start.bind (run row19925Orientation.signs 18 0x213063a8a387a18781a5a175a5b372a3a17395b8a3b863a7b265917485b375b3b0838573) = box19925_6_gram0_run0 :=
  box19925_6_gram0_run0_eq

private def box19925_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_6_gram0_run0 0 0 0 9 (9011468046767) false).map Grid.toRows)
private def box19925_6_gram0_left : Option (Grid 12) := box19925_6_gram0_leftRows.map Grid.ofRows
private theorem box19925_6_gram0_left_eq : splitChild? row19925Orientation.signs box19925_6_gram0_run0 0 0 0 9 (9011468046767) false = box19925_6_gram0_left := by decide +kernel

private def box19925_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_6_gram0_run0 0 0 0 9 (9011468046767) true).map Grid.toRows)
private def box19925_6_gram0_right : Option (Grid 12) := box19925_6_gram0_rightRows.map Grid.ofRows
private theorem box19925_6_gram0_right_eq : splitChild? row19925Orientation.signs box19925_6_gram0_run0 0 0 0 9 (9011468046767) true = box19925_6_gram0_right := by decide +kernel

private def box19925_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_6_gram0_left.bind (run row19925Orientation.signs 27 0x927172b3b0a3b07321303210907470a3b253a2532153a051502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19925_6_gram1_run0 : Option (Grid 12) := box19925_6_gram1_run0Rows.map Grid.ofRows
private theorem box19925_6_gram1_run0_eq : (box19925_6_gram0_left.bind (run row19925Orientation.signs 27 0x927172b3b0a3b07321303210907470a3b253a2532153a051502121303210215321303210215321303210215321303210215321303210)) = box19925_6_gram1_run0 := by decide +kernel

private theorem box19925_6_gram1_run : box19925_6_gram0_left.bind (run row19925Orientation.signs 27 0x927172b3b0a3b07321303210907470a3b253a2532153a051502121303210215321303210215321303210215321303210215321303210) = box19925_6_gram1_run0 :=
  box19925_6_gram1_run0_eq

private def box19925_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_6_gram1_run0 0 0 5 9 (-95267220448608) false).map Grid.toRows)
private def box19925_6_gram1_left : Option (Grid 12) := box19925_6_gram1_leftRows.map Grid.ofRows
private theorem box19925_6_gram1_left_eq : splitChild? row19925Orientation.signs box19925_6_gram1_run0 0 0 5 9 (-95267220448608) false = box19925_6_gram1_left := by decide +kernel

private def box19925_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_6_gram1_run0 0 0 5 9 (-95267220448608) true).map Grid.toRows)
private def box19925_6_gram1_right : Option (Grid 12) := box19925_6_gram1_rightRows.map Grid.ofRows
private theorem box19925_6_gram1_right_eq : splitChild? row19925Orientation.signs box19925_6_gram1_run0 0 0 5 9 (-95267220448608) true = box19925_6_gram1_right := by decide +kernel

private def box19925_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_6_gram1_left.bind (run row19925Orientation.signs 3 0x43a554979175))).map Grid.toRows)
private def box19925_6_gram2_run0 : Option (Grid 12) := box19925_6_gram2_run0Rows.map Grid.ofRows
private theorem box19925_6_gram2_run0_eq : (box19925_6_gram1_left.bind (run row19925Orientation.signs 3 0x43a554979175)) = box19925_6_gram2_run0 := by decide +kernel

private theorem box19925_6_gram2_run : box19925_6_gram1_left.bind (run row19925Orientation.signs 3 0x43a554979175) = box19925_6_gram2_run0 :=
  box19925_6_gram2_run0_eq

private def box19925_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_6_gram2_run0 0 0 3 6 (-67959204575987) false).map Grid.toRows)
private def box19925_6_gram2_left : Option (Grid 12) := box19925_6_gram2_leftRows.map Grid.ofRows
private theorem box19925_6_gram2_left_eq : splitChild? row19925Orientation.signs box19925_6_gram2_run0 0 0 3 6 (-67959204575987) false = box19925_6_gram2_left := by decide +kernel

private def box19925_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_6_gram2_run0 0 0 3 6 (-67959204575987) true).map Grid.toRows)
private def box19925_6_gram2_right : Option (Grid 12) := box19925_6_gram2_rightRows.map Grid.ofRows
private theorem box19925_6_gram2_right_eq : splitChild? row19925Orientation.signs box19925_6_gram2_run0 0 0 3 6 (-67959204575987) true = box19925_6_gram2_right := by decide +kernel

private def box19925_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_6_gram2_left.bind (run row19925Orientation.signs 8 0x762161977196917661a476a364a361a3))).map Grid.toRows)
private def box19925_6_gram3_run0 : Option (Grid 12) := box19925_6_gram3_run0Rows.map Grid.ofRows
private theorem box19925_6_gram3_run0_eq : (box19925_6_gram2_left.bind (run row19925Orientation.signs 8 0x762161977196917661a476a364a361a3)) = box19925_6_gram3_run0 := by decide +kernel

private theorem box19925_6_gram3_run : box19925_6_gram2_left.bind (run row19925Orientation.signs 8 0x762161977196917661a476a364a361a3) = box19925_6_gram3_run0 :=
  box19925_6_gram3_run0_eq

def box19925_6_gram3 : Tree 12 := .close 8 0x762161977196917661a476a364a361a3
private theorem box19925_6_gram3_checked : box19925_6_gram3.checkToFrom row19925Orientation.signs (fun _ => false) box19925_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box19925_6_gram3_run (by decide +kernel)

private def box19925_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_6_gram2_right.bind (run row19925Orientation.signs 8 0x4321213042a632a6647576a3a2636532))).map Grid.toRows)
private def box19925_6_gram4_run0 : Option (Grid 12) := box19925_6_gram4_run0Rows.map Grid.ofRows
private theorem box19925_6_gram4_run0_eq : (box19925_6_gram2_right.bind (run row19925Orientation.signs 8 0x4321213042a632a6647576a3a2636532)) = box19925_6_gram4_run0 := by decide +kernel

private theorem box19925_6_gram4_run : box19925_6_gram2_right.bind (run row19925Orientation.signs 8 0x4321213042a632a6647576a3a2636532) = box19925_6_gram4_run0 :=
  box19925_6_gram4_run0_eq

def box19925_6_gram4 : Tree 12 := .close 8 0x4321213042a632a6647576a3a2636532
private theorem box19925_6_gram4_checked : box19925_6_gram4.checkToFrom row19925Orientation.signs (fun _ => false) box19925_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box19925_6_gram4_run (by decide +kernel)

def box19925_6_gram2 : Tree 12 := .split 3 0x43a554979175 3 6 (-67959204575987) box19925_6_gram3 box19925_6_gram4
private theorem box19925_6_gram2_checked : box19925_6_gram2.checkToFrom row19925Orientation.signs (fun _ => false) box19925_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box19925_6_gram2_run box19925_6_gram2_left_eq box19925_6_gram2_right_eq box19925_6_gram3_checked box19925_6_gram4_checked

private def box19925_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_6_gram1_right.bind (run row19925Orientation.signs 6 0xb98393b2b920b9a892a6a975))).map Grid.toRows)
private def box19925_6_gram5_run0 : Option (Grid 12) := box19925_6_gram5_run0Rows.map Grid.ofRows
private theorem box19925_6_gram5_run0_eq : (box19925_6_gram1_right.bind (run row19925Orientation.signs 6 0xb98393b2b920b9a892a6a975)) = box19925_6_gram5_run0 := by decide +kernel

private theorem box19925_6_gram5_run : box19925_6_gram1_right.bind (run row19925Orientation.signs 6 0xb98393b2b920b9a892a6a975) = box19925_6_gram5_run0 :=
  box19925_6_gram5_run0_eq

def box19925_6_gram5 : Tree 12 := .close 6 0xb98393b2b920b9a892a6a975
private theorem box19925_6_gram5_checked : box19925_6_gram5.checkToFrom row19925Orientation.signs (fun _ => false) box19925_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box19925_6_gram5_run (by decide +kernel)

def box19925_6_gram1 : Tree 12 := .split 27 0x927172b3b0a3b07321303210907470a3b253a2532153a051502121303210215321303210215321303210215321303210215321303210 5 9 (-95267220448608) box19925_6_gram2 box19925_6_gram5
private theorem box19925_6_gram1_checked : box19925_6_gram1.checkToFrom row19925Orientation.signs (fun _ => false) box19925_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box19925_6_gram1_run box19925_6_gram1_left_eq box19925_6_gram1_right_eq box19925_6_gram2_checked box19925_6_gram5_checked

private def box19925_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_6_gram0_right.bind (run row19925Orientation.signs 19 0x2130321072b3b253a25321533210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19925_6_gram6_run0 : Option (Grid 12) := box19925_6_gram6_run0Rows.map Grid.ofRows
private theorem box19925_6_gram6_run0_eq : (box19925_6_gram0_right.bind (run row19925Orientation.signs 19 0x2130321072b3b253a25321533210215321303210215321303210215321303210215321303210)) = box19925_6_gram6_run0 := by decide +kernel

private theorem box19925_6_gram6_run : box19925_6_gram0_right.bind (run row19925Orientation.signs 19 0x2130321072b3b253a25321533210215321303210215321303210215321303210215321303210) = box19925_6_gram6_run0 :=
  box19925_6_gram6_run0_eq

private def box19925_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_6_gram6_run0 0 0 5 9 (-92474528608925) false).map Grid.toRows)
private def box19925_6_gram6_left : Option (Grid 12) := box19925_6_gram6_leftRows.map Grid.ofRows
private theorem box19925_6_gram6_left_eq : splitChild? row19925Orientation.signs box19925_6_gram6_run0 0 0 5 9 (-92474528608925) false = box19925_6_gram6_left := by decide +kernel

private def box19925_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_6_gram6_run0 0 0 5 9 (-92474528608925) true).map Grid.toRows)
private def box19925_6_gram6_right : Option (Grid 12) := box19925_6_gram6_rightRows.map Grid.ofRows
private theorem box19925_6_gram6_right_eq : splitChild? row19925Orientation.signs box19925_6_gram6_run0 0 0 5 9 (-92474528608925) true = box19925_6_gram6_right := by decide +kernel

private def box19925_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_6_gram6_left.bind (run row19925Orientation.signs 3 0x43a554979175))).map Grid.toRows)
private def box19925_6_gram7_run0 : Option (Grid 12) := box19925_6_gram7_run0Rows.map Grid.ofRows
private theorem box19925_6_gram7_run0_eq : (box19925_6_gram6_left.bind (run row19925Orientation.signs 3 0x43a554979175)) = box19925_6_gram7_run0 := by decide +kernel

private theorem box19925_6_gram7_run : box19925_6_gram6_left.bind (run row19925Orientation.signs 3 0x43a554979175) = box19925_6_gram7_run0 :=
  box19925_6_gram7_run0_eq

private def box19925_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_6_gram7_run0 0 0 3 6 (-67959204575987) false).map Grid.toRows)
private def box19925_6_gram7_left : Option (Grid 12) := box19925_6_gram7_leftRows.map Grid.ofRows
private theorem box19925_6_gram7_left_eq : splitChild? row19925Orientation.signs box19925_6_gram7_run0 0 0 3 6 (-67959204575987) false = box19925_6_gram7_left := by decide +kernel

private def box19925_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19925Orientation.signs box19925_6_gram7_run0 0 0 3 6 (-67959204575987) true).map Grid.toRows)
private def box19925_6_gram7_right : Option (Grid 12) := box19925_6_gram7_rightRows.map Grid.ofRows
private theorem box19925_6_gram7_right_eq : splitChild? row19925Orientation.signs box19925_6_gram7_run0 0 0 3 6 (-67959204575987) true = box19925_6_gram7_right := by decide +kernel

private def box19925_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_6_gram7_left.bind (run row19925Orientation.signs 8 0x762161977196917661a476a364a361a3))).map Grid.toRows)
private def box19925_6_gram8_run0 : Option (Grid 12) := box19925_6_gram8_run0Rows.map Grid.ofRows
private theorem box19925_6_gram8_run0_eq : (box19925_6_gram7_left.bind (run row19925Orientation.signs 8 0x762161977196917661a476a364a361a3)) = box19925_6_gram8_run0 := by decide +kernel

private theorem box19925_6_gram8_run : box19925_6_gram7_left.bind (run row19925Orientation.signs 8 0x762161977196917661a476a364a361a3) = box19925_6_gram8_run0 :=
  box19925_6_gram8_run0_eq

def box19925_6_gram8 : Tree 12 := .close 8 0x762161977196917661a476a364a361a3
private theorem box19925_6_gram8_checked : box19925_6_gram8.checkToFrom row19925Orientation.signs (fun _ => false) box19925_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box19925_6_gram8_run (by decide +kernel)

private def box19925_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_6_gram7_right.bind (run row19925Orientation.signs 8 0x4321213042a632a6647576a3a2636532))).map Grid.toRows)
private def box19925_6_gram9_run0 : Option (Grid 12) := box19925_6_gram9_run0Rows.map Grid.ofRows
private theorem box19925_6_gram9_run0_eq : (box19925_6_gram7_right.bind (run row19925Orientation.signs 8 0x4321213042a632a6647576a3a2636532)) = box19925_6_gram9_run0 := by decide +kernel

private theorem box19925_6_gram9_run : box19925_6_gram7_right.bind (run row19925Orientation.signs 8 0x4321213042a632a6647576a3a2636532) = box19925_6_gram9_run0 :=
  box19925_6_gram9_run0_eq

def box19925_6_gram9 : Tree 12 := .close 8 0x4321213042a632a6647576a3a2636532
private theorem box19925_6_gram9_checked : box19925_6_gram9.checkToFrom row19925Orientation.signs (fun _ => false) box19925_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box19925_6_gram9_run (by decide +kernel)

def box19925_6_gram7 : Tree 12 := .split 3 0x43a554979175 3 6 (-67959204575987) box19925_6_gram8 box19925_6_gram9
private theorem box19925_6_gram7_checked : box19925_6_gram7.checkToFrom row19925Orientation.signs (fun _ => false) box19925_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box19925_6_gram7_run box19925_6_gram7_left_eq box19925_6_gram7_right_eq box19925_6_gram8_checked box19925_6_gram9_checked

private def box19925_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19925_6_gram6_right.bind (run row19925Orientation.signs 11 0x321032b9219792a691a4b983a98393b2b9a892a6a975))).map Grid.toRows)
private def box19925_6_gram10_run0 : Option (Grid 12) := box19925_6_gram10_run0Rows.map Grid.ofRows
private theorem box19925_6_gram10_run0_eq : (box19925_6_gram6_right.bind (run row19925Orientation.signs 11 0x321032b9219792a691a4b983a98393b2b9a892a6a975)) = box19925_6_gram10_run0 := by decide +kernel

private theorem box19925_6_gram10_run : box19925_6_gram6_right.bind (run row19925Orientation.signs 11 0x321032b9219792a691a4b983a98393b2b9a892a6a975) = box19925_6_gram10_run0 :=
  box19925_6_gram10_run0_eq

def box19925_6_gram10 : Tree 12 := .close 11 0x321032b9219792a691a4b983a98393b2b9a892a6a975
private theorem box19925_6_gram10_checked : box19925_6_gram10.checkToFrom row19925Orientation.signs (fun _ => false) box19925_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box19925_6_gram10_run (by decide +kernel)

def box19925_6_gram6 : Tree 12 := .split 19 0x2130321072b3b253a25321533210215321303210215321303210215321303210215321303210 5 9 (-92474528608925) box19925_6_gram7 box19925_6_gram10
private theorem box19925_6_gram6_checked : box19925_6_gram6.checkToFrom row19925Orientation.signs (fun _ => false) box19925_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box19925_6_gram6_run box19925_6_gram6_left_eq box19925_6_gram6_right_eq box19925_6_gram7_checked box19925_6_gram10_checked

def box19925_6_gram0 : Tree 12 := .split 18 0x213063a8a387a18781a5a175a5b372a3a17395b8a3b863a7b265917485b375b3b0838573 0 9 (9011468046767) box19925_6_gram1 box19925_6_gram6
private theorem box19925_6_gram0_checked : box19925_6_gram0.checkToFrom row19925Orientation.signs (fun _ => false) box19925_6_start = true :=
  Tree.checkToFrom_split_eq box19925_6_gram0_run box19925_6_gram0_left_eq box19925_6_gram0_right_eq box19925_6_gram1_checked box19925_6_gram6_checked

def box19925_6 : CoherenceTree 12 := .box box19925_6_gram0

theorem box19925_6_checked : box19925_6.withAngles row19925Pattern row19925Orientation.signs row19925Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19925Pattern) (s := row19925Orientation.signs) (cuts := row19925Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box19925_6_gram0)
    box19925_6_start_eq box19925_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
