module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11157 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11157_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11157Pattern row11157Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box11157_11_start : Option (Grid 12) := box11157_11_startRows.map Grid.ofRows
private theorem box11157_11_start_eq : (some (angleStart row11157Pattern row11157Cuts (208590549928640, 208959985835573))) = box11157_11_start := by decide +kernel

private def box11157_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_11_start.bind (run row11157Orientation.signs 4 0x95a895ba84a96397))).map Grid.toRows)
private def box11157_11_gram0_run0 : Option (Grid 12) := box11157_11_gram0_run0Rows.map Grid.ofRows
private theorem box11157_11_gram0_run0_eq : (box11157_11_start.bind (run row11157Orientation.signs 4 0x95a895ba84a96397)) = box11157_11_gram0_run0 := by decide +kernel

private theorem box11157_11_gram0_run : box11157_11_start.bind (run row11157Orientation.signs 4 0x95a895ba84a96397) = box11157_11_gram0_run0 :=
  box11157_11_gram0_run0_eq

private def box11157_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_11_gram0_run0 0 0 4 8 (97791840338740) false).map Grid.toRows)
private def box11157_11_gram0_left : Option (Grid 12) := box11157_11_gram0_leftRows.map Grid.ofRows
private theorem box11157_11_gram0_left_eq : splitChild? row11157Orientation.signs box11157_11_gram0_run0 0 0 4 8 (97791840338740) false = box11157_11_gram0_left := by decide +kernel

private def box11157_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_11_gram0_run0 0 0 4 8 (97791840338740) true).map Grid.toRows)
private def box11157_11_gram0_right : Option (Grid 12) := box11157_11_gram0_rightRows.map Grid.ofRows
private theorem box11157_11_gram0_right_eq : splitChild? row11157Orientation.signs box11157_11_gram0_run0 0 0 4 8 (97791840338740) true = box11157_11_gram0_right := by decide +kernel

private theorem box11157_11_gram1_run : box11157_11_gram0_left.bind (run row11157Orientation.signs 0 0x0) = box11157_11_gram0_left :=
  run_from_zero row11157Orientation.signs 0 box11157_11_gram0_left

private def box11157_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_11_gram0_left 0 0 4 8 (62737066220534) false).map Grid.toRows)
private def box11157_11_gram1_left : Option (Grid 12) := box11157_11_gram1_leftRows.map Grid.ofRows
private theorem box11157_11_gram1_left_eq : splitChild? row11157Orientation.signs box11157_11_gram0_left 0 0 4 8 (62737066220534) false = box11157_11_gram1_left := by decide +kernel

private def box11157_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_11_gram0_left 0 0 4 8 (62737066220534) true).map Grid.toRows)
private def box11157_11_gram1_right : Option (Grid 12) := box11157_11_gram1_rightRows.map Grid.ofRows
private theorem box11157_11_gram1_right_eq : splitChild? row11157Orientation.signs box11157_11_gram0_left 0 0 4 8 (62737066220534) true = box11157_11_gram1_right := by decide +kernel

private def box11157_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_11_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498))).map Grid.toRows)
private def box11157_11_gram2_run0 : Option (Grid 12) := box11157_11_gram2_run0Rows.map Grid.ofRows
private theorem box11157_11_gram2_run0_eq : (box11157_11_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498)) = box11157_11_gram2_run0 := by decide +kernel

private theorem box11157_11_gram2_run : box11157_11_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498) = box11157_11_gram2_run0 :=
  box11157_11_gram2_run0_eq

def box11157_11_gram2 : Tree 12 := .close 5 0xb4a8b4a5b48554a85498
private theorem box11157_11_gram2_checked : box11157_11_gram2.checkToFrom row11157Orientation.signs (fun _ => false) box11157_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box11157_11_gram2_run (by decide +kernel)

private theorem box11157_11_gram3_run : box11157_11_gram1_right.bind (run row11157Orientation.signs 0 0x0) = box11157_11_gram1_right :=
  run_from_zero row11157Orientation.signs 0 box11157_11_gram1_right

private def box11157_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_11_gram1_right 0 0 4 8 (80264453279637) false).map Grid.toRows)
private def box11157_11_gram3_left : Option (Grid 12) := box11157_11_gram3_leftRows.map Grid.ofRows
private theorem box11157_11_gram3_left_eq : splitChild? row11157Orientation.signs box11157_11_gram1_right 0 0 4 8 (80264453279637) false = box11157_11_gram3_left := by decide +kernel

private def box11157_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_11_gram1_right 0 0 4 8 (80264453279637) true).map Grid.toRows)
private def box11157_11_gram3_right : Option (Grid 12) := box11157_11_gram3_rightRows.map Grid.ofRows
private theorem box11157_11_gram3_right_eq : splitChild? row11157Orientation.signs box11157_11_gram1_right 0 0 4 8 (80264453279637) true = box11157_11_gram3_right := by decide +kernel

private def box11157_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_11_gram3_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498))).map Grid.toRows)
private def box11157_11_gram4_run0 : Option (Grid 12) := box11157_11_gram4_run0Rows.map Grid.ofRows
private theorem box11157_11_gram4_run0_eq : (box11157_11_gram3_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498)) = box11157_11_gram4_run0 := by decide +kernel

private theorem box11157_11_gram4_run : box11157_11_gram3_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498) = box11157_11_gram4_run0 :=
  box11157_11_gram4_run0_eq

def box11157_11_gram4 : Tree 12 := .close 5 0xb4a8b4a5b48554a85498
private theorem box11157_11_gram4_checked : box11157_11_gram4.checkToFrom row11157Orientation.signs (fun _ => false) box11157_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box11157_11_gram4_run (by decide +kernel)

private def box11157_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_11_gram3_right.bind (run row11157Orientation.signs 17 0xb641b6a861b7b176b1a4b694b4a8a176b4a5b485a684a7b9b9a854a854868694a984))).map Grid.toRows)
private def box11157_11_gram5_run0 : Option (Grid 12) := box11157_11_gram5_run0Rows.map Grid.ofRows
private theorem box11157_11_gram5_run0_eq : (box11157_11_gram3_right.bind (run row11157Orientation.signs 17 0xb641b6a861b7b176b1a4b694b4a8a176b4a5b485a684a7b9b9a854a854868694a984)) = box11157_11_gram5_run0 := by decide +kernel

private theorem box11157_11_gram5_run : box11157_11_gram3_right.bind (run row11157Orientation.signs 17 0xb641b6a861b7b176b1a4b694b4a8a176b4a5b485a684a7b9b9a854a854868694a984) = box11157_11_gram5_run0 :=
  box11157_11_gram5_run0_eq

def box11157_11_gram5 : Tree 12 := .close 17 0xb641b6a861b7b176b1a4b694b4a8a176b4a5b485a684a7b9b9a854a854868694a984
private theorem box11157_11_gram5_checked : box11157_11_gram5.checkToFrom row11157Orientation.signs (fun _ => false) box11157_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box11157_11_gram5_run (by decide +kernel)

def box11157_11_gram3 : Tree 12 := .split 0 0x0 4 8 (80264453279637) box11157_11_gram4 box11157_11_gram5
private theorem box11157_11_gram3_checked : box11157_11_gram3.checkToFrom row11157Orientation.signs (fun _ => false) box11157_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box11157_11_gram3_run box11157_11_gram3_left_eq box11157_11_gram3_right_eq box11157_11_gram4_checked box11157_11_gram5_checked

def box11157_11_gram1 : Tree 12 := .split 0 0x0 4 8 (62737066220534) box11157_11_gram2 box11157_11_gram3
private theorem box11157_11_gram1_checked : box11157_11_gram1.checkToFrom row11157Orientation.signs (fun _ => false) box11157_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box11157_11_gram1_run box11157_11_gram1_left_eq box11157_11_gram1_right_eq box11157_11_gram2_checked box11157_11_gram3_checked

private def box11157_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_11_gram0_right.bind (run row11157Orientation.signs 32 0x312032b8b3a8a386637575b421b4b1a48264a341431074b9b9a8b4a854a853864386a186b176b685a685b485b28563757465869465846184a96482648254b1838163403181a68496b38643864286b685a685637543658694a684658454a8849654868694849686946598849686948254))).map Grid.toRows)
private def box11157_11_gram6_run0 : Option (Grid 12) := box11157_11_gram6_run0Rows.map Grid.ofRows
private theorem box11157_11_gram6_run0_eq : (box11157_11_gram0_right.bind (run row11157Orientation.signs 32 0x312032b8b3a8a386637575b421b4b1a48264a341431074b9b9a8b4a854a853864386a186b176b685a685b485b28563757465869465846184a96482648254b1838163403181a68496b38643864286b685a685637543658694a684658454a8849654868694849686946598849686948254)) = box11157_11_gram6_run0 := by decide +kernel

private def box11157_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_11_gram6_run0.bind (run row11157Orientation.signs 24 0x312032b8b3a8a386637575b421b4b1a48264a341431074b9b9a8b4a854a853864386a186b176b685a685b485b2856375))).map Grid.toRows)
private def box11157_11_gram6_run32 : Option (Grid 12) := box11157_11_gram6_run32Rows.map Grid.ofRows
private theorem box11157_11_gram6_run32_eq : (box11157_11_gram6_run0.bind (run row11157Orientation.signs 24 0x312032b8b3a8a386637575b421b4b1a48264a341431074b9b9a8b4a854a853864386a186b176b685a685b485b2856375)) = box11157_11_gram6_run32 := by decide +kernel

private theorem box11157_11_gram6_run : box11157_11_gram0_right.bind (run row11157Orientation.signs 56 0x312032b8b3a8a386637575b421b4b1a48264a341431074b9b9a8b4a854a853864386a186b176b685a685b485b28563757465869465846184a96482648254b1838163403181a68496b38643864286b685a685637543658694a684658454a8849654868694849686946598849686948254) = box11157_11_gram6_run32 :=
  run_from_eq row11157Orientation.signs 32 24 0x312032b8b3a8a386637575b421b4b1a48264a341431074b9b9a8b4a854a853864386a186b176b685a685b485b28563757465869465846184a96482648254b1838163403181a68496b38643864286b685a685637543658694a684658454a8849654868694849686946598849686948254 box11157_11_gram6_run0_eq (box11157_11_gram6_run32_eq)

def box11157_11_gram6 : Tree 12 := .close 56 0x312032b8b3a8a386637575b421b4b1a48264a341431074b9b9a8b4a854a853864386a186b176b685a685b485b28563757465869465846184a96482648254b1838163403181a68496b38643864286b685a685637543658694a684658454a8849654868694849686946598849686948254
private theorem box11157_11_gram6_checked : box11157_11_gram6.checkToFrom row11157Orientation.signs (fun _ => false) box11157_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box11157_11_gram6_run (by decide +kernel)

def box11157_11_gram0 : Tree 12 := .split 4 0x95a895ba84a96397 4 8 (97791840338740) box11157_11_gram1 box11157_11_gram6
private theorem box11157_11_gram0_checked : box11157_11_gram0.checkToFrom row11157Orientation.signs (fun _ => false) box11157_11_start = true :=
  Tree.checkToFrom_split_eq box11157_11_gram0_run box11157_11_gram0_left_eq box11157_11_gram0_right_eq box11157_11_gram1_checked box11157_11_gram6_checked

def box11157_11 : CoherenceTree 12 := .box box11157_11_gram0

theorem box11157_11_checked : box11157_11.withAngles row11157Pattern row11157Orientation.signs row11157Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11157Pattern) (s := row11157Orientation.signs) (cuts := row11157Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11157_11_gram0)
    box11157_11_start_eq box11157_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
