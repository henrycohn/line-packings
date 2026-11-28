module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29527 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29527_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29527Pattern row29527Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box29527_5_start : Option (Grid 12) := box29527_5_startRows.map Grid.ofRows
private theorem box29527_5_start_eq : (some (angleStart row29527Pattern row29527Cuts (206743370393976, 207112806300908))) = box29527_5_start := by decide +kernel

private def box29527_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_5_start.bind (run row29527Orientation.signs 10 0xb470b071b4979473a043b092b791327073407310))).map Grid.toRows)
private def box29527_5_gram0_run0 : Option (Grid 12) := box29527_5_gram0_run0Rows.map Grid.ofRows
private theorem box29527_5_gram0_run0_eq : (box29527_5_start.bind (run row29527Orientation.signs 10 0xb470b071b4979473a043b092b791327073407310)) = box29527_5_gram0_run0 := by decide +kernel

private theorem box29527_5_gram0_run : box29527_5_start.bind (run row29527Orientation.signs 10 0xb470b071b4979473a043b092b791327073407310) = box29527_5_gram0_run0 :=
  box29527_5_gram0_run0_eq

private def box29527_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_5_gram0_run0 0 0 2 4 (-104502055867165) false).map Grid.toRows)
private def box29527_5_gram0_left : Option (Grid 12) := box29527_5_gram0_leftRows.map Grid.ofRows
private theorem box29527_5_gram0_left_eq : splitChild? row29527Orientation.signs box29527_5_gram0_run0 0 0 2 4 (-104502055867165) false = box29527_5_gram0_left := by decide +kernel

private def box29527_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_5_gram0_run0 0 0 2 4 (-104502055867165) true).map Grid.toRows)
private def box29527_5_gram0_right : Option (Grid 12) := box29527_5_gram0_rightRows.map Grid.ofRows
private theorem box29527_5_gram0_right_eq : splitChild? row29527Orientation.signs box29527_5_gram0_run0 0 0 2 4 (-104502055867165) true = box29527_5_gram0_right := by decide +kernel

private theorem box29527_5_gram1_run : box29527_5_gram0_left.bind (run row29527Orientation.signs 0 0x0) = box29527_5_gram0_left :=
  run_from_zero row29527Orientation.signs 0 box29527_5_gram0_left

private def box29527_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_5_gram0_left 0 0 2 4 (-141874939208175) false).map Grid.toRows)
private def box29527_5_gram1_left : Option (Grid 12) := box29527_5_gram1_leftRows.map Grid.ofRows
private theorem box29527_5_gram1_left_eq : splitChild? row29527Orientation.signs box29527_5_gram0_left 0 0 2 4 (-141874939208175) false = box29527_5_gram1_left := by decide +kernel

private def box29527_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_5_gram0_left 0 0 2 4 (-141874939208175) true).map Grid.toRows)
private def box29527_5_gram1_right : Option (Grid 12) := box29527_5_gram1_rightRows.map Grid.ofRows
private theorem box29527_5_gram1_right_eq : splitChild? row29527Orientation.signs box29527_5_gram0_left 0 0 2 4 (-141874939208175) true = box29527_5_gram1_right := by decide +kernel

private def box29527_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_5_gram1_left.bind (run row29527Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29527_5_gram2_run0 : Option (Grid 12) := box29527_5_gram2_run0Rows.map Grid.ofRows
private theorem box29527_5_gram2_run0_eq : (box29527_5_gram1_left.bind (run row29527Orientation.signs 1 0x4120)) = box29527_5_gram2_run0 := by decide +kernel

private theorem box29527_5_gram2_run : box29527_5_gram1_left.bind (run row29527Orientation.signs 1 0x4120) = box29527_5_gram2_run0 :=
  box29527_5_gram2_run0_eq

def box29527_5_gram2 : Tree 12 := .close 1 0x4120
private theorem box29527_5_gram2_checked : box29527_5_gram2.checkToFrom row29527Orientation.signs (fun _ => false) box29527_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box29527_5_gram2_run (by decide +kernel)

private def box29527_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_5_gram1_right.bind (run row29527Orientation.signs 5 0xb2a8ba5284a6a2646472))).map Grid.toRows)
private def box29527_5_gram3_run0 : Option (Grid 12) := box29527_5_gram3_run0Rows.map Grid.ofRows
private theorem box29527_5_gram3_run0_eq : (box29527_5_gram1_right.bind (run row29527Orientation.signs 5 0xb2a8ba5284a6a2646472)) = box29527_5_gram3_run0 := by decide +kernel

private theorem box29527_5_gram3_run : box29527_5_gram1_right.bind (run row29527Orientation.signs 5 0xb2a8ba5284a6a2646472) = box29527_5_gram3_run0 :=
  box29527_5_gram3_run0_eq

private def box29527_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_5_gram3_run0 0 0 2 4 (-123188497537670) false).map Grid.toRows)
private def box29527_5_gram3_left : Option (Grid 12) := box29527_5_gram3_leftRows.map Grid.ofRows
private theorem box29527_5_gram3_left_eq : splitChild? row29527Orientation.signs box29527_5_gram3_run0 0 0 2 4 (-123188497537670) false = box29527_5_gram3_left := by decide +kernel

private def box29527_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_5_gram3_run0 0 0 2 4 (-123188497537670) true).map Grid.toRows)
private def box29527_5_gram3_right : Option (Grid 12) := box29527_5_gram3_rightRows.map Grid.ofRows
private theorem box29527_5_gram3_right_eq : splitChild? row29527Orientation.signs box29527_5_gram3_run0 0 0 2 4 (-123188497537670) true = box29527_5_gram3_right := by decide +kernel

private def box29527_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_5_gram3_left.bind (run row29527Orientation.signs 22 0x70b880b7b0748064b482706287426042b791b291b0417140b2a884a6a2649143b4826472ba529432b2912140))).map Grid.toRows)
private def box29527_5_gram4_run0 : Option (Grid 12) := box29527_5_gram4_run0Rows.map Grid.ofRows
private theorem box29527_5_gram4_run0_eq : (box29527_5_gram3_left.bind (run row29527Orientation.signs 22 0x70b880b7b0748064b482706287426042b791b291b0417140b2a884a6a2649143b4826472ba529432b2912140)) = box29527_5_gram4_run0 := by decide +kernel

private theorem box29527_5_gram4_run : box29527_5_gram3_left.bind (run row29527Orientation.signs 22 0x70b880b7b0748064b482706287426042b791b291b0417140b2a884a6a2649143b4826472ba529432b2912140) = box29527_5_gram4_run0 :=
  box29527_5_gram4_run0_eq

def box29527_5_gram4 : Tree 12 := .close 22 0x70b880b7b0748064b482706287426042b791b291b0417140b2a884a6a2649143b4826472ba529432b2912140
private theorem box29527_5_gram4_checked : box29527_5_gram4.checkToFrom row29527Orientation.signs (fun _ => false) box29527_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box29527_5_gram4_run (by decide +kernel)

private def box29527_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_5_gram3_right.bind (run row29527Orientation.signs 32 0x42b942a9a9b894b8a2b8b4a8b2a8ba87b48784a6a784a28486728742a932943298b187b1b791b7819871ba70a740324081407140842081b73274a0648064a0827062874260428170734081407140813084a6a9748374a764a26464728072874286427042))).map Grid.toRows)
private def box29527_5_gram5_run0 : Option (Grid 12) := box29527_5_gram5_run0Rows.map Grid.ofRows
private theorem box29527_5_gram5_run0_eq : (box29527_5_gram3_right.bind (run row29527Orientation.signs 32 0x42b942a9a9b894b8a2b8b4a8b2a8ba87b48784a6a784a28486728742a932943298b187b1b791b7819871ba70a740324081407140842081b73274a0648064a0827062874260428170734081407140813084a6a9748374a764a26464728072874286427042)) = box29527_5_gram5_run0 := by decide +kernel

private def box29527_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_5_gram5_run0.bind (run row29527Orientation.signs 18 0x42b942a9a9b894b8a2b8b4a8b2a8ba87b48784a6a784a28486728742a932943298b187b1))).map Grid.toRows)
private def box29527_5_gram5_run32 : Option (Grid 12) := box29527_5_gram5_run32Rows.map Grid.ofRows
private theorem box29527_5_gram5_run32_eq : (box29527_5_gram5_run0.bind (run row29527Orientation.signs 18 0x42b942a9a9b894b8a2b8b4a8b2a8ba87b48784a6a784a28486728742a932943298b187b1)) = box29527_5_gram5_run32 := by decide +kernel

private theorem box29527_5_gram5_run : box29527_5_gram3_right.bind (run row29527Orientation.signs 50 0x42b942a9a9b894b8a2b8b4a8b2a8ba87b48784a6a784a28486728742a932943298b187b1b791b7819871ba70a740324081407140842081b73274a0648064a0827062874260428170734081407140813084a6a9748374a764a26464728072874286427042) = box29527_5_gram5_run32 :=
  run_from_eq row29527Orientation.signs 32 18 0x42b942a9a9b894b8a2b8b4a8b2a8ba87b48784a6a784a28486728742a932943298b187b1b791b7819871ba70a740324081407140842081b73274a0648064a0827062874260428170734081407140813084a6a9748374a764a26464728072874286427042 box29527_5_gram5_run0_eq (box29527_5_gram5_run32_eq)

def box29527_5_gram5 : Tree 12 := .close 50 0x42b942a9a9b894b8a2b8b4a8b2a8ba87b48784a6a784a28486728742a932943298b187b1b791b7819871ba70a740324081407140842081b73274a0648064a0827062874260428170734081407140813084a6a9748374a764a26464728072874286427042
private theorem box29527_5_gram5_checked : box29527_5_gram5.checkToFrom row29527Orientation.signs (fun _ => false) box29527_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box29527_5_gram5_run (by decide +kernel)

def box29527_5_gram3 : Tree 12 := .split 5 0xb2a8ba5284a6a2646472 2 4 (-123188497537670) box29527_5_gram4 box29527_5_gram5
private theorem box29527_5_gram3_checked : box29527_5_gram3.checkToFrom row29527Orientation.signs (fun _ => false) box29527_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box29527_5_gram3_run box29527_5_gram3_left_eq box29527_5_gram3_right_eq box29527_5_gram4_checked box29527_5_gram5_checked

def box29527_5_gram1 : Tree 12 := .split 0 0x0 2 4 (-141874939208175) box29527_5_gram2 box29527_5_gram3
private theorem box29527_5_gram1_checked : box29527_5_gram1.checkToFrom row29527Orientation.signs (fun _ => false) box29527_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box29527_5_gram1_run box29527_5_gram1_left_eq box29527_5_gram1_right_eq box29527_5_gram2_checked box29527_5_gram3_checked

private theorem box29527_5_gram6_run : box29527_5_gram0_right.bind (run row29527Orientation.signs 0 0x0) = box29527_5_gram0_right :=
  run_from_zero row29527Orientation.signs 0 box29527_5_gram0_right

private def box29527_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_5_gram0_right 0 0 2 4 (-65528147732544) false).map Grid.toRows)
private def box29527_5_gram6_left : Option (Grid 12) := box29527_5_gram6_leftRows.map Grid.ofRows
private theorem box29527_5_gram6_left_eq : splitChild? row29527Orientation.signs box29527_5_gram0_right 0 0 2 4 (-65528147732544) false = box29527_5_gram6_left := by decide +kernel

private def box29527_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_5_gram0_right 0 0 2 4 (-65528147732544) true).map Grid.toRows)
private def box29527_5_gram6_right : Option (Grid 12) := box29527_5_gram6_rightRows.map Grid.ofRows
private theorem box29527_5_gram6_right_eq : splitChild? row29527Orientation.signs box29527_5_gram0_right 0 0 2 4 (-65528147732544) true = box29527_5_gram6_right := by decide +kernel

private def box29527_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_5_gram6_left.bind (run row29527Orientation.signs 32 0xb043b492b392b0429432b281b34132408140214021303210b4a8b2a8b1a581a421a4a2848042ba71a740a140a1308130213084a6a086836486428042634084206320639784a63274a064806496428642604284a66472))).map Grid.toRows)
private def box29527_5_gram7_run0 : Option (Grid 12) := box29527_5_gram7_run0Rows.map Grid.ofRows
private theorem box29527_5_gram7_run0_eq : (box29527_5_gram6_left.bind (run row29527Orientation.signs 32 0xb043b492b392b0429432b281b34132408140214021303210b4a8b2a8b1a581a421a4a2848042ba71a740a140a1308130213084a6a086836486428042634084206320639784a63274a064806496428642604284a66472)) = box29527_5_gram7_run0 := by decide +kernel

private def box29527_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_5_gram7_run0.bind (run row29527Orientation.signs 11 0xb043b492b392b0429432b281b3413240814021402130))).map Grid.toRows)
private def box29527_5_gram7_run32 : Option (Grid 12) := box29527_5_gram7_run32Rows.map Grid.ofRows
private theorem box29527_5_gram7_run32_eq : (box29527_5_gram7_run0.bind (run row29527Orientation.signs 11 0xb043b492b392b0429432b281b3413240814021402130)) = box29527_5_gram7_run32 := by decide +kernel

private theorem box29527_5_gram7_run : box29527_5_gram6_left.bind (run row29527Orientation.signs 43 0xb043b492b392b0429432b281b34132408140214021303210b4a8b2a8b1a581a421a4a2848042ba71a740a140a1308130213084a6a086836486428042634084206320639784a63274a064806496428642604284a66472) = box29527_5_gram7_run32 :=
  run_from_eq row29527Orientation.signs 32 11 0xb043b492b392b0429432b281b34132408140214021303210b4a8b2a8b1a581a421a4a2848042ba71a740a140a1308130213084a6a086836486428042634084206320639784a63274a064806496428642604284a66472 box29527_5_gram7_run0_eq (box29527_5_gram7_run32_eq)

def box29527_5_gram7 : Tree 12 := .close 43 0xb043b492b392b0429432b281b34132408140214021303210b4a8b2a8b1a581a421a4a2848042ba71a740a140a1308130213084a6a086836486428042634084206320639784a63274a064806496428642604284a66472
private theorem box29527_5_gram7_checked : box29527_5_gram7.checkToFrom row29527Orientation.signs (fun _ => false) box29527_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box29527_5_gram7_run (by decide +kernel)

private def box29527_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_5_gram6_right.bind (run row29527Orientation.signs 3 0x947294323240))).map Grid.toRows)
private def box29527_5_gram8_run0 : Option (Grid 12) := box29527_5_gram8_run0Rows.map Grid.ofRows
private theorem box29527_5_gram8_run0_eq : (box29527_5_gram6_right.bind (run row29527Orientation.signs 3 0x947294323240)) = box29527_5_gram8_run0 := by decide +kernel

private theorem box29527_5_gram8_run : box29527_5_gram6_right.bind (run row29527Orientation.signs 3 0x947294323240) = box29527_5_gram8_run0 :=
  box29527_5_gram8_run0_eq

def box29527_5_gram8 : Tree 12 := .close 3 0x947294323240
private theorem box29527_5_gram8_checked : box29527_5_gram8.checkToFrom row29527Orientation.signs (fun _ => false) box29527_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box29527_5_gram8_run (by decide +kernel)

def box29527_5_gram6 : Tree 12 := .split 0 0x0 2 4 (-65528147732544) box29527_5_gram7 box29527_5_gram8
private theorem box29527_5_gram6_checked : box29527_5_gram6.checkToFrom row29527Orientation.signs (fun _ => false) box29527_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box29527_5_gram6_run box29527_5_gram6_left_eq box29527_5_gram6_right_eq box29527_5_gram7_checked box29527_5_gram8_checked

def box29527_5_gram0 : Tree 12 := .split 10 0xb470b071b4979473a043b092b791327073407310 2 4 (-104502055867165) box29527_5_gram1 box29527_5_gram6
private theorem box29527_5_gram0_checked : box29527_5_gram0.checkToFrom row29527Orientation.signs (fun _ => false) box29527_5_start = true :=
  Tree.checkToFrom_split_eq box29527_5_gram0_run box29527_5_gram0_left_eq box29527_5_gram0_right_eq box29527_5_gram1_checked box29527_5_gram6_checked

def box29527_5 : CoherenceTree 12 := .box box29527_5_gram0

theorem box29527_5_checked : box29527_5.withAngles row29527Pattern row29527Orientation.signs row29527Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29527Pattern) (s := row29527Orientation.signs) (cuts := row29527Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box29527_5_gram0)
    box29527_5_start_eq box29527_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
