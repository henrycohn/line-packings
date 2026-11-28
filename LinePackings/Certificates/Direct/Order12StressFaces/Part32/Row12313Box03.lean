module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12313 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12313_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12313Pattern row12313Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box12313_3_start : Option (Grid 12) := box12313_3_startRows.map Grid.ofRows
private theorem box12313_3_start_eq : (some (angleStart row12313Pattern row12313Cuts (204896190859312, 205265626766245))) = box12313_3_start := by decide +kernel

private def box12313_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_start.bind (run row12313Orientation.signs 6 0x321021303210213040315120))).map Grid.toRows)
private def box12313_3_gram0_run0 : Option (Grid 12) := box12313_3_gram0_run0Rows.map Grid.ofRows
private theorem box12313_3_gram0_run0_eq : (box12313_3_start.bind (run row12313Orientation.signs 6 0x321021303210213040315120)) = box12313_3_gram0_run0 := by decide +kernel

private theorem box12313_3_gram0_run : box12313_3_start.bind (run row12313Orientation.signs 6 0x321021303210213040315120) = box12313_3_gram0_run0 :=
  box12313_3_gram0_run0_eq

private def box12313_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_3_gram0_run0 0 0 6 11 (-111046945961444) false).map Grid.toRows)
private def box12313_3_gram0_left : Option (Grid 12) := box12313_3_gram0_leftRows.map Grid.ofRows
private theorem box12313_3_gram0_left_eq : splitChild? row12313Orientation.signs box12313_3_gram0_run0 0 0 6 11 (-111046945961444) false = box12313_3_gram0_left := by decide +kernel

private def box12313_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_3_gram0_run0 0 0 6 11 (-111046945961444) true).map Grid.toRows)
private def box12313_3_gram0_right : Option (Grid 12) := box12313_3_gram0_rightRows.map Grid.ofRows
private theorem box12313_3_gram0_right_eq : splitChild? row12313Orientation.signs box12313_3_gram0_run0 0 0 6 11 (-111046945961444) true = box12313_3_gram0_right := by decide +kernel

private def box12313_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram0_left.bind (run row12313Orientation.signs 6 0x926564ba65b885b682b6b386))).map Grid.toRows)
private def box12313_3_gram1_run0 : Option (Grid 12) := box12313_3_gram1_run0Rows.map Grid.ofRows
private theorem box12313_3_gram1_run0_eq : (box12313_3_gram0_left.bind (run row12313Orientation.signs 6 0x926564ba65b885b682b6b386)) = box12313_3_gram1_run0 := by decide +kernel

private theorem box12313_3_gram1_run : box12313_3_gram0_left.bind (run row12313Orientation.signs 6 0x926564ba65b885b682b6b386) = box12313_3_gram1_run0 :=
  box12313_3_gram1_run0_eq

private def box12313_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_3_gram1_run0 0 0 9 11 (-81895707081689) false).map Grid.toRows)
private def box12313_3_gram1_left : Option (Grid 12) := box12313_3_gram1_leftRows.map Grid.ofRows
private theorem box12313_3_gram1_left_eq : splitChild? row12313Orientation.signs box12313_3_gram1_run0 0 0 9 11 (-81895707081689) false = box12313_3_gram1_left := by decide +kernel

private def box12313_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_3_gram1_run0 0 0 9 11 (-81895707081689) true).map Grid.toRows)
private def box12313_3_gram1_right : Option (Grid 12) := box12313_3_gram1_rightRows.map Grid.ofRows
private theorem box12313_3_gram1_right_eq : splitChild? row12313Orientation.signs box12313_3_gram1_run0 0 0 9 11 (-81895707081689) true = box12313_3_gram1_right := by decide +kernel

private def box12313_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram1_left.bind (run row12313Orientation.signs 18 0x71a661a4618381a2a1422130a7b9a197a7b6429632868295a964617364b963b7b69792b6))).map Grid.toRows)
private def box12313_3_gram2_run0 : Option (Grid 12) := box12313_3_gram2_run0Rows.map Grid.ofRows
private theorem box12313_3_gram2_run0_eq : (box12313_3_gram1_left.bind (run row12313Orientation.signs 18 0x71a661a4618381a2a1422130a7b9a197a7b6429632868295a964617364b963b7b69792b6)) = box12313_3_gram2_run0 := by decide +kernel

private theorem box12313_3_gram2_run : box12313_3_gram1_left.bind (run row12313Orientation.signs 18 0x71a661a4618381a2a1422130a7b9a197a7b6429632868295a964617364b963b7b69792b6) = box12313_3_gram2_run0 :=
  box12313_3_gram2_run0_eq

def box12313_3_gram2 : Tree 12 := .close 18 0x71a661a4618381a2a1422130a7b9a197a7b6429632868295a964617364b963b7b69792b6
private theorem box12313_3_gram2_checked : box12313_3_gram2.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box12313_3_gram2_run (by decide +kernel)

private def box12313_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram1_right.bind (run row12313Orientation.signs 14 0x92b6b682a0766082603221303286829563b7a7b692b6b682829585b9))).map Grid.toRows)
private def box12313_3_gram3_run0 : Option (Grid 12) := box12313_3_gram3_run0Rows.map Grid.ofRows
private theorem box12313_3_gram3_run0_eq : (box12313_3_gram1_right.bind (run row12313Orientation.signs 14 0x92b6b682a0766082603221303286829563b7a7b692b6b682829585b9)) = box12313_3_gram3_run0 := by decide +kernel

private theorem box12313_3_gram3_run : box12313_3_gram1_right.bind (run row12313Orientation.signs 14 0x92b6b682a0766082603221303286829563b7a7b692b6b682829585b9) = box12313_3_gram3_run0 :=
  box12313_3_gram3_run0_eq

private def box12313_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_3_gram3_run0 0 0 9 11 (-49361986119166) false).map Grid.toRows)
private def box12313_3_gram3_left : Option (Grid 12) := box12313_3_gram3_leftRows.map Grid.ofRows
private theorem box12313_3_gram3_left_eq : splitChild? row12313Orientation.signs box12313_3_gram3_run0 0 0 9 11 (-49361986119166) false = box12313_3_gram3_left := by decide +kernel

private def box12313_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_3_gram3_run0 0 0 9 11 (-49361986119166) true).map Grid.toRows)
private def box12313_3_gram3_right : Option (Grid 12) := box12313_3_gram3_rightRows.map Grid.ofRows
private theorem box12313_3_gram3_right_eq : splitChild? row12313Orientation.signs box12313_3_gram3_run0 0 0 9 11 (-49361986119166) true = box12313_3_gram3_right := by decide +kernel

private def box12313_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram3_left.bind (run row12313Orientation.signs 21 0x61a4a14261302130a120321042963286a086829560822130321085b964b992b682b63286829521303210))).map Grid.toRows)
private def box12313_3_gram4_run0 : Option (Grid 12) := box12313_3_gram4_run0Rows.map Grid.ofRows
private theorem box12313_3_gram4_run0_eq : (box12313_3_gram3_left.bind (run row12313Orientation.signs 21 0x61a4a14261302130a120321042963286a086829560822130321085b964b992b682b63286829521303210)) = box12313_3_gram4_run0 := by decide +kernel

private theorem box12313_3_gram4_run : box12313_3_gram3_left.bind (run row12313Orientation.signs 21 0x61a4a14261302130a120321042963286a086829560822130321085b964b992b682b63286829521303210) = box12313_3_gram4_run0 :=
  box12313_3_gram4_run0_eq

def box12313_3_gram4 : Tree 12 := .close 21 0x61a4a14261302130a120321042963286a086829560822130321085b964b992b682b63286829521303210
private theorem box12313_3_gram4_checked : box12313_3_gram4.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box12313_3_gram4_run (by decide +kernel)

private def box12313_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram3_right.bind (run row12313Orientation.signs 1 0xb895))).map Grid.toRows)
private def box12313_3_gram5_run0 : Option (Grid 12) := box12313_3_gram5_run0Rows.map Grid.ofRows
private theorem box12313_3_gram5_run0_eq : (box12313_3_gram3_right.bind (run row12313Orientation.signs 1 0xb895)) = box12313_3_gram5_run0 := by decide +kernel

private theorem box12313_3_gram5_run : box12313_3_gram3_right.bind (run row12313Orientation.signs 1 0xb895) = box12313_3_gram5_run0 :=
  box12313_3_gram5_run0_eq

def box12313_3_gram5 : Tree 12 := .close 1 0xb895
private theorem box12313_3_gram5_checked : box12313_3_gram5.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box12313_3_gram5_run (by decide +kernel)

def box12313_3_gram3 : Tree 12 := .split 14 0x92b6b682a0766082603221303286829563b7a7b692b6b682829585b9 9 11 (-49361986119166) box12313_3_gram4 box12313_3_gram5
private theorem box12313_3_gram3_checked : box12313_3_gram3.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box12313_3_gram3_run box12313_3_gram3_left_eq box12313_3_gram3_right_eq box12313_3_gram4_checked box12313_3_gram5_checked

def box12313_3_gram1 : Tree 12 := .split 6 0x926564ba65b885b682b6b386 9 11 (-81895707081689) box12313_3_gram2 box12313_3_gram3
private theorem box12313_3_gram1_checked : box12313_3_gram1.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box12313_3_gram1_run box12313_3_gram1_left_eq box12313_3_gram1_right_eq box12313_3_gram2_checked box12313_3_gram3_checked

private theorem box12313_3_gram6_run : box12313_3_gram0_right.bind (run row12313Orientation.signs 0 0x0) = box12313_3_gram0_right :=
  run_from_zero row12313Orientation.signs 0 box12313_3_gram0_right

private def box12313_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_3_gram0_right 0 0 9 11 (-111046945961444) false).map Grid.toRows)
private def box12313_3_gram6_left : Option (Grid 12) := box12313_3_gram6_leftRows.map Grid.ofRows
private theorem box12313_3_gram6_left_eq : splitChild? row12313Orientation.signs box12313_3_gram0_right 0 0 9 11 (-111046945961444) false = box12313_3_gram6_left := by decide +kernel

private def box12313_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_3_gram0_right 0 0 9 11 (-111046945961444) true).map Grid.toRows)
private def box12313_3_gram6_right : Option (Grid 12) := box12313_3_gram6_rightRows.map Grid.ofRows
private theorem box12313_3_gram6_right_eq : splitChild? row12313Orientation.signs box12313_3_gram0_right 0 0 9 11 (-111046945961444) true = box12313_3_gram6_right := by decide +kernel

private def box12313_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram6_left.bind (run row12313Orientation.signs 3 0xb398b39792b5))).map Grid.toRows)
private def box12313_3_gram7_run0 : Option (Grid 12) := box12313_3_gram7_run0Rows.map Grid.ofRows
private theorem box12313_3_gram7_run0_eq : (box12313_3_gram6_left.bind (run row12313Orientation.signs 3 0xb398b39792b5)) = box12313_3_gram7_run0 := by decide +kernel

private theorem box12313_3_gram7_run : box12313_3_gram6_left.bind (run row12313Orientation.signs 3 0xb398b39792b5) = box12313_3_gram7_run0 :=
  box12313_3_gram7_run0_eq

private def box12313_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_3_gram7_run0 0 0 6 11 (-63937605559043) false).map Grid.toRows)
private def box12313_3_gram7_left : Option (Grid 12) := box12313_3_gram7_leftRows.map Grid.ofRows
private theorem box12313_3_gram7_left_eq : splitChild? row12313Orientation.signs box12313_3_gram7_run0 0 0 6 11 (-63937605559043) false = box12313_3_gram7_left := by decide +kernel

private def box12313_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_3_gram7_run0 0 0 6 11 (-63937605559043) true).map Grid.toRows)
private def box12313_3_gram7_right : Option (Grid 12) := box12313_3_gram7_rightRows.map Grid.ofRows
private theorem box12313_3_gram7_right_eq : splitChild? row12313Orientation.signs box12313_3_gram7_run0 0 0 6 11 (-63937605559043) true = box12313_3_gram7_right := by decide +kernel

private def box12313_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram7_left.bind (run row12313Orientation.signs 32 0xb195b19451949174514291302130321074b990b8b095b0549083b073b1a25042403121304310321032a993b84397b1547054b962b0529052a1425142504240312130321032a943b7b497a39774a64296b295213074b964b993b8a3b7a9b6a7b692b6b986))).map Grid.toRows)
private def box12313_3_gram8_run0 : Option (Grid 12) := box12313_3_gram8_run0Rows.map Grid.ofRows
private theorem box12313_3_gram8_run0_eq : (box12313_3_gram7_left.bind (run row12313Orientation.signs 32 0xb195b19451949174514291302130321074b990b8b095b0549083b073b1a25042403121304310321032a993b84397b1547054b962b0529052a1425142504240312130321032a943b7b497a39774a64296b295213074b964b993b8a3b7a9b6a7b692b6b986)) = box12313_3_gram8_run0 := by decide +kernel

private def box12313_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram8_run0.bind (run row12313Orientation.signs 18 0xb195b19451949174514291302130321074b990b8b095b0549083b073b1a2504240312130))).map Grid.toRows)
private def box12313_3_gram8_run32 : Option (Grid 12) := box12313_3_gram8_run32Rows.map Grid.ofRows
private theorem box12313_3_gram8_run32_eq : (box12313_3_gram8_run0.bind (run row12313Orientation.signs 18 0xb195b19451949174514291302130321074b990b8b095b0549083b073b1a2504240312130)) = box12313_3_gram8_run32 := by decide +kernel

private theorem box12313_3_gram8_run : box12313_3_gram7_left.bind (run row12313Orientation.signs 50 0xb195b19451949174514291302130321074b990b8b095b0549083b073b1a25042403121304310321032a993b84397b1547054b962b0529052a1425142504240312130321032a943b7b497a39774a64296b295213074b964b993b8a3b7a9b6a7b692b6b986) = box12313_3_gram8_run32 :=
  run_from_eq row12313Orientation.signs 32 18 0xb195b19451949174514291302130321074b990b8b095b0549083b073b1a25042403121304310321032a993b84397b1547054b962b0529052a1425142504240312130321032a943b7b497a39774a64296b295213074b964b993b8a3b7a9b6a7b692b6b986 box12313_3_gram8_run0_eq (box12313_3_gram8_run32_eq)

def box12313_3_gram8 : Tree 12 := .close 50 0xb195b19451949174514291302130321074b990b8b095b0549083b073b1a25042403121304310321032a993b84397b1547054b962b0529052a1425142504240312130321032a943b7b497a39774a64296b295213074b964b993b8a3b7a9b6a7b692b6b986
private theorem box12313_3_gram8_checked : box12313_3_gram8.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box12313_3_gram8_run (by decide +kernel)

private def box12313_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram7_right.bind (run row12313Orientation.signs 13 0x312032a8a3b7a7b682b682b5b29592a393b8a9b7a3b7b6a7a7b6))).map Grid.toRows)
private def box12313_3_gram9_run0 : Option (Grid 12) := box12313_3_gram9_run0Rows.map Grid.ofRows
private theorem box12313_3_gram9_run0_eq : (box12313_3_gram7_right.bind (run row12313Orientation.signs 13 0x312032a8a3b7a7b682b682b5b29592a393b8a9b7a3b7b6a7a7b6)) = box12313_3_gram9_run0 := by decide +kernel

private theorem box12313_3_gram9_run : box12313_3_gram7_right.bind (run row12313Orientation.signs 13 0x312032a8a3b7a7b682b682b5b29592a393b8a9b7a3b7b6a7a7b6) = box12313_3_gram9_run0 :=
  box12313_3_gram9_run0_eq

def box12313_3_gram9 : Tree 12 := .close 13 0x312032a8a3b7a7b682b682b5b29592a393b8a9b7a3b7b6a7a7b6
private theorem box12313_3_gram9_checked : box12313_3_gram9.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box12313_3_gram9_run (by decide +kernel)

def box12313_3_gram7 : Tree 12 := .split 3 0xb398b39792b5 6 11 (-63937605559043) box12313_3_gram8 box12313_3_gram9
private theorem box12313_3_gram7_checked : box12313_3_gram7.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box12313_3_gram7_run box12313_3_gram7_left_eq box12313_3_gram7_right_eq box12313_3_gram8_checked box12313_3_gram9_checked

private theorem box12313_3_gram10_run : box12313_3_gram6_right.bind (run row12313Orientation.signs 0 0x0) = box12313_3_gram6_right :=
  run_from_zero row12313Orientation.signs 0 box12313_3_gram6_right

private def box12313_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_3_gram6_right 0 0 6 11 (-63937605559043) false).map Grid.toRows)
private def box12313_3_gram10_left : Option (Grid 12) := box12313_3_gram10_leftRows.map Grid.ofRows
private theorem box12313_3_gram10_left_eq : splitChild? row12313Orientation.signs box12313_3_gram6_right 0 0 6 11 (-63937605559043) false = box12313_3_gram10_left := by decide +kernel

private def box12313_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_3_gram6_right 0 0 6 11 (-63937605559043) true).map Grid.toRows)
private def box12313_3_gram10_right : Option (Grid 12) := box12313_3_gram10_rightRows.map Grid.ofRows
private theorem box12313_3_gram10_right_eq : splitChild? row12313Orientation.signs box12313_3_gram6_right 0 0 6 11 (-63937605559043) true = box12313_3_gram10_right := by decide +kernel

private def box12313_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram10_left.bind (run row12313Orientation.signs 2 0xa7b6b386))).map Grid.toRows)
private def box12313_3_gram11_run0 : Option (Grid 12) := box12313_3_gram11_run0Rows.map Grid.ofRows
private theorem box12313_3_gram11_run0_eq : (box12313_3_gram10_left.bind (run row12313Orientation.signs 2 0xa7b6b386)) = box12313_3_gram11_run0 := by decide +kernel

private theorem box12313_3_gram11_run : box12313_3_gram10_left.bind (run row12313Orientation.signs 2 0xa7b6b386) = box12313_3_gram11_run0 :=
  box12313_3_gram11_run0_eq

private def box12313_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_3_gram11_run0 0 0 9 11 (-63937605559043) false).map Grid.toRows)
private def box12313_3_gram11_left : Option (Grid 12) := box12313_3_gram11_leftRows.map Grid.ofRows
private theorem box12313_3_gram11_left_eq : splitChild? row12313Orientation.signs box12313_3_gram11_run0 0 0 9 11 (-63937605559043) false = box12313_3_gram11_left := by decide +kernel

private def box12313_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_3_gram11_run0 0 0 9 11 (-63937605559043) true).map Grid.toRows)
private def box12313_3_gram11_right : Option (Grid 12) := box12313_3_gram11_rightRows.map Grid.ofRows
private theorem box12313_3_gram11_right_eq : splitChild? row12313Orientation.signs box12313_3_gram11_run0 0 0 9 11 (-63937605559043) true = box12313_3_gram11_right := by decide +kernel

private theorem box12313_3_gram12_run : box12313_3_gram11_left.bind (run row12313Orientation.signs 0 0x0) = box12313_3_gram11_left :=
  run_from_zero row12313Orientation.signs 0 box12313_3_gram11_left

private def box12313_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_3_gram11_left 0 0 6 11 (-87492275760244) false).map Grid.toRows)
private def box12313_3_gram12_left : Option (Grid 12) := box12313_3_gram12_leftRows.map Grid.ofRows
private theorem box12313_3_gram12_left_eq : splitChild? row12313Orientation.signs box12313_3_gram11_left 0 0 6 11 (-87492275760244) false = box12313_3_gram12_left := by decide +kernel

private def box12313_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_3_gram11_left 0 0 6 11 (-87492275760244) true).map Grid.toRows)
private def box12313_3_gram12_right : Option (Grid 12) := box12313_3_gram12_rightRows.map Grid.ofRows
private theorem box12313_3_gram12_right_eq : splitChild? row12313Orientation.signs box12313_3_gram11_left 0 0 6 11 (-87492275760244) true = box12313_3_gram12_right := by decide +kernel

private def box12313_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram12_left.bind (run row12313Orientation.signs 5 0x87a6a7b692b682b6b386))).map Grid.toRows)
private def box12313_3_gram13_run0 : Option (Grid 12) := box12313_3_gram13_run0Rows.map Grid.ofRows
private theorem box12313_3_gram13_run0_eq : (box12313_3_gram12_left.bind (run row12313Orientation.signs 5 0x87a6a7b692b682b6b386)) = box12313_3_gram13_run0 := by decide +kernel

private theorem box12313_3_gram13_run : box12313_3_gram12_left.bind (run row12313Orientation.signs 5 0x87a6a7b692b682b6b386) = box12313_3_gram13_run0 :=
  box12313_3_gram13_run0_eq

private def box12313_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_3_gram13_run0 0 0 9 11 (-87492275760244) false).map Grid.toRows)
private def box12313_3_gram13_left : Option (Grid 12) := box12313_3_gram13_leftRows.map Grid.ofRows
private theorem box12313_3_gram13_left_eq : splitChild? row12313Orientation.signs box12313_3_gram13_run0 0 0 9 11 (-87492275760244) false = box12313_3_gram13_left := by decide +kernel

private def box12313_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_3_gram13_run0 0 0 9 11 (-87492275760244) true).map Grid.toRows)
private def box12313_3_gram13_right : Option (Grid 12) := box12313_3_gram13_rightRows.map Grid.ofRows
private theorem box12313_3_gram13_right_eq : splitChild? row12313Orientation.signs box12313_3_gram13_run0 0 0 9 11 (-87492275760244) true = box12313_3_gram13_right := by decide +kernel

private def box12313_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram13_left.bind (run row12313Orientation.signs 32 0xb176b1957195b19461945194917491b2b1a2a182a1425142745121303210514221303210a276b154b18381a2a1425142213032b872b6b4a674a64296b2958295729585b974b964b992b6))).map Grid.toRows)
private def box12313_3_gram14_run0 : Option (Grid 12) := box12313_3_gram14_run0Rows.map Grid.ofRows
private theorem box12313_3_gram14_run0_eq : (box12313_3_gram13_left.bind (run row12313Orientation.signs 32 0xb176b1957195b19461945194917491b2b1a2a182a1425142745121303210514221303210a276b154b18381a2a1425142213032b872b6b4a674a64296b2958295729585b974b964b992b6)) = box12313_3_gram14_run0 := by decide +kernel

private def box12313_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram14_run0.bind (run row12313Orientation.signs 5 0xb176b1957195b1946194))).map Grid.toRows)
private def box12313_3_gram14_run32 : Option (Grid 12) := box12313_3_gram14_run32Rows.map Grid.ofRows
private theorem box12313_3_gram14_run32_eq : (box12313_3_gram14_run0.bind (run row12313Orientation.signs 5 0xb176b1957195b1946194)) = box12313_3_gram14_run32 := by decide +kernel

private theorem box12313_3_gram14_run : box12313_3_gram13_left.bind (run row12313Orientation.signs 37 0xb176b1957195b19461945194917491b2b1a2a182a1425142745121303210514221303210a276b154b18381a2a1425142213032b872b6b4a674a64296b2958295729585b974b964b992b6) = box12313_3_gram14_run32 :=
  run_from_eq row12313Orientation.signs 32 5 0xb176b1957195b19461945194917491b2b1a2a182a1425142745121303210514221303210a276b154b18381a2a1425142213032b872b6b4a674a64296b2958295729585b974b964b992b6 box12313_3_gram14_run0_eq (box12313_3_gram14_run32_eq)

def box12313_3_gram14 : Tree 12 := .close 37 0xb176b1957195b19461945194917491b2b1a2a182a1425142745121303210514221303210a276b154b18381a2a1425142213032b872b6b4a674a64296b2958295729585b974b964b992b6
private theorem box12313_3_gram14_checked : box12313_3_gram14.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box12313_3_gram14_run (by decide +kernel)

private def box12313_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram13_right.bind (run row12313Orientation.signs 12 0x40314310403143104031437553b874a64296829585b964b9))).map Grid.toRows)
private def box12313_3_gram15_run0 : Option (Grid 12) := box12313_3_gram15_run0Rows.map Grid.ofRows
private theorem box12313_3_gram15_run0_eq : (box12313_3_gram13_right.bind (run row12313Orientation.signs 12 0x40314310403143104031437553b874a64296829585b964b9)) = box12313_3_gram15_run0 := by decide +kernel

private theorem box12313_3_gram15_run : box12313_3_gram13_right.bind (run row12313Orientation.signs 12 0x40314310403143104031437553b874a64296829585b964b9) = box12313_3_gram15_run0 :=
  box12313_3_gram15_run0_eq

private def box12313_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_3_gram15_run0 0 0 9 11 (-75714940659644) false).map Grid.toRows)
private def box12313_3_gram15_left : Option (Grid 12) := box12313_3_gram15_leftRows.map Grid.ofRows
private theorem box12313_3_gram15_left_eq : splitChild? row12313Orientation.signs box12313_3_gram15_run0 0 0 9 11 (-75714940659644) false = box12313_3_gram15_left := by decide +kernel

private def box12313_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_3_gram15_run0 0 0 9 11 (-75714940659644) true).map Grid.toRows)
private def box12313_3_gram15_right : Option (Grid 12) := box12313_3_gram15_rightRows.map Grid.ofRows
private theorem box12313_3_gram15_right_eq : splitChild? row12313Orientation.signs box12313_3_gram15_run0 0 0 9 11 (-75714940659644) true = box12313_3_gram15_right := by decide +kernel

private def box12313_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram15_left.bind (run row12313Orientation.signs 19 0x40a6a0866082a042a04140314310a197429682954031431086b985b964b9a9b7a9b697b692b6))).map Grid.toRows)
private def box12313_3_gram16_run0 : Option (Grid 12) := box12313_3_gram16_run0Rows.map Grid.ofRows
private theorem box12313_3_gram16_run0_eq : (box12313_3_gram15_left.bind (run row12313Orientation.signs 19 0x40a6a0866082a042a04140314310a197429682954031431086b985b964b9a9b7a9b697b692b6)) = box12313_3_gram16_run0 := by decide +kernel

private theorem box12313_3_gram16_run : box12313_3_gram15_left.bind (run row12313Orientation.signs 19 0x40a6a0866082a042a04140314310a197429682954031431086b985b964b9a9b7a9b697b692b6) = box12313_3_gram16_run0 :=
  box12313_3_gram16_run0_eq

def box12313_3_gram16 : Tree 12 := .close 19 0x40a6a0866082a042a04140314310a197429682954031431086b985b964b9a9b7a9b697b692b6
private theorem box12313_3_gram16_checked : box12313_3_gram16.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box12313_3_gram16_run (by decide +kernel)

private def box12313_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram15_right.bind (run row12313Orientation.signs 22 0x708380a2a04242a0a2404296a086a076829570546082a04250424031431087b986b985b964b997b640314310))).map Grid.toRows)
private def box12313_3_gram17_run0 : Option (Grid 12) := box12313_3_gram17_run0Rows.map Grid.ofRows
private theorem box12313_3_gram17_run0_eq : (box12313_3_gram15_right.bind (run row12313Orientation.signs 22 0x708380a2a04242a0a2404296a086a076829570546082a04250424031431087b986b985b964b997b640314310)) = box12313_3_gram17_run0 := by decide +kernel

private theorem box12313_3_gram17_run : box12313_3_gram15_right.bind (run row12313Orientation.signs 22 0x708380a2a04242a0a2404296a086a076829570546082a04250424031431087b986b985b964b997b640314310) = box12313_3_gram17_run0 :=
  box12313_3_gram17_run0_eq

def box12313_3_gram17 : Tree 12 := .close 22 0x708380a2a04242a0a2404296a086a076829570546082a04250424031431087b986b985b964b997b640314310
private theorem box12313_3_gram17_checked : box12313_3_gram17.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box12313_3_gram17_run (by decide +kernel)

def box12313_3_gram15 : Tree 12 := .split 12 0x40314310403143104031437553b874a64296829585b964b9 9 11 (-75714940659644) box12313_3_gram16 box12313_3_gram17
private theorem box12313_3_gram15_checked : box12313_3_gram15.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box12313_3_gram15_run box12313_3_gram15_left_eq box12313_3_gram15_right_eq box12313_3_gram16_checked box12313_3_gram17_checked

def box12313_3_gram13 : Tree 12 := .split 5 0x87a6a7b692b682b6b386 9 11 (-87492275760244) box12313_3_gram14 box12313_3_gram15
private theorem box12313_3_gram13_checked : box12313_3_gram13.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box12313_3_gram13_run box12313_3_gram13_left_eq box12313_3_gram13_right_eq box12313_3_gram14_checked box12313_3_gram15_checked

private def box12313_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram12_right.bind (run row12313Orientation.signs 2 0xa7b692b6))).map Grid.toRows)
private def box12313_3_gram18_run0 : Option (Grid 12) := box12313_3_gram18_run0Rows.map Grid.ofRows
private theorem box12313_3_gram18_run0_eq : (box12313_3_gram12_right.bind (run row12313Orientation.signs 2 0xa7b692b6)) = box12313_3_gram18_run0 := by decide +kernel

private theorem box12313_3_gram18_run : box12313_3_gram12_right.bind (run row12313Orientation.signs 2 0xa7b692b6) = box12313_3_gram18_run0 :=
  box12313_3_gram18_run0_eq

private def box12313_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_3_gram18_run0 0 0 9 11 (-87492275760244) false).map Grid.toRows)
private def box12313_3_gram18_left : Option (Grid 12) := box12313_3_gram18_leftRows.map Grid.ofRows
private theorem box12313_3_gram18_left_eq : splitChild? row12313Orientation.signs box12313_3_gram18_run0 0 0 9 11 (-87492275760244) false = box12313_3_gram18_left := by decide +kernel

private def box12313_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_3_gram18_run0 0 0 9 11 (-87492275760244) true).map Grid.toRows)
private def box12313_3_gram18_right : Option (Grid 12) := box12313_3_gram18_rightRows.map Grid.ofRows
private theorem box12313_3_gram18_right_eq : splitChild? row12313Orientation.signs box12313_3_gram18_run0 0 0 9 11 (-87492275760244) true = box12313_3_gram18_right := by decide +kernel

private def box12313_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram18_left.bind (run row12313Orientation.signs 32 0x31a2a382a372a142826172614251a24132608160613021306320a1205120631032a8508661a46082a1425142a32142a02130a120321060a8a082a142a0412130321082a3a1822130321082a321303210213072ba32a84296b295829585b965b964b9a3b7b39792b6))).map Grid.toRows)
private def box12313_3_gram19_run0 : Option (Grid 12) := box12313_3_gram19_run0Rows.map Grid.ofRows
private theorem box12313_3_gram19_run0_eq : (box12313_3_gram18_left.bind (run row12313Orientation.signs 32 0x31a2a382a372a142826172614251a24132608160613021306320a1205120631032a8508661a46082a1425142a32142a02130a120321060a8a082a142a0412130321082a3a1822130321082a321303210213072ba32a84296b295829585b965b964b9a3b7b39792b6)) = box12313_3_gram19_run0 := by decide +kernel

private def box12313_3_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram19_run0.bind (run row12313Orientation.signs 20 0x31a2a382a372a142826172614251a24132608160613021306320a1205120631032a8508661a46082))).map Grid.toRows)
private def box12313_3_gram19_run32 : Option (Grid 12) := box12313_3_gram19_run32Rows.map Grid.ofRows
private theorem box12313_3_gram19_run32_eq : (box12313_3_gram19_run0.bind (run row12313Orientation.signs 20 0x31a2a382a372a142826172614251a24132608160613021306320a1205120631032a8508661a46082)) = box12313_3_gram19_run32 := by decide +kernel

private theorem box12313_3_gram19_run : box12313_3_gram18_left.bind (run row12313Orientation.signs 52 0x31a2a382a372a142826172614251a24132608160613021306320a1205120631032a8508661a46082a1425142a32142a02130a120321060a8a082a142a0412130321082a3a1822130321082a321303210213072ba32a84296b295829585b965b964b9a3b7b39792b6) = box12313_3_gram19_run32 :=
  run_from_eq row12313Orientation.signs 32 20 0x31a2a382a372a142826172614251a24132608160613021306320a1205120631032a8508661a46082a1425142a32142a02130a120321060a8a082a142a0412130321082a3a1822130321082a321303210213072ba32a84296b295829585b965b964b9a3b7b39792b6 box12313_3_gram19_run0_eq (box12313_3_gram19_run32_eq)

def box12313_3_gram19 : Tree 12 := .close 52 0x31a2a382a372a142826172614251a24132608160613021306320a1205120631032a8508661a46082a1425142a32142a02130a120321060a8a082a142a0412130321082a3a1822130321082a321303210213072ba32a84296b295829585b965b964b9a3b7b39792b6
private theorem box12313_3_gram19_checked : box12313_3_gram19.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box12313_3_gram19_run (by decide +kernel)

private def box12313_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram18_right.bind (run row12313Orientation.signs 6 0x65b8829586b985b9a9b797b6))).map Grid.toRows)
private def box12313_3_gram20_run0 : Option (Grid 12) := box12313_3_gram20_run0Rows.map Grid.ofRows
private theorem box12313_3_gram20_run0_eq : (box12313_3_gram18_right.bind (run row12313Orientation.signs 6 0x65b8829586b985b9a9b797b6)) = box12313_3_gram20_run0 := by decide +kernel

private theorem box12313_3_gram20_run : box12313_3_gram18_right.bind (run row12313Orientation.signs 6 0x65b8829586b985b9a9b797b6) = box12313_3_gram20_run0 :=
  box12313_3_gram20_run0_eq

private def box12313_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_3_gram20_run0 0 0 6 11 (-75714940659644) false).map Grid.toRows)
private def box12313_3_gram20_left : Option (Grid 12) := box12313_3_gram20_leftRows.map Grid.ofRows
private theorem box12313_3_gram20_left_eq : splitChild? row12313Orientation.signs box12313_3_gram20_run0 0 0 6 11 (-75714940659644) false = box12313_3_gram20_left := by decide +kernel

private def box12313_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_3_gram20_run0 0 0 6 11 (-75714940659644) true).map Grid.toRows)
private def box12313_3_gram20_right : Option (Grid 12) := box12313_3_gram20_rightRows.map Grid.ofRows
private theorem box12313_3_gram20_right_eq : splitChild? row12313Orientation.signs box12313_3_gram20_run0 0 0 6 11 (-75714940659644) true = box12313_3_gram20_right := by decide +kernel

private def box12313_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram20_left.bind (run row12313Orientation.signs 32 0x217672956195917591a461a451746152514292712130321074a932a851b7b197a197a8b697a674a6429642a58295b1a491a4213086b965b964b964a932a8a3b7a597a197a9b6a8b6a7b697b692b672b6b386))).map Grid.toRows)
private def box12313_3_gram21_run0 : Option (Grid 12) := box12313_3_gram21_run0Rows.map Grid.ofRows
private theorem box12313_3_gram21_run0_eq : (box12313_3_gram20_left.bind (run row12313Orientation.signs 32 0x217672956195917591a461a451746152514292712130321074a932a851b7b197a197a8b697a674a6429642a58295b1a491a4213086b965b964b964a932a8a3b7a597a197a9b6a8b6a7b697b692b672b6b386)) = box12313_3_gram21_run0 := by decide +kernel

private def box12313_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram21_run0.bind (run row12313Orientation.signs 9 0x217672956195917591a461a4517461525142))).map Grid.toRows)
private def box12313_3_gram21_run32 : Option (Grid 12) := box12313_3_gram21_run32Rows.map Grid.ofRows
private theorem box12313_3_gram21_run32_eq : (box12313_3_gram21_run0.bind (run row12313Orientation.signs 9 0x217672956195917591a461a4517461525142)) = box12313_3_gram21_run32 := by decide +kernel

private theorem box12313_3_gram21_run : box12313_3_gram20_left.bind (run row12313Orientation.signs 41 0x217672956195917591a461a451746152514292712130321074a932a851b7b197a197a8b697a674a6429642a58295b1a491a4213086b965b964b964a932a8a3b7a597a197a9b6a8b6a7b697b692b672b6b386) = box12313_3_gram21_run32 :=
  run_from_eq row12313Orientation.signs 32 9 0x217672956195917591a461a451746152514292712130321074a932a851b7b197a197a8b697a674a6429642a58295b1a491a4213086b965b964b964a932a8a3b7a597a197a9b6a8b6a7b697b692b672b6b386 box12313_3_gram21_run0_eq (box12313_3_gram21_run32_eq)

def box12313_3_gram21 : Tree 12 := .close 41 0x217672956195917591a461a451746152514292712130321074a932a851b7b197a197a8b697a674a6429642a58295b1a491a4213086b965b964b964a932a8a3b7a597a197a9b6a8b6a7b697b692b672b6b386
private theorem box12313_3_gram21_checked : box12313_3_gram21.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box12313_3_gram21_run (by decide +kernel)

private def box12313_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram20_right.bind (run row12313Orientation.signs 25 0x54212130321032a8519791a451a45142a19797a6a596429642a58295926591a4213065b964a932a8a3b7a597a9b6a7b692b6))).map Grid.toRows)
private def box12313_3_gram22_run0 : Option (Grid 12) := box12313_3_gram22_run0Rows.map Grid.ofRows
private theorem box12313_3_gram22_run0_eq : (box12313_3_gram20_right.bind (run row12313Orientation.signs 25 0x54212130321032a8519791a451a45142a19797a6a596429642a58295926591a4213065b964a932a8a3b7a597a9b6a7b692b6)) = box12313_3_gram22_run0 := by decide +kernel

private theorem box12313_3_gram22_run : box12313_3_gram20_right.bind (run row12313Orientation.signs 25 0x54212130321032a8519791a451a45142a19797a6a596429642a58295926591a4213065b964a932a8a3b7a597a9b6a7b692b6) = box12313_3_gram22_run0 :=
  box12313_3_gram22_run0_eq

def box12313_3_gram22 : Tree 12 := .close 25 0x54212130321032a8519791a451a45142a19797a6a596429642a58295926591a4213065b964a932a8a3b7a597a9b6a7b692b6
private theorem box12313_3_gram22_checked : box12313_3_gram22.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box12313_3_gram22_run (by decide +kernel)

def box12313_3_gram20 : Tree 12 := .split 6 0x65b8829586b985b9a9b797b6 6 11 (-75714940659644) box12313_3_gram21 box12313_3_gram22
private theorem box12313_3_gram20_checked : box12313_3_gram20.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box12313_3_gram20_run box12313_3_gram20_left_eq box12313_3_gram20_right_eq box12313_3_gram21_checked box12313_3_gram22_checked

def box12313_3_gram18 : Tree 12 := .split 2 0xa7b692b6 9 11 (-87492275760244) box12313_3_gram19 box12313_3_gram20
private theorem box12313_3_gram18_checked : box12313_3_gram18.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box12313_3_gram18_run box12313_3_gram18_left_eq box12313_3_gram18_right_eq box12313_3_gram19_checked box12313_3_gram20_checked

def box12313_3_gram12 : Tree 12 := .split 0 0x0 6 11 (-87492275760244) box12313_3_gram13 box12313_3_gram18
private theorem box12313_3_gram12_checked : box12313_3_gram12.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box12313_3_gram12_run box12313_3_gram12_left_eq box12313_3_gram12_right_eq box12313_3_gram13_checked box12313_3_gram18_checked

private def box12313_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram11_right.bind (run row12313Orientation.signs 32 0x10b9b09891b7b197b096b195b185917590a4917451747183745381a240a29052a1425142a0425042403142a021304310321087b974a64296a286b9854375926591a44031648032602130a1205120431074a6a0865086437584a2b0a26082403142a064803260431086b985b965b984b953b8b387a9b674a64296a286a086a0768295b985437592656082403187b986b985b965b964b965b853b8b38774a68295b9854375926587b986b985b965b964b965b853b8b38774a6b98587b986b985b964b9b98585b98795b98585b9a9b7))).map Grid.toRows)
private def box12313_3_gram23_run0 : Option (Grid 12) := box12313_3_gram23_run0Rows.map Grid.ofRows
private theorem box12313_3_gram23_run0_eq : (box12313_3_gram11_right.bind (run row12313Orientation.signs 32 0x10b9b09891b7b197b096b195b185917590a4917451747183745381a240a29052a1425142a0425042403142a021304310321087b974a64296a286b9854375926591a44031648032602130a1205120431074a6a0865086437584a2b0a26082403142a064803260431086b985b965b984b953b8b387a9b674a64296a286a086a0768295b985437592656082403187b986b985b965b964b965b853b8b38774a68295b9854375926587b986b985b965b964b965b853b8b38774a6b98587b986b985b964b9b98585b98795b98585b9a9b7)) = box12313_3_gram23_run0 := by decide +kernel

private def box12313_3_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram23_run0.bind (run row12313Orientation.signs 32 0x10b9b09891b7b197b096b195b185917590a4917451747183745381a240a29052a1425142a0425042403142a021304310321087b974a64296a286b9854375926591a44031648032602130a1205120431074a6a0865086437584a2b0a26082403142a064803260431086b985b965b984b953b8b387a9b674a64296a286a086a0768295b985437592656082403187b9))).map Grid.toRows)
private def box12313_3_gram23_run32 : Option (Grid 12) := box12313_3_gram23_run32Rows.map Grid.ofRows
private theorem box12313_3_gram23_run32_eq : (box12313_3_gram23_run0.bind (run row12313Orientation.signs 32 0x10b9b09891b7b197b096b195b185917590a4917451747183745381a240a29052a1425142a0425042403142a021304310321087b974a64296a286b9854375926591a44031648032602130a1205120431074a6a0865086437584a2b0a26082403142a064803260431086b985b965b984b953b8b387a9b674a64296a286a086a0768295b985437592656082403187b9)) = box12313_3_gram23_run32 := by decide +kernel

private def box12313_3_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram23_run32.bind (run row12313Orientation.signs 32 0x10b9b09891b7b197b096b195b185917590a4917451747183745381a240a29052a1425142a0425042403142a021304310321087b974a64296a286b9854375926591a44031648032602130a1205120))).map Grid.toRows)
private def box12313_3_gram23_run64 : Option (Grid 12) := box12313_3_gram23_run64Rows.map Grid.ofRows
private theorem box12313_3_gram23_run64_eq : (box12313_3_gram23_run32.bind (run row12313Orientation.signs 32 0x10b9b09891b7b197b096b195b185917590a4917451747183745381a240a29052a1425142a0425042403142a021304310321087b974a64296a286b9854375926591a44031648032602130a1205120)) = box12313_3_gram23_run64 := by decide +kernel

private def box12313_3_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram23_run64.bind (run row12313Orientation.signs 7 0x10b9b09891b7b197b096b195b185))).map Grid.toRows)
private def box12313_3_gram23_run96 : Option (Grid 12) := box12313_3_gram23_run96Rows.map Grid.ofRows
private theorem box12313_3_gram23_run96_eq : (box12313_3_gram23_run64.bind (run row12313Orientation.signs 7 0x10b9b09891b7b197b096b195b185)) = box12313_3_gram23_run96 := by decide +kernel

private theorem box12313_3_gram23_run : box12313_3_gram11_right.bind (run row12313Orientation.signs 103 0x10b9b09891b7b197b096b195b185917590a4917451747183745381a240a29052a1425142a0425042403142a021304310321087b974a64296a286b9854375926591a44031648032602130a1205120431074a6a0865086437584a2b0a26082403142a064803260431086b985b965b984b953b8b387a9b674a64296a286a086a0768295b985437592656082403187b986b985b965b964b965b853b8b38774a68295b9854375926587b986b985b965b964b965b853b8b38774a6b98587b986b985b964b9b98585b98795b98585b9a9b7) = box12313_3_gram23_run96 :=
  run_from_eq row12313Orientation.signs 32 71 0x10b9b09891b7b197b096b195b185917590a4917451747183745381a240a29052a1425142a0425042403142a021304310321087b974a64296a286b9854375926591a44031648032602130a1205120431074a6a0865086437584a2b0a26082403142a064803260431086b985b965b984b953b8b387a9b674a64296a286a086a0768295b985437592656082403187b986b985b965b964b965b853b8b38774a68295b9854375926587b986b985b965b964b965b853b8b38774a6b98587b986b985b964b9b98585b98795b98585b9a9b7 box12313_3_gram23_run0_eq (run_from_eq row12313Orientation.signs 32 39 0x10b9b09891b7b197b096b195b185917590a4917451747183745381a240a29052a1425142a0425042403142a021304310321087b974a64296a286b9854375926591a44031648032602130a1205120431074a6a0865086437584a2b0a26082403142a064803260431086b985b965b984b953b8b387a9b674a64296a286a086a0768295b985437592656082403187b9 box12313_3_gram23_run32_eq (run_from_eq row12313Orientation.signs 32 7 0x10b9b09891b7b197b096b195b185917590a4917451747183745381a240a29052a1425142a0425042403142a021304310321087b974a64296a286b9854375926591a44031648032602130a1205120 box12313_3_gram23_run64_eq (box12313_3_gram23_run96_eq)))

def box12313_3_gram23 : Tree 12 := .close 103 0x10b9b09891b7b197b096b195b185917590a4917451747183745381a240a29052a1425142a0425042403142a021304310321087b974a64296a286b9854375926591a44031648032602130a1205120431074a6a0865086437584a2b0a26082403142a064803260431086b985b965b984b953b8b387a9b674a64296a286a086a0768295b985437592656082403187b986b985b965b964b965b853b8b38774a68295b9854375926587b986b985b965b964b965b853b8b38774a6b98587b986b985b964b9b98585b98795b98585b9a9b7
private theorem box12313_3_gram23_checked : box12313_3_gram23.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box12313_3_gram23_run (by decide +kernel)

def box12313_3_gram11 : Tree 12 := .split 2 0xa7b6b386 9 11 (-63937605559043) box12313_3_gram12 box12313_3_gram23
private theorem box12313_3_gram11_checked : box12313_3_gram11.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box12313_3_gram11_run box12313_3_gram11_left_eq box12313_3_gram11_right_eq box12313_3_gram12_checked box12313_3_gram23_checked

private def box12313_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram10_right.bind (run row12313Orientation.signs 9 0xb6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6))).map Grid.toRows)
private def box12313_3_gram24_run0 : Option (Grid 12) := box12313_3_gram24_run0Rows.map Grid.ofRows
private theorem box12313_3_gram24_run0_eq : (box12313_3_gram10_right.bind (run row12313Orientation.signs 9 0xb6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6)) = box12313_3_gram24_run0 := by decide +kernel

private theorem box12313_3_gram24_run : box12313_3_gram10_right.bind (run row12313Orientation.signs 9 0xb6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6) = box12313_3_gram24_run0 :=
  box12313_3_gram24_run0_eq

private def box12313_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_3_gram24_run0 0 0 9 11 (-63937605559043) false).map Grid.toRows)
private def box12313_3_gram24_left : Option (Grid 12) := box12313_3_gram24_leftRows.map Grid.ofRows
private theorem box12313_3_gram24_left_eq : splitChild? row12313Orientation.signs box12313_3_gram24_run0 0 0 9 11 (-63937605559043) false = box12313_3_gram24_left := by decide +kernel

private def box12313_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_3_gram24_run0 0 0 9 11 (-63937605559043) true).map Grid.toRows)
private def box12313_3_gram24_right : Option (Grid 12) := box12313_3_gram24_rightRows.map Grid.ofRows
private theorem box12313_3_gram24_right_eq : splitChild? row12313Orientation.signs box12313_3_gram24_run0 0 0 9 11 (-63937605559043) true = box12313_3_gram24_right := by decide +kernel

private def box12313_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram24_left.bind (run row12313Orientation.signs 32 0x219792b672b697a6b286b2958295729591a482a3927121303210a19791a4213032a8a3b7a197a9b6b386829585b9a9b763b7b6a7b387a7b697b687b692b672b6))).map Grid.toRows)
private def box12313_3_gram25_run0 : Option (Grid 12) := box12313_3_gram25_run0Rows.map Grid.ofRows
private theorem box12313_3_gram25_run0_eq : (box12313_3_gram24_left.bind (run row12313Orientation.signs 32 0x219792b672b697a6b286b2958295729591a482a3927121303210a19791a4213032a8a3b7a197a9b6b386829585b9a9b763b7b6a7b387a7b697b687b692b672b6)) = box12313_3_gram25_run0 := by decide +kernel

private theorem box12313_3_gram25_run : box12313_3_gram24_left.bind (run row12313Orientation.signs 32 0x219792b672b697a6b286b2958295729591a482a3927121303210a19791a4213032a8a3b7a197a9b6b386829585b9a9b763b7b6a7b387a7b697b687b692b672b6) = box12313_3_gram25_run0 :=
  box12313_3_gram25_run0_eq

def box12313_3_gram25 : Tree 12 := .close 32 0x219792b672b697a6b286b2958295729591a482a3927121303210a19791a4213032a8a3b7a197a9b6b386829585b9a9b763b7b6a7b387a7b697b687b692b672b6
private theorem box12313_3_gram25_checked : box12313_3_gram25.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box12313_3_gram25_run (by decide +kernel)

private def box12313_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_3_gram24_right.bind (run row12313Orientation.signs 23 0x2197926591a4213065b965b832a8a3b7a197b387a9b697b687b68295b98591a485b9a9b797b672b6b38692b5b2a5))).map Grid.toRows)
private def box12313_3_gram26_run0 : Option (Grid 12) := box12313_3_gram26_run0Rows.map Grid.ofRows
private theorem box12313_3_gram26_run0_eq : (box12313_3_gram24_right.bind (run row12313Orientation.signs 23 0x2197926591a4213065b965b832a8a3b7a197b387a9b697b687b68295b98591a485b9a9b797b672b6b38692b5b2a5)) = box12313_3_gram26_run0 := by decide +kernel

private theorem box12313_3_gram26_run : box12313_3_gram24_right.bind (run row12313Orientation.signs 23 0x2197926591a4213065b965b832a8a3b7a197b387a9b697b687b68295b98591a485b9a9b797b672b6b38692b5b2a5) = box12313_3_gram26_run0 :=
  box12313_3_gram26_run0_eq

def box12313_3_gram26 : Tree 12 := .close 23 0x2197926591a4213065b965b832a8a3b7a197b387a9b697b687b68295b98591a485b9a9b797b672b6b38692b5b2a5
private theorem box12313_3_gram26_checked : box12313_3_gram26.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box12313_3_gram26_run (by decide +kernel)

def box12313_3_gram24 : Tree 12 := .split 9 0xb6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6 9 11 (-63937605559043) box12313_3_gram25 box12313_3_gram26
private theorem box12313_3_gram24_checked : box12313_3_gram24.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box12313_3_gram24_run box12313_3_gram24_left_eq box12313_3_gram24_right_eq box12313_3_gram25_checked box12313_3_gram26_checked

def box12313_3_gram10 : Tree 12 := .split 0 0x0 6 11 (-63937605559043) box12313_3_gram11 box12313_3_gram24
private theorem box12313_3_gram10_checked : box12313_3_gram10.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box12313_3_gram10_run box12313_3_gram10_left_eq box12313_3_gram10_right_eq box12313_3_gram11_checked box12313_3_gram24_checked

def box12313_3_gram6 : Tree 12 := .split 0 0x0 9 11 (-111046945961444) box12313_3_gram7 box12313_3_gram10
private theorem box12313_3_gram6_checked : box12313_3_gram6.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box12313_3_gram6_run box12313_3_gram6_left_eq box12313_3_gram6_right_eq box12313_3_gram7_checked box12313_3_gram10_checked

def box12313_3_gram0 : Tree 12 := .split 6 0x321021303210213040315120 6 11 (-111046945961444) box12313_3_gram1 box12313_3_gram6
private theorem box12313_3_gram0_checked : box12313_3_gram0.checkToFrom row12313Orientation.signs (fun _ => false) box12313_3_start = true :=
  Tree.checkToFrom_split_eq box12313_3_gram0_run box12313_3_gram0_left_eq box12313_3_gram0_right_eq box12313_3_gram1_checked box12313_3_gram6_checked

def box12313_3 : CoherenceTree 12 := .box box12313_3_gram0

theorem box12313_3_checked : box12313_3.withAngles row12313Pattern row12313Orientation.signs row12313Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12313Pattern) (s := row12313Orientation.signs) (cuts := row12313Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box12313_3_gram0)
    box12313_3_start_eq box12313_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
