module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27084 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27084_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27084Pattern row27084Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27084_13_start : Option (Grid 12) := box27084_13_startRows.map Grid.ofRows
private theorem box27084_13_start_eq : (some (angleStart row27084Pattern row27084Cuts (208590549928640, 208959985835573))) = box27084_13_start := by decide +kernel

private def box27084_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_13_start.bind (run row27084Orientation.signs 20 0xa253b982829121503210a5b3b25350212150b4a864a8b3a84297a0436152b0526052849190415021))).map Grid.toRows)
private def box27084_13_gram0_run0 : Option (Grid 12) := box27084_13_gram0_run0Rows.map Grid.ofRows
private theorem box27084_13_gram0_run0_eq : (box27084_13_start.bind (run row27084Orientation.signs 20 0xa253b982829121503210a5b3b25350212150b4a864a8b3a84297a0436152b0526052849190415021)) = box27084_13_gram0_run0 := by decide +kernel

private theorem box27084_13_gram0_run : box27084_13_start.bind (run row27084Orientation.signs 20 0xa253b982829121503210a5b3b25350212150b4a864a8b3a84297a0436152b0526052849190415021) = box27084_13_gram0_run0 :=
  box27084_13_gram0_run0_eq

private def box27084_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_13_gram0_run0 0 0 0 6 (123811161351083) false).map Grid.toRows)
private def box27084_13_gram0_left : Option (Grid 12) := box27084_13_gram0_leftRows.map Grid.ofRows
private theorem box27084_13_gram0_left_eq : splitChild? row27084Orientation.signs box27084_13_gram0_run0 0 0 0 6 (123811161351083) false = box27084_13_gram0_left := by decide +kernel

private def box27084_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_13_gram0_run0 0 0 0 6 (123811161351083) true).map Grid.toRows)
private def box27084_13_gram0_right : Option (Grid 12) := box27084_13_gram0_rightRows.map Grid.ofRows
private theorem box27084_13_gram0_right_eq : splitChild? row27084Orientation.signs box27084_13_gram0_run0 0 0 0 6 (123811161351083) true = box27084_13_gram0_right := by decide +kernel

private def box27084_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_13_gram0_left.bind (run row27084Orientation.signs 2 0xb0a3a062))).map Grid.toRows)
private def box27084_13_gram1_run0 : Option (Grid 12) := box27084_13_gram1_run0Rows.map Grid.ofRows
private theorem box27084_13_gram1_run0_eq : (box27084_13_gram0_left.bind (run row27084Orientation.signs 2 0xb0a3a062)) = box27084_13_gram1_run0 := by decide +kernel

private theorem box27084_13_gram1_run : box27084_13_gram0_left.bind (run row27084Orientation.signs 2 0xb0a3a062) = box27084_13_gram1_run0 :=
  box27084_13_gram1_run0_eq

private def box27084_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_13_gram1_run0 0 0 4 6 (-131144320349063) false).map Grid.toRows)
private def box27084_13_gram1_left : Option (Grid 12) := box27084_13_gram1_leftRows.map Grid.ofRows
private theorem box27084_13_gram1_left_eq : splitChild? row27084Orientation.signs box27084_13_gram1_run0 0 0 4 6 (-131144320349063) false = box27084_13_gram1_left := by decide +kernel

private def box27084_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_13_gram1_run0 0 0 4 6 (-131144320349063) true).map Grid.toRows)
private def box27084_13_gram1_right : Option (Grid 12) := box27084_13_gram1_rightRows.map Grid.ofRows
private theorem box27084_13_gram1_right_eq : splitChild? row27084Orientation.signs box27084_13_gram1_run0 0 0 4 6 (-131144320349063) true = box27084_13_gram1_right := by decide +kernel

private def box27084_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_13_gram1_left.bind (run row27084Orientation.signs 32 0xa09890b680b6b096a0b46094b943b04390428691b4a04290a9406140b43090b642a6b496b096b0a46094a253b043b982a06282918621932164902190321090b6b4966094b0a3a253b043b982a06282912190321090b6b4966094b9828291219090b6b043b496))).map Grid.toRows)
private def box27084_13_gram2_run0 : Option (Grid 12) := box27084_13_gram2_run0Rows.map Grid.ofRows
private theorem box27084_13_gram2_run0_eq : (box27084_13_gram1_left.bind (run row27084Orientation.signs 32 0xa09890b680b6b096a0b46094b943b04390428691b4a04290a9406140b43090b642a6b496b096b0a46094a253b043b982a06282918621932164902190321090b6b4966094b0a3a253b043b982a06282912190321090b6b4966094b9828291219090b6b043b496)) = box27084_13_gram2_run0 := by decide +kernel

private def box27084_13_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_13_gram2_run0.bind (run row27084Orientation.signs 19 0xa09890b680b6b096a0b46094b943b04390428691b4a04290a9406140b43090b642a6b496b096))).map Grid.toRows)
private def box27084_13_gram2_run32 : Option (Grid 12) := box27084_13_gram2_run32Rows.map Grid.ofRows
private theorem box27084_13_gram2_run32_eq : (box27084_13_gram2_run0.bind (run row27084Orientation.signs 19 0xa09890b680b6b096a0b46094b943b04390428691b4a04290a9406140b43090b642a6b496b096)) = box27084_13_gram2_run32 := by decide +kernel

private theorem box27084_13_gram2_run : box27084_13_gram1_left.bind (run row27084Orientation.signs 51 0xa09890b680b6b096a0b46094b943b04390428691b4a04290a9406140b43090b642a6b496b096b0a46094a253b043b982a06282918621932164902190321090b6b4966094b0a3a253b043b982a06282912190321090b6b4966094b9828291219090b6b043b496) = box27084_13_gram2_run32 :=
  run_from_eq row27084Orientation.signs 32 19 0xa09890b680b6b096a0b46094b943b04390428691b4a04290a9406140b43090b642a6b496b096b0a46094a253b043b982a06282918621932164902190321090b6b4966094b0a3a253b043b982a06282912190321090b6b4966094b9828291219090b6b043b496 box27084_13_gram2_run0_eq (box27084_13_gram2_run32_eq)

def box27084_13_gram2 : Tree 12 := .close 51 0xa09890b680b6b096a0b46094b943b04390428691b4a04290a9406140b43090b642a6b496b096b0a46094a253b043b982a06282918621932164902190321090b6b4966094b0a3a253b043b982a06282912190321090b6b4966094b9828291219090b6b043b496
private theorem box27084_13_gram2_checked : box27084_13_gram2.checkToFrom row27084Orientation.signs (fun _ => false) box27084_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box27084_13_gram2_run (by decide +kernel)

private def box27084_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_13_gram1_right.bind (run row27084Orientation.signs 11 0xa09690a4a094a964649090b6b043b9a8b49690a4a964))).map Grid.toRows)
private def box27084_13_gram3_run0 : Option (Grid 12) := box27084_13_gram3_run0Rows.map Grid.ofRows
private theorem box27084_13_gram3_run0_eq : (box27084_13_gram1_right.bind (run row27084Orientation.signs 11 0xa09690a4a094a964649090b6b043b9a8b49690a4a964)) = box27084_13_gram3_run0 := by decide +kernel

private theorem box27084_13_gram3_run : box27084_13_gram1_right.bind (run row27084Orientation.signs 11 0xa09690a4a094a964649090b6b043b9a8b49690a4a964) = box27084_13_gram3_run0 :=
  box27084_13_gram3_run0_eq

def box27084_13_gram3 : Tree 12 := .close 11 0xa09690a4a094a964649090b6b043b9a8b49690a4a964
private theorem box27084_13_gram3_checked : box27084_13_gram3.checkToFrom row27084Orientation.signs (fun _ => false) box27084_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box27084_13_gram3_run (by decide +kernel)

def box27084_13_gram1 : Tree 12 := .split 2 0xb0a3a062 4 6 (-131144320349063) box27084_13_gram2 box27084_13_gram3
private theorem box27084_13_gram1_checked : box27084_13_gram1.checkToFrom row27084Orientation.signs (fun _ => false) box27084_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27084_13_gram1_run box27084_13_gram1_left_eq box27084_13_gram1_right_eq box27084_13_gram2_checked box27084_13_gram3_checked

private def box27084_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_13_gram0_right.bind (run row27084Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27084_13_gram4_run0 : Option (Grid 12) := box27084_13_gram4_run0Rows.map Grid.ofRows
private theorem box27084_13_gram4_run0_eq : (box27084_13_gram0_right.bind (run row27084Orientation.signs 1 0x6120)) = box27084_13_gram4_run0 := by decide +kernel

private theorem box27084_13_gram4_run : box27084_13_gram0_right.bind (run row27084Orientation.signs 1 0x6120) = box27084_13_gram4_run0 :=
  box27084_13_gram4_run0_eq

private def box27084_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_13_gram4_run0 0 0 4 6 (-131144320349063) false).map Grid.toRows)
private def box27084_13_gram4_left : Option (Grid 12) := box27084_13_gram4_leftRows.map Grid.ofRows
private theorem box27084_13_gram4_left_eq : splitChild? row27084Orientation.signs box27084_13_gram4_run0 0 0 4 6 (-131144320349063) false = box27084_13_gram4_left := by decide +kernel

private def box27084_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_13_gram4_run0 0 0 4 6 (-131144320349063) true).map Grid.toRows)
private def box27084_13_gram4_right : Option (Grid 12) := box27084_13_gram4_rightRows.map Grid.ofRows
private theorem box27084_13_gram4_right_eq : splitChild? row27084Orientation.signs box27084_13_gram4_run0 0 0 4 6 (-131144320349063) true = box27084_13_gram4_right := by decide +kernel

private def box27084_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_13_gram4_left.bind (run row27084Orientation.signs 2 0xb043b496))).map Grid.toRows)
private def box27084_13_gram5_run0 : Option (Grid 12) := box27084_13_gram5_run0Rows.map Grid.ofRows
private theorem box27084_13_gram5_run0_eq : (box27084_13_gram4_left.bind (run row27084Orientation.signs 2 0xb043b496)) = box27084_13_gram5_run0 := by decide +kernel

private theorem box27084_13_gram5_run : box27084_13_gram4_left.bind (run row27084Orientation.signs 2 0xb043b496) = box27084_13_gram5_run0 :=
  box27084_13_gram5_run0_eq

private def box27084_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_13_gram5_run0 0 0 0 6 (166385573593328) false).map Grid.toRows)
private def box27084_13_gram5_left : Option (Grid 12) := box27084_13_gram5_leftRows.map Grid.ofRows
private theorem box27084_13_gram5_left_eq : splitChild? row27084Orientation.signs box27084_13_gram5_run0 0 0 0 6 (166385573593328) false = box27084_13_gram5_left := by decide +kernel

private def box27084_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_13_gram5_run0 0 0 0 6 (166385573593328) true).map Grid.toRows)
private def box27084_13_gram5_right : Option (Grid 12) := box27084_13_gram5_rightRows.map Grid.ofRows
private theorem box27084_13_gram5_right_eq : splitChild? row27084Orientation.signs box27084_13_gram5_run0 0 0 0 6 (166385573593328) true = box27084_13_gram5_right := by decide +kernel

private def box27084_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_13_gram5_left.bind (run row27084Orientation.signs 32 0x8043849090ba80baa9b8a0b4b0a4b943b043a062b4a0a290ba40a9409340b43090b6a0b4b0a4b0439043a0629321a2902190a940321090b6b496b986869186a0219090b6b0a480a3a0626140))).map Grid.toRows)
private def box27084_13_gram6_run0 : Option (Grid 12) := box27084_13_gram6_run0Rows.map Grid.ofRows
private theorem box27084_13_gram6_run0_eq : (box27084_13_gram5_left.bind (run row27084Orientation.signs 32 0x8043849090ba80baa9b8a0b4b0a4b943b043a062b4a0a290ba40a9409340b43090b6a0b4b0a4b0439043a0629321a2902190a940321090b6b496b986869186a0219090b6b0a480a3a0626140)) = box27084_13_gram6_run0 := by decide +kernel

private def box27084_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_13_gram6_run0.bind (run row27084Orientation.signs 6 0x8043849090ba80baa9b8a0b4))).map Grid.toRows)
private def box27084_13_gram6_run32 : Option (Grid 12) := box27084_13_gram6_run32Rows.map Grid.ofRows
private theorem box27084_13_gram6_run32_eq : (box27084_13_gram6_run0.bind (run row27084Orientation.signs 6 0x8043849090ba80baa9b8a0b4)) = box27084_13_gram6_run32 := by decide +kernel

private theorem box27084_13_gram6_run : box27084_13_gram5_left.bind (run row27084Orientation.signs 38 0x8043849090ba80baa9b8a0b4b0a4b943b043a062b4a0a290ba40a9409340b43090b6a0b4b0a4b0439043a0629321a2902190a940321090b6b496b986869186a0219090b6b0a480a3a0626140) = box27084_13_gram6_run32 :=
  run_from_eq row27084Orientation.signs 32 6 0x8043849090ba80baa9b8a0b4b0a4b943b043a062b4a0a290ba40a9409340b43090b6a0b4b0a4b0439043a0629321a2902190a940321090b6b496b986869186a0219090b6b0a480a3a0626140 box27084_13_gram6_run0_eq (box27084_13_gram6_run32_eq)

def box27084_13_gram6 : Tree 12 := .close 38 0x8043849090ba80baa9b8a0b4b0a4b943b043a062b4a0a290ba40a9409340b43090b6a0b4b0a4b0439043a0629321a2902190a940321090b6b496b986869186a0219090b6b0a480a3a0626140
private theorem box27084_13_gram6_checked : box27084_13_gram6.checkToFrom row27084Orientation.signs (fun _ => false) box27084_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box27084_13_gram6_run (by decide +kernel)

private def box27084_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_13_gram5_right.bind (run row27084Orientation.signs 4 0x4231216061406120))).map Grid.toRows)
private def box27084_13_gram7_run0 : Option (Grid 12) := box27084_13_gram7_run0Rows.map Grid.ofRows
private theorem box27084_13_gram7_run0_eq : (box27084_13_gram5_right.bind (run row27084Orientation.signs 4 0x4231216061406120)) = box27084_13_gram7_run0 := by decide +kernel

private theorem box27084_13_gram7_run : box27084_13_gram5_right.bind (run row27084Orientation.signs 4 0x4231216061406120) = box27084_13_gram7_run0 :=
  box27084_13_gram7_run0_eq

private def box27084_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_13_gram7_run0 0 0 4 6 (-167722432534893) false).map Grid.toRows)
private def box27084_13_gram7_left : Option (Grid 12) := box27084_13_gram7_leftRows.map Grid.ofRows
private theorem box27084_13_gram7_left_eq : splitChild? row27084Orientation.signs box27084_13_gram7_run0 0 0 4 6 (-167722432534893) false = box27084_13_gram7_left := by decide +kernel

private def box27084_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_13_gram7_run0 0 0 4 6 (-167722432534893) true).map Grid.toRows)
private def box27084_13_gram7_right : Option (Grid 12) := box27084_13_gram7_rightRows.map Grid.ofRows
private theorem box27084_13_gram7_right_eq : splitChild? row27084Orientation.signs box27084_13_gram7_run0 0 0 4 6 (-167722432534893) true = box27084_13_gram7_right := by decide +kernel

private def box27084_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_13_gram7_left.bind (run row27084Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27084_13_gram8_run0 : Option (Grid 12) := box27084_13_gram8_run0Rows.map Grid.ofRows
private theorem box27084_13_gram8_run0_eq : (box27084_13_gram7_left.bind (run row27084Orientation.signs 1 0x6041)) = box27084_13_gram8_run0 := by decide +kernel

private theorem box27084_13_gram8_run : box27084_13_gram7_left.bind (run row27084Orientation.signs 1 0x6041) = box27084_13_gram8_run0 :=
  box27084_13_gram8_run0_eq

def box27084_13_gram8 : Tree 12 := .close 1 0x6041
private theorem box27084_13_gram8_checked : box27084_13_gram8.checkToFrom row27084Orientation.signs (fun _ => false) box27084_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box27084_13_gram8_run (by decide +kernel)

private def box27084_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_13_gram7_right.bind (run row27084Orientation.signs 7 0x32404230321032414231214042a6))).map Grid.toRows)
private def box27084_13_gram9_run0 : Option (Grid 12) := box27084_13_gram9_run0Rows.map Grid.ofRows
private theorem box27084_13_gram9_run0_eq : (box27084_13_gram7_right.bind (run row27084Orientation.signs 7 0x32404230321032414231214042a6)) = box27084_13_gram9_run0 := by decide +kernel

private theorem box27084_13_gram9_run : box27084_13_gram7_right.bind (run row27084Orientation.signs 7 0x32404230321032414231214042a6) = box27084_13_gram9_run0 :=
  box27084_13_gram9_run0_eq

def box27084_13_gram9 : Tree 12 := .close 7 0x32404230321032414231214042a6
private theorem box27084_13_gram9_checked : box27084_13_gram9.checkToFrom row27084Orientation.signs (fun _ => false) box27084_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box27084_13_gram9_run (by decide +kernel)

def box27084_13_gram7 : Tree 12 := .split 4 0x4231216061406120 4 6 (-167722432534893) box27084_13_gram8 box27084_13_gram9
private theorem box27084_13_gram7_checked : box27084_13_gram7.checkToFrom row27084Orientation.signs (fun _ => false) box27084_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box27084_13_gram7_run box27084_13_gram7_left_eq box27084_13_gram7_right_eq box27084_13_gram8_checked box27084_13_gram9_checked

def box27084_13_gram5 : Tree 12 := .split 2 0xb043b496 0 6 (166385573593328) box27084_13_gram6 box27084_13_gram7
private theorem box27084_13_gram5_checked : box27084_13_gram5.checkToFrom row27084Orientation.signs (fun _ => false) box27084_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box27084_13_gram5_run box27084_13_gram5_left_eq box27084_13_gram5_right_eq box27084_13_gram6_checked box27084_13_gram7_checked

private def box27084_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_13_gram4_right.bind (run row27084Orientation.signs 6 0xb043b4969043b9a893a8a964))).map Grid.toRows)
private def box27084_13_gram10_run0 : Option (Grid 12) := box27084_13_gram10_run0Rows.map Grid.ofRows
private theorem box27084_13_gram10_run0_eq : (box27084_13_gram4_right.bind (run row27084Orientation.signs 6 0xb043b4969043b9a893a8a964)) = box27084_13_gram10_run0 := by decide +kernel

private theorem box27084_13_gram10_run : box27084_13_gram4_right.bind (run row27084Orientation.signs 6 0xb043b4969043b9a893a8a964) = box27084_13_gram10_run0 :=
  box27084_13_gram10_run0_eq

private def box27084_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_13_gram10_run0 0 0 0 6 (166385573593328) false).map Grid.toRows)
private def box27084_13_gram10_left : Option (Grid 12) := box27084_13_gram10_leftRows.map Grid.ofRows
private theorem box27084_13_gram10_left_eq : splitChild? row27084Orientation.signs box27084_13_gram10_run0 0 0 0 6 (166385573593328) false = box27084_13_gram10_left := by decide +kernel

private def box27084_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_13_gram10_run0 0 0 0 6 (166385573593328) true).map Grid.toRows)
private def box27084_13_gram10_right : Option (Grid 12) := box27084_13_gram10_rightRows.map Grid.ofRows
private theorem box27084_13_gram10_right_eq : splitChild? row27084Orientation.signs box27084_13_gram10_run0 0 0 0 6 (166385573593328) true = box27084_13_gram10_right := by decide +kernel

private def box27084_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_13_gram10_left.bind (run row27084Orientation.signs 7 0xa94090b6b096a096b0a490a4a062))).map Grid.toRows)
private def box27084_13_gram11_run0 : Option (Grid 12) := box27084_13_gram11_run0Rows.map Grid.ofRows
private theorem box27084_13_gram11_run0_eq : (box27084_13_gram10_left.bind (run row27084Orientation.signs 7 0xa94090b6b096a096b0a490a4a062)) = box27084_13_gram11_run0 := by decide +kernel

private theorem box27084_13_gram11_run : box27084_13_gram10_left.bind (run row27084Orientation.signs 7 0xa94090b6b096a096b0a490a4a062) = box27084_13_gram11_run0 :=
  box27084_13_gram11_run0_eq

def box27084_13_gram11 : Tree 12 := .close 7 0xa94090b6b096a096b0a490a4a062
private theorem box27084_13_gram11_checked : box27084_13_gram11.checkToFrom row27084Orientation.signs (fun _ => false) box27084_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box27084_13_gram11_run (by decide +kernel)

private def box27084_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_13_gram10_right.bind (run row27084Orientation.signs 1 0xb062))).map Grid.toRows)
private def box27084_13_gram12_run0 : Option (Grid 12) := box27084_13_gram12_run0Rows.map Grid.ofRows
private theorem box27084_13_gram12_run0_eq : (box27084_13_gram10_right.bind (run row27084Orientation.signs 1 0xb062)) = box27084_13_gram12_run0 := by decide +kernel

private theorem box27084_13_gram12_run : box27084_13_gram10_right.bind (run row27084Orientation.signs 1 0xb062) = box27084_13_gram12_run0 :=
  box27084_13_gram12_run0_eq

private def box27084_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_13_gram12_run0 0 0 4 6 (-92236487605808) false).map Grid.toRows)
private def box27084_13_gram12_left : Option (Grid 12) := box27084_13_gram12_leftRows.map Grid.ofRows
private theorem box27084_13_gram12_left_eq : splitChild? row27084Orientation.signs box27084_13_gram12_run0 0 0 4 6 (-92236487605808) false = box27084_13_gram12_left := by decide +kernel

private def box27084_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_13_gram12_run0 0 0 4 6 (-92236487605808) true).map Grid.toRows)
private def box27084_13_gram12_right : Option (Grid 12) := box27084_13_gram12_rightRows.map Grid.ofRows
private theorem box27084_13_gram12_right_eq : splitChild? row27084Orientation.signs box27084_13_gram12_run0 0 0 4 6 (-92236487605808) true = box27084_13_gram12_right := by decide +kernel

private def box27084_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_13_gram12_left.bind (run row27084Orientation.signs 12 0xb24042a6a294b043b04242b042a6b496b986a96486a36340))).map Grid.toRows)
private def box27084_13_gram13_run0 : Option (Grid 12) := box27084_13_gram13_run0Rows.map Grid.ofRows
private theorem box27084_13_gram13_run0_eq : (box27084_13_gram12_left.bind (run row27084Orientation.signs 12 0xb24042a6a294b043b04242b042a6b496b986a96486a36340)) = box27084_13_gram13_run0 := by decide +kernel

private theorem box27084_13_gram13_run : box27084_13_gram12_left.bind (run row27084Orientation.signs 12 0xb24042a6a294b043b04242b042a6b496b986a96486a36340) = box27084_13_gram13_run0 :=
  box27084_13_gram13_run0_eq

def box27084_13_gram13 : Tree 12 := .close 12 0xb24042a6a294b043b04242b042a6b496b986a96486a36340
private theorem box27084_13_gram13_checked : box27084_13_gram13.checkToFrom row27084Orientation.signs (fun _ => false) box27084_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box27084_13_gram13_run (by decide +kernel)

private def box27084_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_13_gram12_right.bind (run row27084Orientation.signs 2 0xa097a964))).map Grid.toRows)
private def box27084_13_gram14_run0 : Option (Grid 12) := box27084_13_gram14_run0Rows.map Grid.ofRows
private theorem box27084_13_gram14_run0_eq : (box27084_13_gram12_right.bind (run row27084Orientation.signs 2 0xa097a964)) = box27084_13_gram14_run0 := by decide +kernel

private theorem box27084_13_gram14_run : box27084_13_gram12_right.bind (run row27084Orientation.signs 2 0xa097a964) = box27084_13_gram14_run0 :=
  box27084_13_gram14_run0_eq

def box27084_13_gram14 : Tree 12 := .close 2 0xa097a964
private theorem box27084_13_gram14_checked : box27084_13_gram14.checkToFrom row27084Orientation.signs (fun _ => false) box27084_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box27084_13_gram14_run (by decide +kernel)

def box27084_13_gram12 : Tree 12 := .split 1 0xb062 4 6 (-92236487605808) box27084_13_gram13 box27084_13_gram14
private theorem box27084_13_gram12_checked : box27084_13_gram12.checkToFrom row27084Orientation.signs (fun _ => false) box27084_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box27084_13_gram12_run box27084_13_gram12_left_eq box27084_13_gram12_right_eq box27084_13_gram13_checked box27084_13_gram14_checked

def box27084_13_gram10 : Tree 12 := .split 6 0xb043b4969043b9a893a8a964 0 6 (166385573593328) box27084_13_gram11 box27084_13_gram12
private theorem box27084_13_gram10_checked : box27084_13_gram10.checkToFrom row27084Orientation.signs (fun _ => false) box27084_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box27084_13_gram10_run box27084_13_gram10_left_eq box27084_13_gram10_right_eq box27084_13_gram11_checked box27084_13_gram12_checked

def box27084_13_gram4 : Tree 12 := .split 1 0x6120 4 6 (-131144320349063) box27084_13_gram5 box27084_13_gram10
private theorem box27084_13_gram4_checked : box27084_13_gram4.checkToFrom row27084Orientation.signs (fun _ => false) box27084_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27084_13_gram4_run box27084_13_gram4_left_eq box27084_13_gram4_right_eq box27084_13_gram5_checked box27084_13_gram10_checked

def box27084_13_gram0 : Tree 12 := .split 20 0xa253b982829121503210a5b3b25350212150b4a864a8b3a84297a0436152b0526052849190415021 0 6 (123811161351083) box27084_13_gram1 box27084_13_gram4
private theorem box27084_13_gram0_checked : box27084_13_gram0.checkToFrom row27084Orientation.signs (fun _ => false) box27084_13_start = true :=
  Tree.checkToFrom_split_eq box27084_13_gram0_run box27084_13_gram0_left_eq box27084_13_gram0_right_eq box27084_13_gram1_checked box27084_13_gram4_checked

def box27084_13 : CoherenceTree 12 := .box box27084_13_gram0

theorem box27084_13_checked : box27084_13.withAngles row27084Pattern row27084Orientation.signs row27084Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27084Pattern) (s := row27084Orientation.signs) (cuts := row27084Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27084_13_gram0)
    box27084_13_start_eq box27084_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
