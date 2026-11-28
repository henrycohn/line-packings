module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27084 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27084_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27084Pattern row27084Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27084_14_start : Option (Grid 12) := box27084_14_startRows.map Grid.ofRows
private theorem box27084_14_start_eq : (some (angleStart row27084Pattern row27084Cuts (208959985835573, 209329421742506))) = box27084_14_start := by decide +kernel

private def box27084_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_14_start.bind (run row27084Orientation.signs 19 0xa2533210a5b3b253b98282912150b4a864a8b3a84297a043b052605284918091904150212150))).map Grid.toRows)
private def box27084_14_gram0_run0 : Option (Grid 12) := box27084_14_gram0_run0Rows.map Grid.ofRows
private theorem box27084_14_gram0_run0_eq : (box27084_14_start.bind (run row27084Orientation.signs 19 0xa2533210a5b3b253b98282912150b4a864a8b3a84297a043b052605284918091904150212150)) = box27084_14_gram0_run0 := by decide +kernel

private theorem box27084_14_gram0_run : box27084_14_start.bind (run row27084Orientation.signs 19 0xa2533210a5b3b253b98282912150b4a864a8b3a84297a043b052605284918091904150212150) = box27084_14_gram0_run0 :=
  box27084_14_gram0_run0_eq

private def box27084_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_14_gram0_run0 0 0 0 6 (125248379162900) false).map Grid.toRows)
private def box27084_14_gram0_left : Option (Grid 12) := box27084_14_gram0_leftRows.map Grid.ofRows
private theorem box27084_14_gram0_left_eq : splitChild? row27084Orientation.signs box27084_14_gram0_run0 0 0 0 6 (125248379162900) false = box27084_14_gram0_left := by decide +kernel

private def box27084_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_14_gram0_run0 0 0 0 6 (125248379162900) true).map Grid.toRows)
private def box27084_14_gram0_right : Option (Grid 12) := box27084_14_gram0_rightRows.map Grid.ofRows
private theorem box27084_14_gram0_right_eq : splitChild? row27084Orientation.signs box27084_14_gram0_run0 0 0 0 6 (125248379162900) true = box27084_14_gram0_right := by decide +kernel

private def box27084_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_14_gram0_left.bind (run row27084Orientation.signs 2 0xb0a3a062))).map Grid.toRows)
private def box27084_14_gram1_run0 : Option (Grid 12) := box27084_14_gram1_run0Rows.map Grid.ofRows
private theorem box27084_14_gram1_run0_eq : (box27084_14_gram0_left.bind (run row27084Orientation.signs 2 0xb0a3a062)) = box27084_14_gram1_run0 := by decide +kernel

private theorem box27084_14_gram1_run : box27084_14_gram0_left.bind (run row27084Orientation.signs 2 0xb0a3a062) = box27084_14_gram1_run0 :=
  box27084_14_gram1_run0_eq

private def box27084_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_14_gram1_run0 0 0 4 6 (-132666234102801) false).map Grid.toRows)
private def box27084_14_gram1_left : Option (Grid 12) := box27084_14_gram1_leftRows.map Grid.ofRows
private theorem box27084_14_gram1_left_eq : splitChild? row27084Orientation.signs box27084_14_gram1_run0 0 0 4 6 (-132666234102801) false = box27084_14_gram1_left := by decide +kernel

private def box27084_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_14_gram1_run0 0 0 4 6 (-132666234102801) true).map Grid.toRows)
private def box27084_14_gram1_right : Option (Grid 12) := box27084_14_gram1_rightRows.map Grid.ofRows
private theorem box27084_14_gram1_right_eq : splitChild? row27084Orientation.signs box27084_14_gram1_run0 0 0 4 6 (-132666234102801) true = box27084_14_gram1_right := by decide +kernel

private def box27084_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_14_gram1_left.bind (run row27084Orientation.signs 32 0x80a4a0848043a0628490a29080ba90b6b0966094b9a3b043a062a94090b6b496b0a46094b043b982a0628291219090b6b4966094b0a3a253b043b982a06282912190321090b6b4966094b9828291219090b6b043b496))).map Grid.toRows)
private def box27084_14_gram2_run0 : Option (Grid 12) := box27084_14_gram2_run0Rows.map Grid.ofRows
private theorem box27084_14_gram2_run0_eq : (box27084_14_gram1_left.bind (run row27084Orientation.signs 32 0x80a4a0848043a0628490a29080ba90b6b0966094b9a3b043a062a94090b6b496b0a46094b043b982a0628291219090b6b4966094b0a3a253b043b982a06282912190321090b6b4966094b9828291219090b6b043b496)) = box27084_14_gram2_run0 := by decide +kernel

private def box27084_14_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_14_gram2_run0.bind (run row27084Orientation.signs 11 0x80a4a0848043a0628490a29080ba90b6b0966094b9a3))).map Grid.toRows)
private def box27084_14_gram2_run32 : Option (Grid 12) := box27084_14_gram2_run32Rows.map Grid.ofRows
private theorem box27084_14_gram2_run32_eq : (box27084_14_gram2_run0.bind (run row27084Orientation.signs 11 0x80a4a0848043a0628490a29080ba90b6b0966094b9a3)) = box27084_14_gram2_run32 := by decide +kernel

private theorem box27084_14_gram2_run : box27084_14_gram1_left.bind (run row27084Orientation.signs 43 0x80a4a0848043a0628490a29080ba90b6b0966094b9a3b043a062a94090b6b496b0a46094b043b982a0628291219090b6b4966094b0a3a253b043b982a06282912190321090b6b4966094b9828291219090b6b043b496) = box27084_14_gram2_run32 :=
  run_from_eq row27084Orientation.signs 32 11 0x80a4a0848043a0628490a29080ba90b6b0966094b9a3b043a062a94090b6b496b0a46094b043b982a0628291219090b6b4966094b0a3a253b043b982a06282912190321090b6b4966094b9828291219090b6b043b496 box27084_14_gram2_run0_eq (box27084_14_gram2_run32_eq)

def box27084_14_gram2 : Tree 12 := .close 43 0x80a4a0848043a0628490a29080ba90b6b0966094b9a3b043a062a94090b6b496b0a46094b043b982a0628291219090b6b4966094b0a3a253b043b982a06282912190321090b6b4966094b9828291219090b6b043b496
private theorem box27084_14_gram2_checked : box27084_14_gram2.checkToFrom row27084Orientation.signs (fun _ => false) box27084_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box27084_14_gram2_run (by decide +kernel)

private def box27084_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_14_gram1_right.bind (run row27084Orientation.signs 11 0xa09690a4a094a964649090b6b043b9a8b49690a4a964))).map Grid.toRows)
private def box27084_14_gram3_run0 : Option (Grid 12) := box27084_14_gram3_run0Rows.map Grid.ofRows
private theorem box27084_14_gram3_run0_eq : (box27084_14_gram1_right.bind (run row27084Orientation.signs 11 0xa09690a4a094a964649090b6b043b9a8b49690a4a964)) = box27084_14_gram3_run0 := by decide +kernel

private theorem box27084_14_gram3_run : box27084_14_gram1_right.bind (run row27084Orientation.signs 11 0xa09690a4a094a964649090b6b043b9a8b49690a4a964) = box27084_14_gram3_run0 :=
  box27084_14_gram3_run0_eq

def box27084_14_gram3 : Tree 12 := .close 11 0xa09690a4a094a964649090b6b043b9a8b49690a4a964
private theorem box27084_14_gram3_checked : box27084_14_gram3.checkToFrom row27084Orientation.signs (fun _ => false) box27084_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box27084_14_gram3_run (by decide +kernel)

def box27084_14_gram1 : Tree 12 := .split 2 0xb0a3a062 4 6 (-132666234102801) box27084_14_gram2 box27084_14_gram3
private theorem box27084_14_gram1_checked : box27084_14_gram1.checkToFrom row27084Orientation.signs (fun _ => false) box27084_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27084_14_gram1_run box27084_14_gram1_left_eq box27084_14_gram1_right_eq box27084_14_gram2_checked box27084_14_gram3_checked

private def box27084_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_14_gram0_right.bind (run row27084Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27084_14_gram4_run0 : Option (Grid 12) := box27084_14_gram4_run0Rows.map Grid.ofRows
private theorem box27084_14_gram4_run0_eq : (box27084_14_gram0_right.bind (run row27084Orientation.signs 1 0x6120)) = box27084_14_gram4_run0 := by decide +kernel

private theorem box27084_14_gram4_run : box27084_14_gram0_right.bind (run row27084Orientation.signs 1 0x6120) = box27084_14_gram4_run0 :=
  box27084_14_gram4_run0_eq

private def box27084_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_14_gram4_run0 0 0 4 6 (-132666234102801) false).map Grid.toRows)
private def box27084_14_gram4_left : Option (Grid 12) := box27084_14_gram4_leftRows.map Grid.ofRows
private theorem box27084_14_gram4_left_eq : splitChild? row27084Orientation.signs box27084_14_gram4_run0 0 0 4 6 (-132666234102801) false = box27084_14_gram4_left := by decide +kernel

private def box27084_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_14_gram4_run0 0 0 4 6 (-132666234102801) true).map Grid.toRows)
private def box27084_14_gram4_right : Option (Grid 12) := box27084_14_gram4_rightRows.map Grid.ofRows
private theorem box27084_14_gram4_right_eq : splitChild? row27084Orientation.signs box27084_14_gram4_run0 0 0 4 6 (-132666234102801) true = box27084_14_gram4_right := by decide +kernel

private def box27084_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_14_gram4_left.bind (run row27084Orientation.signs 2 0xb043b496))).map Grid.toRows)
private def box27084_14_gram5_run0 : Option (Grid 12) := box27084_14_gram5_run0Rows.map Grid.ofRows
private theorem box27084_14_gram5_run0_eq : (box27084_14_gram4_left.bind (run row27084Orientation.signs 2 0xb043b496)) = box27084_14_gram5_run0 := by decide +kernel

private theorem box27084_14_gram5_run : box27084_14_gram4_left.bind (run row27084Orientation.signs 2 0xb043b496) = box27084_14_gram5_run0 :=
  box27084_14_gram5_run0_eq

private def box27084_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_14_gram5_run0 0 0 0 6 (167288900452703) false).map Grid.toRows)
private def box27084_14_gram5_left : Option (Grid 12) := box27084_14_gram5_leftRows.map Grid.ofRows
private theorem box27084_14_gram5_left_eq : splitChild? row27084Orientation.signs box27084_14_gram5_run0 0 0 0 6 (167288900452703) false = box27084_14_gram5_left := by decide +kernel

private def box27084_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_14_gram5_run0 0 0 0 6 (167288900452703) true).map Grid.toRows)
private def box27084_14_gram5_right : Option (Grid 12) := box27084_14_gram5_rightRows.map Grid.ofRows
private theorem box27084_14_gram5_right_eq : splitChild? row27084Orientation.signs box27084_14_gram5_run0 0 0 0 6 (167288900452703) true = box27084_14_gram5_right := by decide +kernel

private def box27084_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_14_gram5_left.bind (run row27084Orientation.signs 32 0xb08484b3b4838043b4a0849090ba80bab3a9a9b8a0b4b0a4b943b043a062b4a0a290ba40a940b43093ba90b6a0b4b0a4b043a062a290a94090b6b496b986869186a0b0a380a3a0626140))).map Grid.toRows)
private def box27084_14_gram6_run0 : Option (Grid 12) := box27084_14_gram6_run0Rows.map Grid.ofRows
private theorem box27084_14_gram6_run0_eq : (box27084_14_gram5_left.bind (run row27084Orientation.signs 32 0xb08484b3b4838043b4a0849090ba80bab3a9a9b8a0b4b0a4b943b043a062b4a0a290ba40a940b43093ba90b6a0b4b0a4b043a062a290a94090b6b496b986869186a0b0a380a3a0626140)) = box27084_14_gram6_run0 := by decide +kernel

private def box27084_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_14_gram6_run0.bind (run row27084Orientation.signs 5 0xb08484b3b4838043b4a0))).map Grid.toRows)
private def box27084_14_gram6_run32 : Option (Grid 12) := box27084_14_gram6_run32Rows.map Grid.ofRows
private theorem box27084_14_gram6_run32_eq : (box27084_14_gram6_run0.bind (run row27084Orientation.signs 5 0xb08484b3b4838043b4a0)) = box27084_14_gram6_run32 := by decide +kernel

private theorem box27084_14_gram6_run : box27084_14_gram5_left.bind (run row27084Orientation.signs 37 0xb08484b3b4838043b4a0849090ba80bab3a9a9b8a0b4b0a4b943b043a062b4a0a290ba40a940b43093ba90b6a0b4b0a4b043a062a290a94090b6b496b986869186a0b0a380a3a0626140) = box27084_14_gram6_run32 :=
  run_from_eq row27084Orientation.signs 32 5 0xb08484b3b4838043b4a0849090ba80bab3a9a9b8a0b4b0a4b943b043a062b4a0a290ba40a940b43093ba90b6a0b4b0a4b043a062a290a94090b6b496b986869186a0b0a380a3a0626140 box27084_14_gram6_run0_eq (box27084_14_gram6_run32_eq)

def box27084_14_gram6 : Tree 12 := .close 37 0xb08484b3b4838043b4a0849090ba80bab3a9a9b8a0b4b0a4b943b043a062b4a0a290ba40a940b43093ba90b6a0b4b0a4b043a062a290a94090b6b496b986869186a0b0a380a3a0626140
private theorem box27084_14_gram6_checked : box27084_14_gram6.checkToFrom row27084Orientation.signs (fun _ => false) box27084_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box27084_14_gram6_run (by decide +kernel)

private def box27084_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_14_gram5_right.bind (run row27084Orientation.signs 9 0xb986869186a3b06242312160634061406120))).map Grid.toRows)
private def box27084_14_gram7_run0 : Option (Grid 12) := box27084_14_gram7_run0Rows.map Grid.ofRows
private theorem box27084_14_gram7_run0_eq : (box27084_14_gram5_right.bind (run row27084Orientation.signs 9 0xb986869186a3b06242312160634061406120)) = box27084_14_gram7_run0 := by decide +kernel

private theorem box27084_14_gram7_run : box27084_14_gram5_right.bind (run row27084Orientation.signs 9 0xb986869186a3b06242312160634061406120) = box27084_14_gram7_run0 :=
  box27084_14_gram7_run0_eq

private def box27084_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_14_gram7_run0 0 0 4 6 (-166818471882371) false).map Grid.toRows)
private def box27084_14_gram7_left : Option (Grid 12) := box27084_14_gram7_leftRows.map Grid.ofRows
private theorem box27084_14_gram7_left_eq : splitChild? row27084Orientation.signs box27084_14_gram7_run0 0 0 4 6 (-166818471882371) false = box27084_14_gram7_left := by decide +kernel

private def box27084_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_14_gram7_run0 0 0 4 6 (-166818471882371) true).map Grid.toRows)
private def box27084_14_gram7_right : Option (Grid 12) := box27084_14_gram7_rightRows.map Grid.ofRows
private theorem box27084_14_gram7_right_eq : splitChild? row27084Orientation.signs box27084_14_gram7_run0 0 0 4 6 (-166818471882371) true = box27084_14_gram7_right := by decide +kernel

private def box27084_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_14_gram7_left.bind (run row27084Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27084_14_gram8_run0 : Option (Grid 12) := box27084_14_gram8_run0Rows.map Grid.ofRows
private theorem box27084_14_gram8_run0_eq : (box27084_14_gram7_left.bind (run row27084Orientation.signs 1 0x6041)) = box27084_14_gram8_run0 := by decide +kernel

private theorem box27084_14_gram8_run : box27084_14_gram7_left.bind (run row27084Orientation.signs 1 0x6041) = box27084_14_gram8_run0 :=
  box27084_14_gram8_run0_eq

def box27084_14_gram8 : Tree 12 := .close 1 0x6041
private theorem box27084_14_gram8_checked : box27084_14_gram8.checkToFrom row27084Orientation.signs (fun _ => false) box27084_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box27084_14_gram8_run (by decide +kernel)

private def box27084_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_14_gram7_right.bind (run row27084Orientation.signs 13 0xb42042a6a2b4b043b042b26142312140b1a842a6b496a194a964))).map Grid.toRows)
private def box27084_14_gram9_run0 : Option (Grid 12) := box27084_14_gram9_run0Rows.map Grid.ofRows
private theorem box27084_14_gram9_run0_eq : (box27084_14_gram7_right.bind (run row27084Orientation.signs 13 0xb42042a6a2b4b043b042b26142312140b1a842a6b496a194a964)) = box27084_14_gram9_run0 := by decide +kernel

private theorem box27084_14_gram9_run : box27084_14_gram7_right.bind (run row27084Orientation.signs 13 0xb42042a6a2b4b043b042b26142312140b1a842a6b496a194a964) = box27084_14_gram9_run0 :=
  box27084_14_gram9_run0_eq

def box27084_14_gram9 : Tree 12 := .close 13 0xb42042a6a2b4b043b042b26142312140b1a842a6b496a194a964
private theorem box27084_14_gram9_checked : box27084_14_gram9.checkToFrom row27084Orientation.signs (fun _ => false) box27084_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box27084_14_gram9_run (by decide +kernel)

def box27084_14_gram7 : Tree 12 := .split 9 0xb986869186a3b06242312160634061406120 4 6 (-166818471882371) box27084_14_gram8 box27084_14_gram9
private theorem box27084_14_gram7_checked : box27084_14_gram7.checkToFrom row27084Orientation.signs (fun _ => false) box27084_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box27084_14_gram7_run box27084_14_gram7_left_eq box27084_14_gram7_right_eq box27084_14_gram8_checked box27084_14_gram9_checked

def box27084_14_gram5 : Tree 12 := .split 2 0xb043b496 0 6 (167288900452703) box27084_14_gram6 box27084_14_gram7
private theorem box27084_14_gram5_checked : box27084_14_gram5.checkToFrom row27084Orientation.signs (fun _ => false) box27084_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box27084_14_gram5_run box27084_14_gram5_left_eq box27084_14_gram5_right_eq box27084_14_gram6_checked box27084_14_gram7_checked

private def box27084_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_14_gram4_right.bind (run row27084Orientation.signs 4 0xb043b9a8b496a964))).map Grid.toRows)
private def box27084_14_gram10_run0 : Option (Grid 12) := box27084_14_gram10_run0Rows.map Grid.ofRows
private theorem box27084_14_gram10_run0_eq : (box27084_14_gram4_right.bind (run row27084Orientation.signs 4 0xb043b9a8b496a964)) = box27084_14_gram10_run0 := by decide +kernel

private theorem box27084_14_gram10_run : box27084_14_gram4_right.bind (run row27084Orientation.signs 4 0xb043b9a8b496a964) = box27084_14_gram10_run0 :=
  box27084_14_gram10_run0_eq

private def box27084_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_14_gram10_run0 0 0 0 6 (167288900452703) false).map Grid.toRows)
private def box27084_14_gram10_left : Option (Grid 12) := box27084_14_gram10_leftRows.map Grid.ofRows
private theorem box27084_14_gram10_left_eq : splitChild? row27084Orientation.signs box27084_14_gram10_run0 0 0 0 6 (167288900452703) false = box27084_14_gram10_left := by decide +kernel

private def box27084_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_14_gram10_run0 0 0 0 6 (167288900452703) true).map Grid.toRows)
private def box27084_14_gram10_right : Option (Grid 12) := box27084_14_gram10_rightRows.map Grid.ofRows
private theorem box27084_14_gram10_right_eq : splitChild? row27084Orientation.signs box27084_14_gram10_run0 0 0 0 6 (167288900452703) true = box27084_14_gram10_right := by decide +kernel

private def box27084_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_14_gram10_left.bind (run row27084Orientation.signs 7 0x60426490429090b690a4b0a3a062))).map Grid.toRows)
private def box27084_14_gram11_run0 : Option (Grid 12) := box27084_14_gram11_run0Rows.map Grid.ofRows
private theorem box27084_14_gram11_run0_eq : (box27084_14_gram10_left.bind (run row27084Orientation.signs 7 0x60426490429090b690a4b0a3a062)) = box27084_14_gram11_run0 := by decide +kernel

private theorem box27084_14_gram11_run : box27084_14_gram10_left.bind (run row27084Orientation.signs 7 0x60426490429090b690a4b0a3a062) = box27084_14_gram11_run0 :=
  box27084_14_gram11_run0_eq

def box27084_14_gram11 : Tree 12 := .close 7 0x60426490429090b690a4b0a3a062
private theorem box27084_14_gram11_checked : box27084_14_gram11.checkToFrom row27084Orientation.signs (fun _ => false) box27084_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box27084_14_gram11_run (by decide +kernel)

private def box27084_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_14_gram10_right.bind (run row27084Orientation.signs 1 0xb062))).map Grid.toRows)
private def box27084_14_gram12_run0 : Option (Grid 12) := box27084_14_gram12_run0Rows.map Grid.ofRows
private theorem box27084_14_gram12_run0_eq : (box27084_14_gram10_right.bind (run row27084Orientation.signs 1 0xb062)) = box27084_14_gram12_run0 := by decide +kernel

private theorem box27084_14_gram12_run : box27084_14_gram10_right.bind (run row27084Orientation.signs 1 0xb062) = box27084_14_gram12_run0 :=
  box27084_14_gram12_run0_eq

private def box27084_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_14_gram12_run0 0 0 4 6 (-94334640282949) false).map Grid.toRows)
private def box27084_14_gram12_left : Option (Grid 12) := box27084_14_gram12_leftRows.map Grid.ofRows
private theorem box27084_14_gram12_left_eq : splitChild? row27084Orientation.signs box27084_14_gram12_run0 0 0 4 6 (-94334640282949) false = box27084_14_gram12_left := by decide +kernel

private def box27084_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_14_gram12_run0 0 0 4 6 (-94334640282949) true).map Grid.toRows)
private def box27084_14_gram12_right : Option (Grid 12) := box27084_14_gram12_rightRows.map Grid.ofRows
private theorem box27084_14_gram12_right_eq : splitChild? row27084Orientation.signs box27084_14_gram12_run0 0 0 4 6 (-94334640282949) true = box27084_14_gram12_right := by decide +kernel

private def box27084_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_14_gram12_left.bind (run row27084Orientation.signs 12 0xb24042a6a294b043b04242b042a6b496b986a96486a36340))).map Grid.toRows)
private def box27084_14_gram13_run0 : Option (Grid 12) := box27084_14_gram13_run0Rows.map Grid.ofRows
private theorem box27084_14_gram13_run0_eq : (box27084_14_gram12_left.bind (run row27084Orientation.signs 12 0xb24042a6a294b043b04242b042a6b496b986a96486a36340)) = box27084_14_gram13_run0 := by decide +kernel

private theorem box27084_14_gram13_run : box27084_14_gram12_left.bind (run row27084Orientation.signs 12 0xb24042a6a294b043b04242b042a6b496b986a96486a36340) = box27084_14_gram13_run0 :=
  box27084_14_gram13_run0_eq

def box27084_14_gram13 : Tree 12 := .close 12 0xb24042a6a294b043b04242b042a6b496b986a96486a36340
private theorem box27084_14_gram13_checked : box27084_14_gram13.checkToFrom row27084Orientation.signs (fun _ => false) box27084_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box27084_14_gram13_run (by decide +kernel)

private def box27084_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_14_gram12_right.bind (run row27084Orientation.signs 2 0xa097a964))).map Grid.toRows)
private def box27084_14_gram14_run0 : Option (Grid 12) := box27084_14_gram14_run0Rows.map Grid.ofRows
private theorem box27084_14_gram14_run0_eq : (box27084_14_gram12_right.bind (run row27084Orientation.signs 2 0xa097a964)) = box27084_14_gram14_run0 := by decide +kernel

private theorem box27084_14_gram14_run : box27084_14_gram12_right.bind (run row27084Orientation.signs 2 0xa097a964) = box27084_14_gram14_run0 :=
  box27084_14_gram14_run0_eq

def box27084_14_gram14 : Tree 12 := .close 2 0xa097a964
private theorem box27084_14_gram14_checked : box27084_14_gram14.checkToFrom row27084Orientation.signs (fun _ => false) box27084_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box27084_14_gram14_run (by decide +kernel)

def box27084_14_gram12 : Tree 12 := .split 1 0xb062 4 6 (-94334640282949) box27084_14_gram13 box27084_14_gram14
private theorem box27084_14_gram12_checked : box27084_14_gram12.checkToFrom row27084Orientation.signs (fun _ => false) box27084_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box27084_14_gram12_run box27084_14_gram12_left_eq box27084_14_gram12_right_eq box27084_14_gram13_checked box27084_14_gram14_checked

def box27084_14_gram10 : Tree 12 := .split 4 0xb043b9a8b496a964 0 6 (167288900452703) box27084_14_gram11 box27084_14_gram12
private theorem box27084_14_gram10_checked : box27084_14_gram10.checkToFrom row27084Orientation.signs (fun _ => false) box27084_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box27084_14_gram10_run box27084_14_gram10_left_eq box27084_14_gram10_right_eq box27084_14_gram11_checked box27084_14_gram12_checked

def box27084_14_gram4 : Tree 12 := .split 1 0x6120 4 6 (-132666234102801) box27084_14_gram5 box27084_14_gram10
private theorem box27084_14_gram4_checked : box27084_14_gram4.checkToFrom row27084Orientation.signs (fun _ => false) box27084_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27084_14_gram4_run box27084_14_gram4_left_eq box27084_14_gram4_right_eq box27084_14_gram5_checked box27084_14_gram10_checked

def box27084_14_gram0 : Tree 12 := .split 19 0xa2533210a5b3b253b98282912150b4a864a8b3a84297a043b052605284918091904150212150 0 6 (125248379162900) box27084_14_gram1 box27084_14_gram4
private theorem box27084_14_gram0_checked : box27084_14_gram0.checkToFrom row27084Orientation.signs (fun _ => false) box27084_14_start = true :=
  Tree.checkToFrom_split_eq box27084_14_gram0_run box27084_14_gram0_left_eq box27084_14_gram0_right_eq box27084_14_gram1_checked box27084_14_gram4_checked

def box27084_14 : CoherenceTree 12 := .box box27084_14_gram0

theorem box27084_14_checked : box27084_14.withAngles row27084Pattern row27084Orientation.signs row27084Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27084Pattern) (s := row27084Orientation.signs) (cuts := row27084Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27084_14_gram0)
    box27084_14_start_eq box27084_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
