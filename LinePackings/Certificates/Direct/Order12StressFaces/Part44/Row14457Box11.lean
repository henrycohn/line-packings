module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14457 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14457_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14457Pattern row14457Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box14457_11_start : Option (Grid 12) := box14457_11_startRows.map Grid.ofRows
private theorem box14457_11_start_eq : (some (angleStart row14457Pattern row14457Cuts (207851678114774, 208221114021707))) = box14457_11_start := by decide +kernel

private def box14457_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_start.bind (run row14457Orientation.signs 7 0xb097b041b697b19743814081a071))).map Grid.toRows)
private def box14457_11_gram0_run0 : Option (Grid 12) := box14457_11_gram0_run0Rows.map Grid.ofRows
private theorem box14457_11_gram0_run0_eq : (box14457_11_start.bind (run row14457Orientation.signs 7 0xb097b041b697b19743814081a071)) = box14457_11_gram0_run0 := by decide +kernel

private theorem box14457_11_gram0_run : box14457_11_start.bind (run row14457Orientation.signs 7 0xb097b041b697b19743814081a071) = box14457_11_gram0_run0 :=
  box14457_11_gram0_run0_eq

private def box14457_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_11_gram0_run0 0 0 4 7 (-108534787773307) false).map Grid.toRows)
private def box14457_11_gram0_left : Option (Grid 12) := box14457_11_gram0_leftRows.map Grid.ofRows
private theorem box14457_11_gram0_left_eq : splitChild? row14457Orientation.signs box14457_11_gram0_run0 0 0 4 7 (-108534787773307) false = box14457_11_gram0_left := by decide +kernel

private def box14457_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_11_gram0_run0 0 0 4 7 (-108534787773307) true).map Grid.toRows)
private def box14457_11_gram0_right : Option (Grid 12) := box14457_11_gram0_rightRows.map Grid.ofRows
private theorem box14457_11_gram0_right_eq : splitChild? row14457Orientation.signs box14457_11_gram0_run0 0 0 4 7 (-108534787773307) true = box14457_11_gram0_right := by decide +kernel

private def box14457_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram0_left.bind (run row14457Orientation.signs 16 0xb840804340818490431040818490804343104081849080434310649740818490))).map Grid.toRows)
private def box14457_11_gram1_run0 : Option (Grid 12) := box14457_11_gram1_run0Rows.map Grid.ofRows
private theorem box14457_11_gram1_run0_eq : (box14457_11_gram0_left.bind (run row14457Orientation.signs 16 0xb840804340818490431040818490804343104081849080434310649740818490)) = box14457_11_gram1_run0 := by decide +kernel

private theorem box14457_11_gram1_run : box14457_11_gram0_left.bind (run row14457Orientation.signs 16 0xb840804340818490431040818490804343104081849080434310649740818490) = box14457_11_gram1_run0 :=
  box14457_11_gram1_run0_eq

private def box14457_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_11_gram1_run0 0 0 3 4 (84402190861067) false).map Grid.toRows)
private def box14457_11_gram1_left : Option (Grid 12) := box14457_11_gram1_leftRows.map Grid.ofRows
private theorem box14457_11_gram1_left_eq : splitChild? row14457Orientation.signs box14457_11_gram1_run0 0 0 3 4 (84402190861067) false = box14457_11_gram1_left := by decide +kernel

private def box14457_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_11_gram1_run0 0 0 3 4 (84402190861067) true).map Grid.toRows)
private def box14457_11_gram1_right : Option (Grid 12) := box14457_11_gram1_rightRows.map Grid.ofRows
private theorem box14457_11_gram1_right_eq : splitChild? row14457Orientation.signs box14457_11_gram1_run0 0 0 3 4 (84402190861067) true = box14457_11_gram1_right := by decide +kernel

private def box14457_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram1_left.bind (run row14457Orientation.signs 32 0xb09743814081849021304210649381939143904380434381408132602130609881938643914380436032438132606098a8b7ba746493819374838643914390438043))).map Grid.toRows)
private def box14457_11_gram2_run0 : Option (Grid 12) := box14457_11_gram2_run0Rows.map Grid.ofRows
private theorem box14457_11_gram2_run0_eq : (box14457_11_gram1_left.bind (run row14457Orientation.signs 32 0xb09743814081849021304210649381939143904380434381408132602130609881938643914380436032438132606098a8b7ba746493819374838643914390438043)) = box14457_11_gram2_run0 := by decide +kernel

private def box14457_11_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram2_run0.bind (run row14457Orientation.signs 1 0xb097))).map Grid.toRows)
private def box14457_11_gram2_run32 : Option (Grid 12) := box14457_11_gram2_run32Rows.map Grid.ofRows
private theorem box14457_11_gram2_run32_eq : (box14457_11_gram2_run0.bind (run row14457Orientation.signs 1 0xb097)) = box14457_11_gram2_run32 := by decide +kernel

private theorem box14457_11_gram2_run : box14457_11_gram1_left.bind (run row14457Orientation.signs 33 0xb09743814081849021304210649381939143904380434381408132602130609881938643914380436032438132606098a8b7ba746493819374838643914390438043) = box14457_11_gram2_run32 :=
  run_from_eq row14457Orientation.signs 32 1 0xb09743814081849021304210649381939143904380434381408132602130609881938643914380436032438132606098a8b7ba746493819374838643914390438043 box14457_11_gram2_run0_eq (box14457_11_gram2_run32_eq)

private def box14457_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_11_gram2_run32 0 0 4 7 (-132838297146288) false).map Grid.toRows)
private def box14457_11_gram2_left : Option (Grid 12) := box14457_11_gram2_leftRows.map Grid.ofRows
private theorem box14457_11_gram2_left_eq : splitChild? row14457Orientation.signs box14457_11_gram2_run32 0 0 4 7 (-132838297146288) false = box14457_11_gram2_left := by decide +kernel

private def box14457_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_11_gram2_run32 0 0 4 7 (-132838297146288) true).map Grid.toRows)
private def box14457_11_gram2_right : Option (Grid 12) := box14457_11_gram2_rightRows.map Grid.ofRows
private theorem box14457_11_gram2_right_eq : splitChild? row14457Orientation.signs box14457_11_gram2_run32 0 0 4 7 (-132838297146288) true = box14457_11_gram2_right := by decide +kernel

private def box14457_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram2_left.bind (run row14457Orientation.signs 7 0x3260a8966094a971a9b76497ba74))).map Grid.toRows)
private def box14457_11_gram3_run0 : Option (Grid 12) := box14457_11_gram3_run0Rows.map Grid.ofRows
private theorem box14457_11_gram3_run0_eq : (box14457_11_gram2_left.bind (run row14457Orientation.signs 7 0x3260a8966094a971a9b76497ba74)) = box14457_11_gram3_run0 := by decide +kernel

private theorem box14457_11_gram3_run : box14457_11_gram2_left.bind (run row14457Orientation.signs 7 0x3260a8966094a971a9b76497ba74) = box14457_11_gram3_run0 :=
  box14457_11_gram3_run0_eq

private def box14457_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_11_gram3_run0 0 0 4 7 (-144990051832778) false).map Grid.toRows)
private def box14457_11_gram3_left : Option (Grid 12) := box14457_11_gram3_leftRows.map Grid.ofRows
private theorem box14457_11_gram3_left_eq : splitChild? row14457Orientation.signs box14457_11_gram3_run0 0 0 4 7 (-144990051832778) false = box14457_11_gram3_left := by decide +kernel

private def box14457_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_11_gram3_run0 0 0 4 7 (-144990051832778) true).map Grid.toRows)
private def box14457_11_gram3_right : Option (Grid 12) := box14457_11_gram3_rightRows.map Grid.ofRows
private theorem box14457_11_gram3_right_eq : splitChild? row14457Orientation.signs box14457_11_gram3_run0 0 0 4 7 (-144990051832778) true = box14457_11_gram3_right := by decide +kernel

private def box14457_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram3_left.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_11_gram4_run0 : Option (Grid 12) := box14457_11_gram4_run0Rows.map Grid.ofRows
private theorem box14457_11_gram4_run0_eq : (box14457_11_gram3_left.bind (run row14457Orientation.signs 1 0x7043)) = box14457_11_gram4_run0 := by decide +kernel

private theorem box14457_11_gram4_run : box14457_11_gram3_left.bind (run row14457Orientation.signs 1 0x7043) = box14457_11_gram4_run0 :=
  box14457_11_gram4_run0_eq

def box14457_11_gram4 : Tree 12 := .close 1 0x7043
private theorem box14457_11_gram4_checked : box14457_11_gram4.checkToFrom row14457Orientation.signs (fun _ => false) box14457_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box14457_11_gram4_run (by decide +kernel)

private def box14457_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram3_right.bind (run row14457Orientation.signs 32 0xb630632060ba32b6b285a0b4b3a4b062b63282903240a3b792b692a642b5b28554808240421042a6b3a45062a2302130a3b7a3b4b3a4a084a87465b3b940b84053b8a8b7a3b7b3a7a896a3b4b3a4a9b1b041b840a9b7a3b7b3a7b1a7a3b4b6a4b3a4b1a4a184ba74b074a871))).map Grid.toRows)
private def box14457_11_gram5_run0 : Option (Grid 12) := box14457_11_gram5_run0Rows.map Grid.ofRows
private theorem box14457_11_gram5_run0_eq : (box14457_11_gram3_right.bind (run row14457Orientation.signs 32 0xb630632060ba32b6b285a0b4b3a4b062b63282903240a3b792b692a642b5b28554808240421042a6b3a45062a2302130a3b7a3b4b3a4a084a87465b3b940b84053b8a8b7a3b7b3a7a896a3b4b3a4a9b1b041b840a9b7a3b7b3a7b1a7a3b4b6a4b3a4b1a4a184ba74b074a871)) = box14457_11_gram5_run0 := by decide +kernel

private def box14457_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram5_run0.bind (run row14457Orientation.signs 22 0xb630632060ba32b6b285a0b4b3a4b062b63282903240a3b792b692a642b5b28554808240421042a6b3a45062))).map Grid.toRows)
private def box14457_11_gram5_run32 : Option (Grid 12) := box14457_11_gram5_run32Rows.map Grid.ofRows
private theorem box14457_11_gram5_run32_eq : (box14457_11_gram5_run0.bind (run row14457Orientation.signs 22 0xb630632060ba32b6b285a0b4b3a4b062b63282903240a3b792b692a642b5b28554808240421042a6b3a45062)) = box14457_11_gram5_run32 := by decide +kernel

private theorem box14457_11_gram5_run : box14457_11_gram3_right.bind (run row14457Orientation.signs 54 0xb630632060ba32b6b285a0b4b3a4b062b63282903240a3b792b692a642b5b28554808240421042a6b3a45062a2302130a3b7a3b4b3a4a084a87465b3b940b84053b8a8b7a3b7b3a7a896a3b4b3a4a9b1b041b840a9b7a3b7b3a7b1a7a3b4b6a4b3a4b1a4a184ba74b074a871) = box14457_11_gram5_run32 :=
  run_from_eq row14457Orientation.signs 32 22 0xb630632060ba32b6b285a0b4b3a4b062b63282903240a3b792b692a642b5b28554808240421042a6b3a45062a2302130a3b7a3b4b3a4a084a87465b3b940b84053b8a8b7a3b7b3a7a896a3b4b3a4a9b1b041b840a9b7a3b7b3a7b1a7a3b4b6a4b3a4b1a4a184ba74b074a871 box14457_11_gram5_run0_eq (box14457_11_gram5_run32_eq)

def box14457_11_gram5 : Tree 12 := .close 54 0xb630632060ba32b6b285a0b4b3a4b062b63282903240a3b792b692a642b5b28554808240421042a6b3a45062a2302130a3b7a3b4b3a4a084a87465b3b940b84053b8a8b7a3b7b3a7a896a3b4b3a4a9b1b041b840a9b7a3b7b3a7b1a7a3b4b6a4b3a4b1a4a184ba74b074a871
private theorem box14457_11_gram5_checked : box14457_11_gram5.checkToFrom row14457Orientation.signs (fun _ => false) box14457_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box14457_11_gram5_run (by decide +kernel)

def box14457_11_gram3 : Tree 12 := .split 7 0x3260a8966094a971a9b76497ba74 4 7 (-144990051832778) box14457_11_gram4 box14457_11_gram5
private theorem box14457_11_gram3_checked : box14457_11_gram3.checkToFrom row14457Orientation.signs (fun _ => false) box14457_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box14457_11_gram3_run box14457_11_gram3_left_eq box14457_11_gram3_right_eq box14457_11_gram4_checked box14457_11_gram5_checked

private theorem box14457_11_gram6_run : box14457_11_gram2_right.bind (run row14457Orientation.signs 0 0x0) = box14457_11_gram2_right :=
  run_from_zero row14457Orientation.signs 0 box14457_11_gram2_right

private def box14457_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_11_gram2_right 0 0 4 7 (-120686542459798) false).map Grid.toRows)
private def box14457_11_gram6_left : Option (Grid 12) := box14457_11_gram6_leftRows.map Grid.ofRows
private theorem box14457_11_gram6_left_eq : splitChild? row14457Orientation.signs box14457_11_gram2_right 0 0 4 7 (-120686542459798) false = box14457_11_gram6_left := by decide +kernel

private def box14457_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_11_gram2_right 0 0 4 7 (-120686542459798) true).map Grid.toRows)
private def box14457_11_gram6_right : Option (Grid 12) := box14457_11_gram6_rightRows.map Grid.ofRows
private theorem box14457_11_gram6_right_eq : splitChild? row14457Orientation.signs box14457_11_gram2_right 0 0 4 7 (-120686542459798) true = box14457_11_gram6_right := by decide +kernel

private def box14457_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram6_left.bind (run row14457Orientation.signs 28 0xb96292b0b290b940b62092b6b285b062829092b692a6b285824042a6a971b940b840a230a3b4b6a4b3a4a184a084ba74a874a374b074a871))).map Grid.toRows)
private def box14457_11_gram7_run0 : Option (Grid 12) := box14457_11_gram7_run0Rows.map Grid.ofRows
private theorem box14457_11_gram7_run0_eq : (box14457_11_gram6_left.bind (run row14457Orientation.signs 28 0xb96292b0b290b940b62092b6b285b062829092b692a6b285824042a6a971b940b840a230a3b4b6a4b3a4a184a084ba74a874a374b074a871)) = box14457_11_gram7_run0 := by decide +kernel

private theorem box14457_11_gram7_run : box14457_11_gram6_left.bind (run row14457Orientation.signs 28 0xb96292b0b290b940b62092b6b285b062829092b692a6b285824042a6a971b940b840a230a3b4b6a4b3a4a184a084ba74a874a374b074a871) = box14457_11_gram7_run0 :=
  box14457_11_gram7_run0_eq

def box14457_11_gram7 : Tree 12 := .close 28 0xb96292b0b290b940b62092b6b285b062829092b692a6b285824042a6a971b940b840a230a3b4b6a4b3a4a184a084ba74a874a374b074a871
private theorem box14457_11_gram7_checked : box14457_11_gram7.checkToFrom row14457Orientation.signs (fun _ => false) box14457_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box14457_11_gram7_run (by decide +kernel)

private def box14457_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram6_right.bind (run row14457Orientation.signs 28 0xb96292b0b290b940b62092b6b285b062829092b692a6b285b9a48240a9b742a64281b940a23082b5a0b4b8a4b6a4a384ba74a874b074a871))).map Grid.toRows)
private def box14457_11_gram8_run0 : Option (Grid 12) := box14457_11_gram8_run0Rows.map Grid.ofRows
private theorem box14457_11_gram8_run0_eq : (box14457_11_gram6_right.bind (run row14457Orientation.signs 28 0xb96292b0b290b940b62092b6b285b062829092b692a6b285b9a48240a9b742a64281b940a23082b5a0b4b8a4b6a4a384ba74a874b074a871)) = box14457_11_gram8_run0 := by decide +kernel

private theorem box14457_11_gram8_run : box14457_11_gram6_right.bind (run row14457Orientation.signs 28 0xb96292b0b290b940b62092b6b285b062829092b692a6b285b9a48240a9b742a64281b940a23082b5a0b4b8a4b6a4a384ba74a874b074a871) = box14457_11_gram8_run0 :=
  box14457_11_gram8_run0_eq

def box14457_11_gram8 : Tree 12 := .close 28 0xb96292b0b290b940b62092b6b285b062829092b692a6b285b9a48240a9b742a64281b940a23082b5a0b4b8a4b6a4a384ba74a874b074a871
private theorem box14457_11_gram8_checked : box14457_11_gram8.checkToFrom row14457Orientation.signs (fun _ => false) box14457_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box14457_11_gram8_run (by decide +kernel)

def box14457_11_gram6 : Tree 12 := .split 0 0x0 4 7 (-120686542459798) box14457_11_gram7 box14457_11_gram8
private theorem box14457_11_gram6_checked : box14457_11_gram6.checkToFrom row14457Orientation.signs (fun _ => false) box14457_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box14457_11_gram6_run box14457_11_gram6_left_eq box14457_11_gram6_right_eq box14457_11_gram7_checked box14457_11_gram8_checked

def box14457_11_gram2 : Tree 12 := .split 33 0xb09743814081849021304210649381939143904380434381408132602130609881938643914380436032438132606098a8b7ba746493819374838643914390438043 4 7 (-132838297146288) box14457_11_gram3 box14457_11_gram6
private theorem box14457_11_gram2_checked : box14457_11_gram2.checkToFrom row14457Orientation.signs (fun _ => false) box14457_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box14457_11_gram2_run box14457_11_gram2_left_eq box14457_11_gram2_right_eq box14457_11_gram3_checked box14457_11_gram6_checked

private def box14457_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram1_right.bind (run row14457Orientation.signs 32 0x6094819391438043603240818490326043106094819391438043408184904310819391438043603240818490431081939143804340818490326043108193914380434081849043108193914380434081849043108193914380434081849043108193914380434081431081939143804340814310403184904310819391438043403143104031))).map Grid.toRows)
private def box14457_11_gram9_run0 : Option (Grid 12) := box14457_11_gram9_run0Rows.map Grid.ofRows
private theorem box14457_11_gram9_run0_eq : (box14457_11_gram1_right.bind (run row14457Orientation.signs 32 0x6094819391438043603240818490326043106094819391438043408184904310819391438043603240818490431081939143804340818490326043108193914380434081849043108193914380434081849043108193914380434081849043108193914380434081431081939143804340814310403184904310819391438043403143104031)) = box14457_11_gram9_run0 := by decide +kernel

private def box14457_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram9_run0.bind (run row14457Orientation.signs 32 0x60948193914380436032408184903260431060948193914380434081849043108193914380436032408184904310819391438043408184903260431081939143804340818490))).map Grid.toRows)
private def box14457_11_gram9_run32 : Option (Grid 12) := box14457_11_gram9_run32Rows.map Grid.ofRows
private theorem box14457_11_gram9_run32_eq : (box14457_11_gram9_run0.bind (run row14457Orientation.signs 32 0x60948193914380436032408184903260431060948193914380434081849043108193914380436032408184904310819391438043408184903260431081939143804340818490)) = box14457_11_gram9_run32 := by decide +kernel

private def box14457_11_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram9_run32.bind (run row14457Orientation.signs 3 0x609481939143))).map Grid.toRows)
private def box14457_11_gram9_run64 : Option (Grid 12) := box14457_11_gram9_run64Rows.map Grid.ofRows
private theorem box14457_11_gram9_run64_eq : (box14457_11_gram9_run32.bind (run row14457Orientation.signs 3 0x609481939143)) = box14457_11_gram9_run64 := by decide +kernel

private theorem box14457_11_gram9_run : box14457_11_gram1_right.bind (run row14457Orientation.signs 67 0x6094819391438043603240818490326043106094819391438043408184904310819391438043603240818490431081939143804340818490326043108193914380434081849043108193914380434081849043108193914380434081849043108193914380434081431081939143804340814310403184904310819391438043403143104031) = box14457_11_gram9_run64 :=
  run_from_eq row14457Orientation.signs 32 35 0x6094819391438043603240818490326043106094819391438043408184904310819391438043603240818490431081939143804340818490326043108193914380434081849043108193914380434081849043108193914380434081849043108193914380434081431081939143804340814310403184904310819391438043403143104031 box14457_11_gram9_run0_eq (run_from_eq row14457Orientation.signs 32 3 0x60948193914380436032408184903260431060948193914380434081849043108193914380436032408184904310819391438043408184903260431081939143804340818490 box14457_11_gram9_run32_eq (box14457_11_gram9_run64_eq))

private def box14457_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_11_gram9_run64 0 0 4 7 (-125620785067602) false).map Grid.toRows)
private def box14457_11_gram9_left : Option (Grid 12) := box14457_11_gram9_leftRows.map Grid.ofRows
private theorem box14457_11_gram9_left_eq : splitChild? row14457Orientation.signs box14457_11_gram9_run64 0 0 4 7 (-125620785067602) false = box14457_11_gram9_left := by decide +kernel

private def box14457_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_11_gram9_run64 0 0 4 7 (-125620785067602) true).map Grid.toRows)
private def box14457_11_gram9_right : Option (Grid 12) := box14457_11_gram9_rightRows.map Grid.ofRows
private theorem box14457_11_gram9_right_eq : splitChild? row14457Orientation.signs box14457_11_gram9_run64 0 0 4 7 (-125620785067602) true = box14457_11_gram9_right := by decide +kernel

private def box14457_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram9_left.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_11_gram10_run0 : Option (Grid 12) := box14457_11_gram10_run0Rows.map Grid.ofRows
private theorem box14457_11_gram10_run0_eq : (box14457_11_gram9_left.bind (run row14457Orientation.signs 1 0x7043)) = box14457_11_gram10_run0 := by decide +kernel

private theorem box14457_11_gram10_run : box14457_11_gram9_left.bind (run row14457Orientation.signs 1 0x7043) = box14457_11_gram10_run0 :=
  box14457_11_gram10_run0_eq

def box14457_11_gram10 : Tree 12 := .close 1 0x7043
private theorem box14457_11_gram10_checked : box14457_11_gram10.checkToFrom row14457Orientation.signs (fun _ => false) box14457_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box14457_11_gram10_run (by decide +kernel)

private def box14457_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram9_right.bind (run row14457Orientation.signs 32 0x3240423132402130431042a6408184903240a230431042a6a0b4a374b07481939143804340818490a2304310a0b4a374b074819391438043408184904310819391438043408184904310421081939143804340818490213043108193914380434081849032404310421042a681939143804340818490a23021304310a0b4a374b0748193914380434081849032404310421042a681939143804340818490a23021304310a0b4b6a4ba74a374b0748193914380434081849032604310))).map Grid.toRows)
private def box14457_11_gram11_run0 : Option (Grid 12) := box14457_11_gram11_run0Rows.map Grid.ofRows
private theorem box14457_11_gram11_run0_eq : (box14457_11_gram9_right.bind (run row14457Orientation.signs 32 0x3240423132402130431042a6408184903240a230431042a6a0b4a374b07481939143804340818490a2304310a0b4a374b074819391438043408184904310819391438043408184904310421081939143804340818490213043108193914380434081849032404310421042a681939143804340818490a23021304310a0b4a374b0748193914380434081849032404310421042a681939143804340818490a23021304310a0b4b6a4ba74a374b0748193914380434081849032604310)) = box14457_11_gram11_run0 := by decide +kernel

private def box14457_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram11_run0.bind (run row14457Orientation.signs 32 0x3240423132402130431042a6408184903240a230431042a6a0b4a374b07481939143804340818490a2304310a0b4a374b074819391438043408184904310819391438043408184904310421081939143804340818490213043108193914380434081849032404310421042a681939143804340818490a23021304310))).map Grid.toRows)
private def box14457_11_gram11_run32 : Option (Grid 12) := box14457_11_gram11_run32Rows.map Grid.ofRows
private theorem box14457_11_gram11_run32_eq : (box14457_11_gram11_run0.bind (run row14457Orientation.signs 32 0x3240423132402130431042a6408184903240a230431042a6a0b4a374b07481939143804340818490a2304310a0b4a374b074819391438043408184904310819391438043408184904310421081939143804340818490213043108193914380434081849032404310421042a681939143804340818490a23021304310)) = box14457_11_gram11_run32 := by decide +kernel

private def box14457_11_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram11_run32.bind (run row14457Orientation.signs 30 0x3240423132402130431042a6408184903240a230431042a6a0b4a374b07481939143804340818490a2304310a0b4a374b07481939143804340818490))).map Grid.toRows)
private def box14457_11_gram11_run64 : Option (Grid 12) := box14457_11_gram11_run64Rows.map Grid.ofRows
private theorem box14457_11_gram11_run64_eq : (box14457_11_gram11_run32.bind (run row14457Orientation.signs 30 0x3240423132402130431042a6408184903240a230431042a6a0b4a374b07481939143804340818490a2304310a0b4a374b07481939143804340818490)) = box14457_11_gram11_run64 := by decide +kernel

private theorem box14457_11_gram11_run : box14457_11_gram9_right.bind (run row14457Orientation.signs 94 0x3240423132402130431042a6408184903240a230431042a6a0b4a374b07481939143804340818490a2304310a0b4a374b074819391438043408184904310819391438043408184904310421081939143804340818490213043108193914380434081849032404310421042a681939143804340818490a23021304310a0b4a374b0748193914380434081849032404310421042a681939143804340818490a23021304310a0b4b6a4ba74a374b0748193914380434081849032604310) = box14457_11_gram11_run64 :=
  run_from_eq row14457Orientation.signs 32 62 0x3240423132402130431042a6408184903240a230431042a6a0b4a374b07481939143804340818490a2304310a0b4a374b074819391438043408184904310819391438043408184904310421081939143804340818490213043108193914380434081849032404310421042a681939143804340818490a23021304310a0b4a374b0748193914380434081849032404310421042a681939143804340818490a23021304310a0b4b6a4ba74a374b0748193914380434081849032604310 box14457_11_gram11_run0_eq (run_from_eq row14457Orientation.signs 32 30 0x3240423132402130431042a6408184903240a230431042a6a0b4a374b07481939143804340818490a2304310a0b4a374b074819391438043408184904310819391438043408184904310421081939143804340818490213043108193914380434081849032404310421042a681939143804340818490a23021304310 box14457_11_gram11_run32_eq (box14457_11_gram11_run64_eq))

private def box14457_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_11_gram11_run64 0 0 3 4 (97140587876390) false).map Grid.toRows)
private def box14457_11_gram11_left : Option (Grid 12) := box14457_11_gram11_leftRows.map Grid.ofRows
private theorem box14457_11_gram11_left_eq : splitChild? row14457Orientation.signs box14457_11_gram11_run64 0 0 3 4 (97140587876390) false = box14457_11_gram11_left := by decide +kernel

private def box14457_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_11_gram11_run64 0 0 3 4 (97140587876390) true).map Grid.toRows)
private def box14457_11_gram11_right : Option (Grid 12) := box14457_11_gram11_rightRows.map Grid.ofRows
private theorem box14457_11_gram11_right_eq : splitChild? row14457Orientation.signs box14457_11_gram11_run64 0 0 3 4 (97140587876390) true = box14457_11_gram11_right := by decide +kernel

private def box14457_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram11_left.bind (run row14457Orientation.signs 32 0xb8528241b2904290b940b840213092b64296b285b6a48243b092b6326432423192b082403240213092b642a6b2854231b940b84082403240a230213092a642a6a0b4b074b04390434081a97142313240a2302130a0b4b374a374b07484938193914380434231403132402130))).map Grid.toRows)
private def box14457_11_gram12_run0 : Option (Grid 12) := box14457_11_gram12_run0Rows.map Grid.ofRows
private theorem box14457_11_gram12_run0_eq : (box14457_11_gram11_left.bind (run row14457Orientation.signs 32 0xb8528241b2904290b940b840213092b64296b285b6a48243b092b6326432423192b082403240213092b642a6b2854231b940b84082403240a230213092a642a6a0b4b074b04390434081a97142313240a2302130a0b4b374a374b07484938193914380434231403132402130)) = box14457_11_gram12_run0 := by decide +kernel

private def box14457_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram12_run0.bind (run row14457Orientation.signs 22 0xb8528241b2904290b940b840213092b64296b285b6a48243b092b6326432423192b082403240213092b642a6))).map Grid.toRows)
private def box14457_11_gram12_run32 : Option (Grid 12) := box14457_11_gram12_run32Rows.map Grid.ofRows
private theorem box14457_11_gram12_run32_eq : (box14457_11_gram12_run0.bind (run row14457Orientation.signs 22 0xb8528241b2904290b940b840213092b64296b285b6a48243b092b6326432423192b082403240213092b642a6)) = box14457_11_gram12_run32 := by decide +kernel

private theorem box14457_11_gram12_run : box14457_11_gram11_left.bind (run row14457Orientation.signs 54 0xb8528241b2904290b940b840213092b64296b285b6a48243b092b6326432423192b082403240213092b642a6b2854231b940b84082403240a230213092a642a6a0b4b074b04390434081a97142313240a2302130a0b4b374a374b07484938193914380434231403132402130) = box14457_11_gram12_run32 :=
  run_from_eq row14457Orientation.signs 32 22 0xb8528241b2904290b940b840213092b64296b285b6a48243b092b6326432423192b082403240213092b642a6b2854231b940b84082403240a230213092a642a6a0b4b074b04390434081a97142313240a2302130a0b4b374a374b07484938193914380434231403132402130 box14457_11_gram12_run0_eq (box14457_11_gram12_run32_eq)

def box14457_11_gram12 : Tree 12 := .close 54 0xb8528241b2904290b940b840213092b64296b285b6a48243b092b6326432423192b082403240213092b642a6b2854231b940b84082403240a230213092a642a6a0b4b074b04390434081a97142313240a2302130a0b4b374a374b07484938193914380434231403132402130
private theorem box14457_11_gram12_checked : box14457_11_gram12.checkToFrom row14457Orientation.signs (fun _ => false) box14457_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box14457_11_gram12_run (by decide +kernel)

private def box14457_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram11_right.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_11_gram13_run0 : Option (Grid 12) := box14457_11_gram13_run0Rows.map Grid.ofRows
private theorem box14457_11_gram13_run0_eq : (box14457_11_gram11_right.bind (run row14457Orientation.signs 1 0x7043)) = box14457_11_gram13_run0 := by decide +kernel

private theorem box14457_11_gram13_run : box14457_11_gram11_right.bind (run row14457Orientation.signs 1 0x7043) = box14457_11_gram13_run0 :=
  box14457_11_gram13_run0_eq

def box14457_11_gram13 : Tree 12 := .close 1 0x7043
private theorem box14457_11_gram13_checked : box14457_11_gram13.checkToFrom row14457Orientation.signs (fun _ => false) box14457_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box14457_11_gram13_run (by decide +kernel)

def box14457_11_gram11 : Tree 12 := .split 94 0x3240423132402130431042a6408184903240a230431042a6a0b4a374b07481939143804340818490a2304310a0b4a374b074819391438043408184904310819391438043408184904310421081939143804340818490213043108193914380434081849032404310421042a681939143804340818490a23021304310a0b4a374b0748193914380434081849032404310421042a681939143804340818490a23021304310a0b4b6a4ba74a374b0748193914380434081849032604310 3 4 (97140587876390) box14457_11_gram12 box14457_11_gram13
private theorem box14457_11_gram11_checked : box14457_11_gram11.checkToFrom row14457Orientation.signs (fun _ => false) box14457_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box14457_11_gram11_run box14457_11_gram11_left_eq box14457_11_gram11_right_eq box14457_11_gram12_checked box14457_11_gram13_checked

def box14457_11_gram9 : Tree 12 := .split 67 0x6094819391438043603240818490326043106094819391438043408184904310819391438043603240818490431081939143804340818490326043108193914380434081849043108193914380434081849043108193914380434081849043108193914380434081431081939143804340814310403184904310819391438043403143104031 4 7 (-125620785067602) box14457_11_gram10 box14457_11_gram11
private theorem box14457_11_gram9_checked : box14457_11_gram9.checkToFrom row14457Orientation.signs (fun _ => false) box14457_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box14457_11_gram9_run box14457_11_gram9_left_eq box14457_11_gram9_right_eq box14457_11_gram10_checked box14457_11_gram11_checked

def box14457_11_gram1 : Tree 12 := .split 16 0xb840804340818490431040818490804343104081849080434310649740818490 3 4 (84402190861067) box14457_11_gram2 box14457_11_gram9
private theorem box14457_11_gram1_checked : box14457_11_gram1.checkToFrom row14457Orientation.signs (fun _ => false) box14457_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box14457_11_gram1_run box14457_11_gram1_left_eq box14457_11_gram1_right_eq box14457_11_gram2_checked box14457_11_gram9_checked

private def box14457_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram0_right.bind (run row14457Orientation.signs 6 0x4310a8b7ba7440818490b840))).map Grid.toRows)
private def box14457_11_gram14_run0 : Option (Grid 12) := box14457_11_gram14_run0Rows.map Grid.ofRows
private theorem box14457_11_gram14_run0_eq : (box14457_11_gram0_right.bind (run row14457Orientation.signs 6 0x4310a8b7ba7440818490b840)) = box14457_11_gram14_run0 := by decide +kernel

private theorem box14457_11_gram14_run : box14457_11_gram0_right.bind (run row14457Orientation.signs 6 0x4310a8b7ba7440818490b840) = box14457_11_gram14_run0 :=
  box14457_11_gram14_run0_eq

private def box14457_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_11_gram14_run0 0 0 3 4 (84402190861067) false).map Grid.toRows)
private def box14457_11_gram14_left : Option (Grid 12) := box14457_11_gram14_leftRows.map Grid.ofRows
private theorem box14457_11_gram14_left_eq : splitChild? row14457Orientation.signs box14457_11_gram14_run0 0 0 3 4 (84402190861067) false = box14457_11_gram14_left := by decide +kernel

private def box14457_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_11_gram14_run0 0 0 3 4 (84402190861067) true).map Grid.toRows)
private def box14457_11_gram14_right : Option (Grid 12) := box14457_11_gram14_rightRows.map Grid.ofRows
private theorem box14457_11_gram14_right_eq : splitChild? row14457Orientation.signs box14457_11_gram14_run0 0 0 3 4 (84402190861067) true = box14457_11_gram14_right := by decide +kernel

private def box14457_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram14_left.bind (run row14457Orientation.signs 32 0xa2302130a394a084a8744381408142b084903260a1b4b9a4a974b174b0748193914390438043603243814081a8716098a9b7b1a7ba74b974a174819376837483864391438043))).map Grid.toRows)
private def box14457_11_gram15_run0 : Option (Grid 12) := box14457_11_gram15_run0Rows.map Grid.ofRows
private theorem box14457_11_gram15_run0_eq : (box14457_11_gram14_left.bind (run row14457Orientation.signs 32 0xa2302130a394a084a8744381408142b084903260a1b4b9a4a974b174b0748193914390438043603243814081a8716098a9b7b1a7ba74b974a174819376837483864391438043)) = box14457_11_gram15_run0 := by decide +kernel

private def box14457_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram15_run0.bind (run row14457Orientation.signs 3 0xa2302130a394))).map Grid.toRows)
private def box14457_11_gram15_run32 : Option (Grid 12) := box14457_11_gram15_run32Rows.map Grid.ofRows
private theorem box14457_11_gram15_run32_eq : (box14457_11_gram15_run0.bind (run row14457Orientation.signs 3 0xa2302130a394)) = box14457_11_gram15_run32 := by decide +kernel

private theorem box14457_11_gram15_run : box14457_11_gram14_left.bind (run row14457Orientation.signs 35 0xa2302130a394a084a8744381408142b084903260a1b4b9a4a974b174b0748193914390438043603243814081a8716098a9b7b1a7ba74b974a174819376837483864391438043) = box14457_11_gram15_run32 :=
  run_from_eq row14457Orientation.signs 32 3 0xa2302130a394a084a8744381408142b084903260a1b4b9a4a974b174b0748193914390438043603243814081a8716098a9b7b1a7ba74b974a174819376837483864391438043 box14457_11_gram15_run0_eq (box14457_11_gram15_run32_eq)

private def box14457_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_11_gram15_run32 0 0 3 4 (72509367071436) false).map Grid.toRows)
private def box14457_11_gram15_left : Option (Grid 12) := box14457_11_gram15_leftRows.map Grid.ofRows
private theorem box14457_11_gram15_left_eq : splitChild? row14457Orientation.signs box14457_11_gram15_run32 0 0 3 4 (72509367071436) false = box14457_11_gram15_left := by decide +kernel

private def box14457_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_11_gram15_run32 0 0 3 4 (72509367071436) true).map Grid.toRows)
private def box14457_11_gram15_right : Option (Grid 12) := box14457_11_gram15_rightRows.map Grid.ofRows
private theorem box14457_11_gram15_right_eq : splitChild? row14457Orientation.signs box14457_11_gram15_run32 0 0 3 4 (72509367071436) true = box14457_11_gram15_right := by decide +kernel

private def box14457_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram15_left.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_11_gram16_run0 : Option (Grid 12) := box14457_11_gram16_run0Rows.map Grid.ofRows
private theorem box14457_11_gram16_run0_eq : (box14457_11_gram15_left.bind (run row14457Orientation.signs 1 0x7043)) = box14457_11_gram16_run0 := by decide +kernel

private theorem box14457_11_gram16_run : box14457_11_gram15_left.bind (run row14457Orientation.signs 1 0x7043) = box14457_11_gram16_run0 :=
  box14457_11_gram16_run0_eq

def box14457_11_gram16 : Tree 12 := .close 1 0x7043
private theorem box14457_11_gram16_checked : box14457_11_gram16.checkToFrom row14457Orientation.signs (fun _ => false) box14457_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box14457_11_gram16_run (by decide +kernel)

private def box14457_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram15_right.bind (run row14457Orientation.signs 32 0xb372b34272a1429032402130321072b921a792a642a6a296b285726376a1423192b082906180b8403240a230213072b992a642a6b285a084a8747263b0926032423184908290b8403240a230213092a642a6b285a084a874b07486439043408142318490b84082403240a230213042a6a3946194a08464938193914390438043423132404210))).map Grid.toRows)
private def box14457_11_gram17_run0 : Option (Grid 12) := box14457_11_gram17_run0Rows.map Grid.ofRows
private theorem box14457_11_gram17_run0_eq : (box14457_11_gram15_right.bind (run row14457Orientation.signs 32 0xb372b34272a1429032402130321072b921a792a642a6a296b285726376a1423192b082906180b8403240a230213072b992a642a6b285a084a8747263b0926032423184908290b8403240a230213092a642a6b285a084a874b07486439043408142318490b84082403240a230213042a6a3946194a08464938193914390438043423132404210)) = box14457_11_gram17_run0 := by decide +kernel

private def box14457_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram17_run0.bind (run row14457Orientation.signs 32 0xb372b34272a1429032402130321072b921a792a642a6a296b285726376a1423192b082906180b8403240a230213072b992a642a6b285a084a8747263b0926032423184908290))).map Grid.toRows)
private def box14457_11_gram17_run32 : Option (Grid 12) := box14457_11_gram17_run32Rows.map Grid.ofRows
private theorem box14457_11_gram17_run32_eq : (box14457_11_gram17_run0.bind (run row14457Orientation.signs 32 0xb372b34272a1429032402130321072b921a792a642a6a296b285726376a1423192b082906180b8403240a230213072b992a642a6b285a084a8747263b0926032423184908290)) = box14457_11_gram17_run32 := by decide +kernel

private def box14457_11_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram17_run32.bind (run row14457Orientation.signs 3 0xb372b34272a1))).map Grid.toRows)
private def box14457_11_gram17_run64 : Option (Grid 12) := box14457_11_gram17_run64Rows.map Grid.ofRows
private theorem box14457_11_gram17_run64_eq : (box14457_11_gram17_run32.bind (run row14457Orientation.signs 3 0xb372b34272a1)) = box14457_11_gram17_run64 := by decide +kernel

private theorem box14457_11_gram17_run : box14457_11_gram15_right.bind (run row14457Orientation.signs 67 0xb372b34272a1429032402130321072b921a792a642a6a296b285726376a1423192b082906180b8403240a230213072b992a642a6b285a084a8747263b0926032423184908290b8403240a230213092a642a6b285a084a874b07486439043408142318490b84082403240a230213042a6a3946194a08464938193914390438043423132404210) = box14457_11_gram17_run64 :=
  run_from_eq row14457Orientation.signs 32 35 0xb372b34272a1429032402130321072b921a792a642a6a296b285726376a1423192b082906180b8403240a230213072b992a642a6b285a084a8747263b0926032423184908290b8403240a230213092a642a6b285a084a874b07486439043408142318490b84082403240a230213042a6a3946194a08464938193914390438043423132404210 box14457_11_gram17_run0_eq (run_from_eq row14457Orientation.signs 32 3 0xb372b34272a1429032402130321072b921a792a642a6a296b285726376a1423192b082906180b8403240a230213072b992a642a6b285a084a8747263b0926032423184908290 box14457_11_gram17_run32_eq (box14457_11_gram17_run64_eq))

def box14457_11_gram17 : Tree 12 := .close 67 0xb372b34272a1429032402130321072b921a792a642a6a296b285726376a1423192b082906180b8403240a230213072b992a642a6b285a084a8747263b0926032423184908290b8403240a230213092a642a6b285a084a874b07486439043408142318490b84082403240a230213042a6a3946194a08464938193914390438043423132404210
private theorem box14457_11_gram17_checked : box14457_11_gram17.checkToFrom row14457Orientation.signs (fun _ => false) box14457_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box14457_11_gram17_run (by decide +kernel)

def box14457_11_gram15 : Tree 12 := .split 35 0xa2302130a394a084a8744381408142b084903260a1b4b9a4a974b174b0748193914390438043603243814081a8716098a9b7b1a7ba74b974a174819376837483864391438043 3 4 (72509367071436) box14457_11_gram16 box14457_11_gram17
private theorem box14457_11_gram15_checked : box14457_11_gram15.checkToFrom row14457Orientation.signs (fun _ => false) box14457_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box14457_11_gram15_run box14457_11_gram15_left_eq box14457_11_gram15_right_eq box14457_11_gram16_checked box14457_11_gram17_checked

private def box14457_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram14_right.bind (run row14457Orientation.signs 32 0x80434081849043108193914380434081849043104081849081939143804343104081849081939143804343104081849081939143804343104081849081939143804340314310403143104031))).map Grid.toRows)
private def box14457_11_gram18_run0 : Option (Grid 12) := box14457_11_gram18_run0Rows.map Grid.ofRows
private theorem box14457_11_gram18_run0_eq : (box14457_11_gram14_right.bind (run row14457Orientation.signs 32 0x80434081849043108193914380434081849043104081849081939143804343104081849081939143804343104081849081939143804343104081849081939143804340314310403143104031)) = box14457_11_gram18_run0 := by decide +kernel

private def box14457_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram18_run0.bind (run row14457Orientation.signs 6 0x804340818490431081939143))).map Grid.toRows)
private def box14457_11_gram18_run32 : Option (Grid 12) := box14457_11_gram18_run32Rows.map Grid.ofRows
private theorem box14457_11_gram18_run32_eq : (box14457_11_gram18_run0.bind (run row14457Orientation.signs 6 0x804340818490431081939143)) = box14457_11_gram18_run32 := by decide +kernel

private theorem box14457_11_gram18_run : box14457_11_gram14_right.bind (run row14457Orientation.signs 38 0x80434081849043108193914380434081849043104081849081939143804343104081849081939143804343104081849081939143804343104081849081939143804340314310403143104031) = box14457_11_gram18_run32 :=
  run_from_eq row14457Orientation.signs 32 6 0x80434081849043108193914380434081849043104081849081939143804343104081849081939143804343104081849081939143804343104081849081939143804340314310403143104031 box14457_11_gram18_run0_eq (box14457_11_gram18_run32_eq)

private def box14457_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_11_gram18_run32 0 0 4 7 (-82647549891767) false).map Grid.toRows)
private def box14457_11_gram18_left : Option (Grid 12) := box14457_11_gram18_leftRows.map Grid.ofRows
private theorem box14457_11_gram18_left_eq : splitChild? row14457Orientation.signs box14457_11_gram18_run32 0 0 4 7 (-82647549891767) false = box14457_11_gram18_left := by decide +kernel

private def box14457_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_11_gram18_run32 0 0 4 7 (-82647549891767) true).map Grid.toRows)
private def box14457_11_gram18_right : Option (Grid 12) := box14457_11_gram18_rightRows.map Grid.ofRows
private theorem box14457_11_gram18_right_eq : splitChild? row14457Orientation.signs box14457_11_gram18_run32 0 0 4 7 (-82647549891767) true = box14457_11_gram18_right := by decide +kernel

private theorem box14457_11_gram19_run : box14457_11_gram18_left.bind (run row14457Orientation.signs 0 0x0) = box14457_11_gram18_left :=
  run_from_zero row14457Orientation.signs 0 box14457_11_gram18_left

private def box14457_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_11_gram18_left 0 0 4 7 (-95591168832537) false).map Grid.toRows)
private def box14457_11_gram19_left : Option (Grid 12) := box14457_11_gram19_leftRows.map Grid.ofRows
private theorem box14457_11_gram19_left_eq : splitChild? row14457Orientation.signs box14457_11_gram18_left 0 0 4 7 (-95591168832537) false = box14457_11_gram19_left := by decide +kernel

private def box14457_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_11_gram18_left 0 0 4 7 (-95591168832537) true).map Grid.toRows)
private def box14457_11_gram19_right : Option (Grid 12) := box14457_11_gram19_rightRows.map Grid.ofRows
private theorem box14457_11_gram19_right_eq : splitChild? row14457Orientation.signs box14457_11_gram18_left 0 0 4 7 (-95591168832537) true = box14457_11_gram19_right := by decide +kernel

private def box14457_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram19_left.bind (run row14457Orientation.signs 32 0x42b0b2904290924092a6a294423142b0b2903240213092a6a294423142b032402130b0924231324021304296b28542318290b84082403240421042b992a6a2302130b9a4a394a094a9743260a9b7ba74b07460436032))).map Grid.toRows)
private def box14457_11_gram20_run0 : Option (Grid 12) := box14457_11_gram20_run0Rows.map Grid.ofRows
private theorem box14457_11_gram20_run0_eq : (box14457_11_gram19_left.bind (run row14457Orientation.signs 32 0x42b0b2904290924092a6a294423142b0b2903240213092a6a294423142b032402130b0924231324021304296b28542318290b84082403240421042b992a6a2302130b9a4a394a094a9743260a9b7ba74b07460436032)) = box14457_11_gram20_run0 := by decide +kernel

private def box14457_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram20_run0.bind (run row14457Orientation.signs 11 0x42b0b2904290924092a6a294423142b0b29032402130))).map Grid.toRows)
private def box14457_11_gram20_run32 : Option (Grid 12) := box14457_11_gram20_run32Rows.map Grid.ofRows
private theorem box14457_11_gram20_run32_eq : (box14457_11_gram20_run0.bind (run row14457Orientation.signs 11 0x42b0b2904290924092a6a294423142b0b29032402130)) = box14457_11_gram20_run32 := by decide +kernel

private theorem box14457_11_gram20_run : box14457_11_gram19_left.bind (run row14457Orientation.signs 43 0x42b0b2904290924092a6a294423142b0b2903240213092a6a294423142b032402130b0924231324021304296b28542318290b84082403240421042b992a6a2302130b9a4a394a094a9743260a9b7ba74b07460436032) = box14457_11_gram20_run32 :=
  run_from_eq row14457Orientation.signs 32 11 0x42b0b2904290924092a6a294423142b0b2903240213092a6a294423142b032402130b0924231324021304296b28542318290b84082403240421042b992a6a2302130b9a4a394a094a9743260a9b7ba74b07460436032 box14457_11_gram20_run0_eq (box14457_11_gram20_run32_eq)

def box14457_11_gram20 : Tree 12 := .close 43 0x42b0b2904290924092a6a294423142b0b2903240213092a6a294423142b032402130b0924231324021304296b28542318290b84082403240421042b992a6a2302130b9a4a394a094a9743260a9b7ba74b07460436032
private theorem box14457_11_gram20_checked : box14457_11_gram20.checkToFrom row14457Orientation.signs (fun _ => false) box14457_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box14457_11_gram20_run (by decide +kernel)

private def box14457_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram19_right.bind (run row14457Orientation.signs 32 0x409290424081423142b08490b2902130321021b992a6b285b0744081b041b8408240a23021304210b9a4a394a094a974b174b074819391438043408142b08490326021304310a9b7b1a77094ba749174b074604360323260))).map Grid.toRows)
private def box14457_11_gram21_run0 : Option (Grid 12) := box14457_11_gram21_run0Rows.map Grid.ofRows
private theorem box14457_11_gram21_run0_eq : (box14457_11_gram19_right.bind (run row14457Orientation.signs 32 0x409290424081423142b08490b2902130321021b992a6b285b0744081b041b8408240a23021304210b9a4a394a094a974b174b074819391438043408142b08490326021304310a9b7b1a77094ba749174b074604360323260)) = box14457_11_gram21_run0 := by decide +kernel

private def box14457_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram21_run0.bind (run row14457Orientation.signs 12 0x409290424081423142b08490b2902130321021b992a6b285))).map Grid.toRows)
private def box14457_11_gram21_run32 : Option (Grid 12) := box14457_11_gram21_run32Rows.map Grid.ofRows
private theorem box14457_11_gram21_run32_eq : (box14457_11_gram21_run0.bind (run row14457Orientation.signs 12 0x409290424081423142b08490b2902130321021b992a6b285)) = box14457_11_gram21_run32 := by decide +kernel

private theorem box14457_11_gram21_run : box14457_11_gram19_right.bind (run row14457Orientation.signs 44 0x409290424081423142b08490b2902130321021b992a6b285b0744081b041b8408240a23021304210b9a4a394a094a974b174b074819391438043408142b08490326021304310a9b7b1a77094ba749174b074604360323260) = box14457_11_gram21_run32 :=
  run_from_eq row14457Orientation.signs 32 12 0x409290424081423142b08490b2902130321021b992a6b285b0744081b041b8408240a23021304210b9a4a394a094a974b174b074819391438043408142b08490326021304310a9b7b1a77094ba749174b074604360323260 box14457_11_gram21_run0_eq (box14457_11_gram21_run32_eq)

def box14457_11_gram21 : Tree 12 := .close 44 0x409290424081423142b08490b2902130321021b992a6b285b0744081b041b8408240a23021304210b9a4a394a094a974b174b074819391438043408142b08490326021304310a9b7b1a77094ba749174b074604360323260
private theorem box14457_11_gram21_checked : box14457_11_gram21.checkToFrom row14457Orientation.signs (fun _ => false) box14457_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box14457_11_gram21_run (by decide +kernel)

def box14457_11_gram19 : Tree 12 := .split 0 0x0 4 7 (-95591168832537) box14457_11_gram20 box14457_11_gram21
private theorem box14457_11_gram19_checked : box14457_11_gram19.checkToFrom row14457Orientation.signs (fun _ => false) box14457_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box14457_11_gram19_run box14457_11_gram19_left_eq box14457_11_gram19_right_eq box14457_11_gram20_checked box14457_11_gram21_checked

private def box14457_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_11_gram18_right.bind (run row14457Orientation.signs 5 0x84738743874184904310))).map Grid.toRows)
private def box14457_11_gram22_run0 : Option (Grid 12) := box14457_11_gram22_run0Rows.map Grid.ofRows
private theorem box14457_11_gram22_run0_eq : (box14457_11_gram18_right.bind (run row14457Orientation.signs 5 0x84738743874184904310)) = box14457_11_gram22_run0 := by decide +kernel

private theorem box14457_11_gram22_run : box14457_11_gram18_right.bind (run row14457Orientation.signs 5 0x84738743874184904310) = box14457_11_gram22_run0 :=
  box14457_11_gram22_run0_eq

def box14457_11_gram22 : Tree 12 := .close 5 0x84738743874184904310
private theorem box14457_11_gram22_checked : box14457_11_gram22.checkToFrom row14457Orientation.signs (fun _ => false) box14457_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box14457_11_gram22_run (by decide +kernel)

def box14457_11_gram18 : Tree 12 := .split 38 0x80434081849043108193914380434081849043104081849081939143804343104081849081939143804343104081849081939143804343104081849081939143804340314310403143104031 4 7 (-82647549891767) box14457_11_gram19 box14457_11_gram22
private theorem box14457_11_gram18_checked : box14457_11_gram18.checkToFrom row14457Orientation.signs (fun _ => false) box14457_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box14457_11_gram18_run box14457_11_gram18_left_eq box14457_11_gram18_right_eq box14457_11_gram19_checked box14457_11_gram22_checked

def box14457_11_gram14 : Tree 12 := .split 6 0x4310a8b7ba7440818490b840 3 4 (84402190861067) box14457_11_gram15 box14457_11_gram18
private theorem box14457_11_gram14_checked : box14457_11_gram14.checkToFrom row14457Orientation.signs (fun _ => false) box14457_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box14457_11_gram14_run box14457_11_gram14_left_eq box14457_11_gram14_right_eq box14457_11_gram15_checked box14457_11_gram18_checked

def box14457_11_gram0 : Tree 12 := .split 7 0xb097b041b697b19743814081a071 4 7 (-108534787773307) box14457_11_gram1 box14457_11_gram14
private theorem box14457_11_gram0_checked : box14457_11_gram0.checkToFrom row14457Orientation.signs (fun _ => false) box14457_11_start = true :=
  Tree.checkToFrom_split_eq box14457_11_gram0_run box14457_11_gram0_left_eq box14457_11_gram0_right_eq box14457_11_gram1_checked box14457_11_gram14_checked

def box14457_11 : CoherenceTree 12 := .box box14457_11_gram0

theorem box14457_11_checked : box14457_11.withAngles row14457Pattern row14457Orientation.signs row14457Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14457Pattern) (s := row14457Orientation.signs) (cuts := row14457Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box14457_11_gram0)
    box14457_11_start_eq box14457_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
