module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13233 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13233_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13233Pattern row13233Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box13233_2_start : Option (Grid 12) := box13233_2_startRows.map Grid.ofRows
private theorem box13233_2_start_eq : (some (angleStart row13233Pattern row13233Cuts (204526754952379, 204896190859312))) = box13233_2_start := by decide +kernel

private def box13233_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_2_start.bind (run row13233Orientation.signs 5 0xa971b741b041b1979174))).map Grid.toRows)
private def box13233_2_gram0_run0 : Option (Grid 12) := box13233_2_gram0_run0Rows.map Grid.ofRows
private theorem box13233_2_gram0_run0_eq : (box13233_2_start.bind (run row13233Orientation.signs 5 0xa971b741b041b1979174)) = box13233_2_gram0_run0 := by decide +kernel

private theorem box13233_2_gram0_run : box13233_2_start.bind (run row13233Orientation.signs 5 0xa971b741b041b1979174) = box13233_2_gram0_run0 :=
  box13233_2_gram0_run0_eq

private def box13233_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_2_gram0_run0 0 0 4 8 (110324860391599) false).map Grid.toRows)
private def box13233_2_gram0_left : Option (Grid 12) := box13233_2_gram0_leftRows.map Grid.ofRows
private theorem box13233_2_gram0_left_eq : splitChild? row13233Orientation.signs box13233_2_gram0_run0 0 0 4 8 (110324860391599) false = box13233_2_gram0_left := by decide +kernel

private def box13233_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_2_gram0_run0 0 0 4 8 (110324860391599) true).map Grid.toRows)
private def box13233_2_gram0_right : Option (Grid 12) := box13233_2_gram0_rightRows.map Grid.ofRows
private theorem box13233_2_gram0_right_eq : splitChild? row13233Orientation.signs box13233_2_gram0_run0 0 0 4 8 (110324860391599) true = box13233_2_gram0_right := by decide +kernel

private def box13233_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_2_gram0_left.bind (run row13233Orientation.signs 13 0x8374748343104031431043878473403143104031431040314387))).map Grid.toRows)
private def box13233_2_gram1_run0 : Option (Grid 12) := box13233_2_gram1_run0Rows.map Grid.ofRows
private theorem box13233_2_gram1_run0_eq : (box13233_2_gram0_left.bind (run row13233Orientation.signs 13 0x8374748343104031431043878473403143104031431040314387)) = box13233_2_gram1_run0 := by decide +kernel

private theorem box13233_2_gram1_run : box13233_2_gram0_left.bind (run row13233Orientation.signs 13 0x8374748343104031431043878473403143104031431040314387) = box13233_2_gram1_run0 :=
  box13233_2_gram1_run0_eq

def box13233_2_gram1 : Tree 12 := .close 13 0x8374748343104031431043878473403143104031431040314387
private theorem box13233_2_gram1_checked : box13233_2_gram1.checkToFrom row13233Orientation.signs (fun _ => false) box13233_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box13233_2_gram1_run (by decide +kernel)

private def box13233_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_2_gram0_right.bind (run row13233Orientation.signs 2 0x64a8a894))).map Grid.toRows)
private def box13233_2_gram2_run0 : Option (Grid 12) := box13233_2_gram2_run0Rows.map Grid.ofRows
private theorem box13233_2_gram2_run0_eq : (box13233_2_gram0_right.bind (run row13233Orientation.signs 2 0x64a8a894)) = box13233_2_gram2_run0 := by decide +kernel

private theorem box13233_2_gram2_run : box13233_2_gram0_right.bind (run row13233Orientation.signs 2 0x64a8a894) = box13233_2_gram2_run0 :=
  box13233_2_gram2_run0_eq

private def box13233_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_2_gram2_run0 0 0 8 10 (-64803171834305) false).map Grid.toRows)
private def box13233_2_gram2_left : Option (Grid 12) := box13233_2_gram2_leftRows.map Grid.ofRows
private theorem box13233_2_gram2_left_eq : splitChild? row13233Orientation.signs box13233_2_gram2_run0 0 0 8 10 (-64803171834305) false = box13233_2_gram2_left := by decide +kernel

private def box13233_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_2_gram2_run0 0 0 8 10 (-64803171834305) true).map Grid.toRows)
private def box13233_2_gram2_right : Option (Grid 12) := box13233_2_gram2_rightRows.map Grid.ofRows
private theorem box13233_2_gram2_right_eq : splitChild? row13233Orientation.signs box13233_2_gram2_run0 0 0 8 10 (-64803171834305) true = box13233_2_gram2_right := by decide +kernel

private def box13233_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_2_gram2_left.bind (run row13233Orientation.signs 9 0x843184ba43b8b3a8b8a7b3a781a7a387b8a4))).map Grid.toRows)
private def box13233_2_gram3_run0 : Option (Grid 12) := box13233_2_gram3_run0Rows.map Grid.ofRows
private theorem box13233_2_gram3_run0_eq : (box13233_2_gram2_left.bind (run row13233Orientation.signs 9 0x843184ba43b8b3a8b8a7b3a781a7a387b8a4)) = box13233_2_gram3_run0 := by decide +kernel

private theorem box13233_2_gram3_run : box13233_2_gram2_left.bind (run row13233Orientation.signs 9 0x843184ba43b8b3a8b8a7b3a781a7a387b8a4) = box13233_2_gram3_run0 :=
  box13233_2_gram3_run0_eq

def box13233_2_gram3 : Tree 12 := .close 9 0x843184ba43b8b3a8b8a7b3a781a7a387b8a4
private theorem box13233_2_gram3_checked : box13233_2_gram3.checkToFrom row13233Orientation.signs (fun _ => false) box13233_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box13233_2_gram3_run (by decide +kernel)

private def box13233_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_2_gram2_right.bind (run row13233Orientation.signs 2 0x84baa387))).map Grid.toRows)
private def box13233_2_gram4_run0 : Option (Grid 12) := box13233_2_gram4_run0Rows.map Grid.ofRows
private theorem box13233_2_gram4_run0_eq : (box13233_2_gram2_right.bind (run row13233Orientation.signs 2 0x84baa387)) = box13233_2_gram4_run0 := by decide +kernel

private theorem box13233_2_gram4_run : box13233_2_gram2_right.bind (run row13233Orientation.signs 2 0x84baa387) = box13233_2_gram4_run0 :=
  box13233_2_gram4_run0_eq

private def box13233_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_2_gram4_run0 0 0 4 8 (144232223026741) false).map Grid.toRows)
private def box13233_2_gram4_left : Option (Grid 12) := box13233_2_gram4_leftRows.map Grid.ofRows
private theorem box13233_2_gram4_left_eq : splitChild? row13233Orientation.signs box13233_2_gram4_run0 0 0 4 8 (144232223026741) false = box13233_2_gram4_left := by decide +kernel

private def box13233_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_2_gram4_run0 0 0 4 8 (144232223026741) true).map Grid.toRows)
private def box13233_2_gram4_right : Option (Grid 12) := box13233_2_gram4_rightRows.map Grid.ofRows
private theorem box13233_2_gram4_right_eq : splitChild? row13233Orientation.signs box13233_2_gram4_run0 0 0 4 8 (144232223026741) true = box13233_2_gram4_right := by decide +kernel

private def box13233_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_2_gram4_left.bind (run row13233Orientation.signs 2 0x86948194))).map Grid.toRows)
private def box13233_2_gram5_run0 : Option (Grid 12) := box13233_2_gram5_run0Rows.map Grid.ofRows
private theorem box13233_2_gram5_run0_eq : (box13233_2_gram4_left.bind (run row13233Orientation.signs 2 0x86948194)) = box13233_2_gram5_run0 := by decide +kernel

private theorem box13233_2_gram5_run : box13233_2_gram4_left.bind (run row13233Orientation.signs 2 0x86948194) = box13233_2_gram5_run0 :=
  box13233_2_gram5_run0_eq

private def box13233_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_2_gram5_run0 0 0 8 10 (-40278350879096) false).map Grid.toRows)
private def box13233_2_gram5_left : Option (Grid 12) := box13233_2_gram5_leftRows.map Grid.ofRows
private theorem box13233_2_gram5_left_eq : splitChild? row13233Orientation.signs box13233_2_gram5_run0 0 0 8 10 (-40278350879096) false = box13233_2_gram5_left := by decide +kernel

private def box13233_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_2_gram5_run0 0 0 8 10 (-40278350879096) true).map Grid.toRows)
private def box13233_2_gram5_right : Option (Grid 12) := box13233_2_gram5_rightRows.map Grid.ofRows
private theorem box13233_2_gram5_right_eq : splitChild? row13233Orientation.signs box13233_2_gram5_run0 0 0 8 10 (-40278350879096) true = box13233_2_gram5_right := by decide +kernel

private def box13233_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_2_gram5_left.bind (run row13233Orientation.signs 3 0xa831a38781a4))).map Grid.toRows)
private def box13233_2_gram6_run0 : Option (Grid 12) := box13233_2_gram6_run0Rows.map Grid.ofRows
private theorem box13233_2_gram6_run0_eq : (box13233_2_gram5_left.bind (run row13233Orientation.signs 3 0xa831a38781a4)) = box13233_2_gram6_run0 := by decide +kernel

private theorem box13233_2_gram6_run : box13233_2_gram5_left.bind (run row13233Orientation.signs 3 0xa831a38781a4) = box13233_2_gram6_run0 :=
  box13233_2_gram6_run0_eq

def box13233_2_gram6 : Tree 12 := .close 3 0xa831a38781a4
private theorem box13233_2_gram6_checked : box13233_2_gram6.checkToFrom row13233Orientation.signs (fun _ => false) box13233_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box13233_2_gram6_run (by decide +kernel)

private def box13233_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_2_gram5_right.bind (run row13233Orientation.signs 15 0x40314310a081a041904140314381637161a8619481a386b9a387b385b8a4))).map Grid.toRows)
private def box13233_2_gram7_run0 : Option (Grid 12) := box13233_2_gram7_run0Rows.map Grid.ofRows
private theorem box13233_2_gram7_run0_eq : (box13233_2_gram5_right.bind (run row13233Orientation.signs 15 0x40314310a081a041904140314381637161a8619481a386b9a387b385b8a4)) = box13233_2_gram7_run0 := by decide +kernel

private theorem box13233_2_gram7_run : box13233_2_gram5_right.bind (run row13233Orientation.signs 15 0x40314310a081a041904140314381637161a8619481a386b9a387b385b8a4) = box13233_2_gram7_run0 :=
  box13233_2_gram7_run0_eq

private def box13233_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_2_gram7_run0 0 0 4 8 (127278541709170) false).map Grid.toRows)
private def box13233_2_gram7_left : Option (Grid 12) := box13233_2_gram7_leftRows.map Grid.ofRows
private theorem box13233_2_gram7_left_eq : splitChild? row13233Orientation.signs box13233_2_gram7_run0 0 0 4 8 (127278541709170) false = box13233_2_gram7_left := by decide +kernel

private def box13233_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_2_gram7_run0 0 0 4 8 (127278541709170) true).map Grid.toRows)
private def box13233_2_gram7_right : Option (Grid 12) := box13233_2_gram7_rightRows.map Grid.ofRows
private theorem box13233_2_gram7_right_eq : splitChild? row13233Orientation.signs box13233_2_gram7_run0 0 0 4 8 (127278541709170) true = box13233_2_gram7_right := by decide +kernel

private def box13233_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_2_gram7_left.bind (run row13233Orientation.signs 19 0xa096a086a0b4908460848041403186b964a843a8b096b086b9a4b8a4a9849084608440314310))).map Grid.toRows)
private def box13233_2_gram8_run0 : Option (Grid 12) := box13233_2_gram8_run0Rows.map Grid.ofRows
private theorem box13233_2_gram8_run0_eq : (box13233_2_gram7_left.bind (run row13233Orientation.signs 19 0xa096a086a0b4908460848041403186b964a843a8b096b086b9a4b8a4a9849084608440314310)) = box13233_2_gram8_run0 := by decide +kernel

private theorem box13233_2_gram8_run : box13233_2_gram7_left.bind (run row13233Orientation.signs 19 0xa096a086a0b4908460848041403186b964a843a8b096b086b9a4b8a4a9849084608440314310) = box13233_2_gram8_run0 :=
  box13233_2_gram8_run0_eq

def box13233_2_gram8 : Tree 12 := .close 19 0xa096a086a0b4908460848041403186b964a843a8b096b086b9a4b8a4a9849084608440314310
private theorem box13233_2_gram8_checked : box13233_2_gram8.checkToFrom row13233Orientation.signs (fun _ => false) box13233_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box13233_2_gram8_run (by decide +kernel)

private def box13233_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_2_gram7_right.bind (run row13233Orientation.signs 19 0xa9616180613086b963b9b3a860a8b9a4b8a481a4a98493849184a08460848143438180414310))).map Grid.toRows)
private def box13233_2_gram9_run0 : Option (Grid 12) := box13233_2_gram9_run0Rows.map Grid.ofRows
private theorem box13233_2_gram9_run0_eq : (box13233_2_gram7_right.bind (run row13233Orientation.signs 19 0xa9616180613086b963b9b3a860a8b9a4b8a481a4a98493849184a08460848143438180414310)) = box13233_2_gram9_run0 := by decide +kernel

private theorem box13233_2_gram9_run : box13233_2_gram7_right.bind (run row13233Orientation.signs 19 0xa9616180613086b963b9b3a860a8b9a4b8a481a4a98493849184a08460848143438180414310) = box13233_2_gram9_run0 :=
  box13233_2_gram9_run0_eq

def box13233_2_gram9 : Tree 12 := .close 19 0xa9616180613086b963b9b3a860a8b9a4b8a481a4a98493849184a08460848143438180414310
private theorem box13233_2_gram9_checked : box13233_2_gram9.checkToFrom row13233Orientation.signs (fun _ => false) box13233_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box13233_2_gram9_run (by decide +kernel)

def box13233_2_gram7 : Tree 12 := .split 15 0x40314310a081a041904140314381637161a8619481a386b9a387b385b8a4 4 8 (127278541709170) box13233_2_gram8 box13233_2_gram9
private theorem box13233_2_gram7_checked : box13233_2_gram7.checkToFrom row13233Orientation.signs (fun _ => false) box13233_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box13233_2_gram7_run box13233_2_gram7_left_eq box13233_2_gram7_right_eq box13233_2_gram8_checked box13233_2_gram9_checked

def box13233_2_gram5 : Tree 12 := .split 2 0x86948194 8 10 (-40278350879096) box13233_2_gram6 box13233_2_gram7
private theorem box13233_2_gram5_checked : box13233_2_gram5.checkToFrom row13233Orientation.signs (fun _ => false) box13233_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box13233_2_gram5_run box13233_2_gram5_left_eq box13233_2_gram5_right_eq box13233_2_gram6_checked box13233_2_gram7_checked

private def box13233_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_2_gram4_right.bind (run row13233Orientation.signs 32 0x409890a680948043a971a0314031431060a890a6a3b54385a0b4608491745483a18371838143a971b341a031403143106498b0864385b1a4a183a0419041403186b964a8548743874385b8a481a4a984a58475845483))).map Grid.toRows)
private def box13233_2_gram10_run0 : Option (Grid 12) := box13233_2_gram10_run0Rows.map Grid.ofRows
private theorem box13233_2_gram10_run0_eq : (box13233_2_gram4_right.bind (run row13233Orientation.signs 32 0x409890a680948043a971a0314031431060a890a6a3b54385a0b4608491745483a18371838143a971b341a031403143106498b0864385b1a4a183a0419041403186b964a8548743874385b8a481a4a984a58475845483)) = box13233_2_gram10_run0 := by decide +kernel

private def box13233_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_2_gram10_run0.bind (run row13233Orientation.signs 11 0x409890a680948043a971a0314031431060a890a6a3b5))).map Grid.toRows)
private def box13233_2_gram10_run32 : Option (Grid 12) := box13233_2_gram10_run32Rows.map Grid.ofRows
private theorem box13233_2_gram10_run32_eq : (box13233_2_gram10_run0.bind (run row13233Orientation.signs 11 0x409890a680948043a971a0314031431060a890a6a3b5)) = box13233_2_gram10_run32 := by decide +kernel

private theorem box13233_2_gram10_run : box13233_2_gram4_right.bind (run row13233Orientation.signs 43 0x409890a680948043a971a0314031431060a890a6a3b54385a0b4608491745483a18371838143a971b341a031403143106498b0864385b1a4a183a0419041403186b964a8548743874385b8a481a4a984a58475845483) = box13233_2_gram10_run32 :=
  run_from_eq row13233Orientation.signs 32 11 0x409890a680948043a971a0314031431060a890a6a3b54385a0b4608491745483a18371838143a971b341a031403143106498b0864385b1a4a183a0419041403186b964a8548743874385b8a481a4a984a58475845483 box13233_2_gram10_run0_eq (box13233_2_gram10_run32_eq)

def box13233_2_gram10 : Tree 12 := .close 43 0x409890a680948043a971a0314031431060a890a6a3b54385a0b4608491745483a18371838143a971b341a031403143106498b0864385b1a4a183a0419041403186b964a8548743874385b8a481a4a984a58475845483
private theorem box13233_2_gram10_checked : box13233_2_gram10.checkToFrom row13233Orientation.signs (fun _ => false) box13233_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box13233_2_gram10_run (by decide +kernel)

def box13233_2_gram4 : Tree 12 := .split 2 0x84baa387 4 8 (144232223026741) box13233_2_gram5 box13233_2_gram10
private theorem box13233_2_gram4_checked : box13233_2_gram4.checkToFrom row13233Orientation.signs (fun _ => false) box13233_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box13233_2_gram4_run box13233_2_gram4_left_eq box13233_2_gram4_right_eq box13233_2_gram5_checked box13233_2_gram10_checked

def box13233_2_gram2 : Tree 12 := .split 2 0x64a8a894 8 10 (-64803171834305) box13233_2_gram3 box13233_2_gram4
private theorem box13233_2_gram2_checked : box13233_2_gram2.checkToFrom row13233Orientation.signs (fun _ => false) box13233_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box13233_2_gram2_run box13233_2_gram2_left_eq box13233_2_gram2_right_eq box13233_2_gram3_checked box13233_2_gram4_checked

def box13233_2_gram0 : Tree 12 := .split 5 0xa971b741b041b1979174 4 8 (110324860391599) box13233_2_gram1 box13233_2_gram2
private theorem box13233_2_gram0_checked : box13233_2_gram0.checkToFrom row13233Orientation.signs (fun _ => false) box13233_2_start = true :=
  Tree.checkToFrom_split_eq box13233_2_gram0_run box13233_2_gram0_left_eq box13233_2_gram0_right_eq box13233_2_gram1_checked box13233_2_gram2_checked

def box13233_2 : CoherenceTree 12 := .box box13233_2_gram0

theorem box13233_2_checked : box13233_2.withAngles row13233Pattern row13233Orientation.signs row13233Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13233Pattern) (s := row13233Orientation.signs) (cuts := row13233Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box13233_2_gram0)
    box13233_2_start_eq box13233_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
