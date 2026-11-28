module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27660 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27660_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27660Pattern row27660Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27660_5_start : Option (Grid 12) := box27660_5_startRows.map Grid.ofRows
private theorem box27660_5_start_eq : (some (angleStart row27660Pattern row27660Cuts (205635062673177, 206004498580110))) = box27660_5_start := by decide +kernel

private def box27660_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_start.bind (run row27660Orientation.signs 4 0xb398b5a285315021))).map Grid.toRows)
private def box27660_5_gram0_run0 : Option (Grid 12) := box27660_5_gram0_run0Rows.map Grid.ofRows
private theorem box27660_5_gram0_run0_eq : (box27660_5_start.bind (run row27660Orientation.signs 4 0xb398b5a285315021)) = box27660_5_gram0_run0 := by decide +kernel

private theorem box27660_5_gram0_run : box27660_5_start.bind (run row27660Orientation.signs 4 0xb398b5a285315021) = box27660_5_gram0_run0 :=
  box27660_5_gram0_run0_eq

private def box27660_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram0_run0 0 0 1 7 (-112494026408898) false).map Grid.toRows)
private def box27660_5_gram0_left : Option (Grid 12) := box27660_5_gram0_leftRows.map Grid.ofRows
private theorem box27660_5_gram0_left_eq : splitChild? row27660Orientation.signs box27660_5_gram0_run0 0 0 1 7 (-112494026408898) false = box27660_5_gram0_left := by decide +kernel

private def box27660_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram0_run0 0 0 1 7 (-112494026408898) true).map Grid.toRows)
private def box27660_5_gram0_right : Option (Grid 12) := box27660_5_gram0_rightRows.map Grid.ofRows
private theorem box27660_5_gram0_right_eq : splitChild? row27660Orientation.signs box27660_5_gram0_run0 0 0 1 7 (-112494026408898) true = box27660_5_gram0_right := by decide +kernel

private def box27660_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram0_left.bind (run row27660Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27660_5_gram1_run0 : Option (Grid 12) := box27660_5_gram1_run0Rows.map Grid.ofRows
private theorem box27660_5_gram1_run0_eq : (box27660_5_gram0_left.bind (run row27660Orientation.signs 1 0x9174)) = box27660_5_gram1_run0 := by decide +kernel

private theorem box27660_5_gram1_run : box27660_5_gram0_left.bind (run row27660Orientation.signs 1 0x9174) = box27660_5_gram1_run0 :=
  box27660_5_gram1_run0_eq

private def box27660_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram1_run0 0 0 3 4 (127459561297800) false).map Grid.toRows)
private def box27660_5_gram1_left : Option (Grid 12) := box27660_5_gram1_leftRows.map Grid.ofRows
private theorem box27660_5_gram1_left_eq : splitChild? row27660Orientation.signs box27660_5_gram1_run0 0 0 3 4 (127459561297800) false = box27660_5_gram1_left := by decide +kernel

private def box27660_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram1_run0 0 0 3 4 (127459561297800) true).map Grid.toRows)
private def box27660_5_gram1_right : Option (Grid 12) := box27660_5_gram1_rightRows.map Grid.ofRows
private theorem box27660_5_gram1_right_eq : splitChild? row27660Orientation.signs box27660_5_gram1_run0 0 0 3 4 (127459561297800) true = box27660_5_gram1_right := by decide +kernel

private def box27660_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram1_left.bind (run row27660Orientation.signs 32 0xb23132b0218082708740b2308230b3103210b17580b470b47194b384b184b084b074b193b983b183b083b543914380434381408184902150b384819391438043))).map Grid.toRows)
private def box27660_5_gram2_run0 : Option (Grid 12) := box27660_5_gram2_run0Rows.map Grid.ofRows
private theorem box27660_5_gram2_run0_eq : (box27660_5_gram1_left.bind (run row27660Orientation.signs 32 0xb23132b0218082708740b2308230b3103210b17580b470b47194b384b184b084b074b193b983b183b083b543914380434381408184902150b384819391438043)) = box27660_5_gram2_run0 := by decide +kernel

private theorem box27660_5_gram2_run : box27660_5_gram1_left.bind (run row27660Orientation.signs 32 0xb23132b0218082708740b2308230b3103210b17580b470b47194b384b184b084b074b193b983b183b083b543914380434381408184902150b384819391438043) = box27660_5_gram2_run0 :=
  box27660_5_gram2_run0_eq

def box27660_5_gram2 : Tree 12 := .close 32 0xb23132b0218082708740b2308230b3103210b17580b470b47194b384b184b084b074b193b983b183b083b543914380434381408184902150b384819391438043
private theorem box27660_5_gram2_checked : box27660_5_gram2.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box27660_5_gram2_run (by decide +kernel)

private theorem box27660_5_gram3_run : box27660_5_gram1_right.bind (run row27660Orientation.signs 0 0x0) = box27660_5_gram1_right :=
  run_from_zero row27660Orientation.signs 0 box27660_5_gram1_right

private def box27660_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram1_right 0 0 1 7 (-159249262494504) false).map Grid.toRows)
private def box27660_5_gram3_left : Option (Grid 12) := box27660_5_gram3_leftRows.map Grid.ofRows
private theorem box27660_5_gram3_left_eq : splitChild? row27660Orientation.signs box27660_5_gram1_right 0 0 1 7 (-159249262494504) false = box27660_5_gram3_left := by decide +kernel

private def box27660_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram1_right 0 0 1 7 (-159249262494504) true).map Grid.toRows)
private def box27660_5_gram3_right : Option (Grid 12) := box27660_5_gram3_rightRows.map Grid.ofRows
private theorem box27660_5_gram3_right_eq : splitChild? row27660Orientation.signs box27660_5_gram1_right 0 0 1 7 (-159249262494504) true = box27660_5_gram3_right := by decide +kernel

private theorem box27660_5_gram4_run : box27660_5_gram3_left.bind (run row27660Orientation.signs 0 0x0) = box27660_5_gram3_left :=
  run_from_zero row27660Orientation.signs 0 box27660_5_gram3_left

private def box27660_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram3_left 0 0 3 4 (166732029938955) false).map Grid.toRows)
private def box27660_5_gram4_left : Option (Grid 12) := box27660_5_gram4_leftRows.map Grid.ofRows
private theorem box27660_5_gram4_left_eq : splitChild? row27660Orientation.signs box27660_5_gram3_left 0 0 3 4 (166732029938955) false = box27660_5_gram4_left := by decide +kernel

private def box27660_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram3_left 0 0 3 4 (166732029938955) true).map Grid.toRows)
private def box27660_5_gram4_right : Option (Grid 12) := box27660_5_gram4_rightRows.map Grid.ofRows
private theorem box27660_5_gram4_right_eq : splitChild? row27660Orientation.signs box27660_5_gram3_left 0 0 3 4 (166732029938955) true = box27660_5_gram4_right := by decide +kernel

private def box27660_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram4_left.bind (run row27660Orientation.signs 13 0x80b780b4b084b054b07380435471874173417140b07470414031))).map Grid.toRows)
private def box27660_5_gram5_run0 : Option (Grid 12) := box27660_5_gram5_run0Rows.map Grid.ofRows
private theorem box27660_5_gram5_run0_eq : (box27660_5_gram4_left.bind (run row27660Orientation.signs 13 0x80b780b4b084b054b07380435471874173417140b07470414031)) = box27660_5_gram5_run0 := by decide +kernel

private theorem box27660_5_gram5_run : box27660_5_gram4_left.bind (run row27660Orientation.signs 13 0x80b780b4b084b054b07380435471874173417140b07470414031) = box27660_5_gram5_run0 :=
  box27660_5_gram5_run0_eq

def box27660_5_gram5 : Tree 12 := .close 13 0x80b780b4b084b054b07380435471874173417140b07470414031
private theorem box27660_5_gram5_checked : box27660_5_gram5.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box27660_5_gram5_run (by decide +kernel)

private def box27660_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram4_right.bind (run row27660Orientation.signs 4 0x8493914370414031))).map Grid.toRows)
private def box27660_5_gram6_run0 : Option (Grid 12) := box27660_5_gram6_run0Rows.map Grid.ofRows
private theorem box27660_5_gram6_run0_eq : (box27660_5_gram4_right.bind (run row27660Orientation.signs 4 0x8493914370414031)) = box27660_5_gram6_run0 := by decide +kernel

private theorem box27660_5_gram6_run : box27660_5_gram4_right.bind (run row27660Orientation.signs 4 0x8493914370414031) = box27660_5_gram6_run0 :=
  box27660_5_gram6_run0_eq

private def box27660_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram6_run0 0 0 1 7 (-182626880537307) false).map Grid.toRows)
private def box27660_5_gram6_left : Option (Grid 12) := box27660_5_gram6_leftRows.map Grid.ofRows
private theorem box27660_5_gram6_left_eq : splitChild? row27660Orientation.signs box27660_5_gram6_run0 0 0 1 7 (-182626880537307) false = box27660_5_gram6_left := by decide +kernel

private def box27660_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram6_run0 0 0 1 7 (-182626880537307) true).map Grid.toRows)
private def box27660_5_gram6_right : Option (Grid 12) := box27660_5_gram6_rightRows.map Grid.ofRows
private theorem box27660_5_gram6_right_eq : splitChild? row27660Orientation.signs box27660_5_gram6_run0 0 0 1 7 (-182626880537307) true = box27660_5_gram6_right := by decide +kernel

private def box27660_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram6_left.bind (run row27660Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27660_5_gram7_run0 : Option (Grid 12) := box27660_5_gram7_run0Rows.map Grid.ofRows
private theorem box27660_5_gram7_run0_eq : (box27660_5_gram6_left.bind (run row27660Orientation.signs 1 0x7210)) = box27660_5_gram7_run0 := by decide +kernel

private theorem box27660_5_gram7_run : box27660_5_gram6_left.bind (run row27660Orientation.signs 1 0x7210) = box27660_5_gram7_run0 :=
  box27660_5_gram7_run0_eq

def box27660_5_gram7 : Tree 12 := .close 1 0x7210
private theorem box27660_5_gram7_checked : box27660_5_gram7.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box27660_5_gram7_run (by decide +kernel)

private def box27660_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram6_right.bind (run row27660Orientation.signs 21 0x2185817585b4b5845481825185b782b721978793b5a2974073b8b354b254425185415341547187417341))).map Grid.toRows)
private def box27660_5_gram8_run0 : Option (Grid 12) := box27660_5_gram8_run0Rows.map Grid.ofRows
private theorem box27660_5_gram8_run0_eq : (box27660_5_gram6_right.bind (run row27660Orientation.signs 21 0x2185817585b4b5845481825185b782b721978793b5a2974073b8b354b254425185415341547187417341)) = box27660_5_gram8_run0 := by decide +kernel

private theorem box27660_5_gram8_run : box27660_5_gram6_right.bind (run row27660Orientation.signs 21 0x2185817585b4b5845481825185b782b721978793b5a2974073b8b354b254425185415341547187417341) = box27660_5_gram8_run0 :=
  box27660_5_gram8_run0_eq

def box27660_5_gram8 : Tree 12 := .close 21 0x2185817585b4b5845481825185b782b721978793b5a2974073b8b354b254425185415341547187417341
private theorem box27660_5_gram8_checked : box27660_5_gram8.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box27660_5_gram8_run (by decide +kernel)

def box27660_5_gram6 : Tree 12 := .split 4 0x8493914370414031 1 7 (-182626880537307) box27660_5_gram7 box27660_5_gram8
private theorem box27660_5_gram6_checked : box27660_5_gram6.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box27660_5_gram6_run box27660_5_gram6_left_eq box27660_5_gram6_right_eq box27660_5_gram7_checked box27660_5_gram8_checked

def box27660_5_gram4 : Tree 12 := .split 0 0x0 3 4 (166732029938955) box27660_5_gram5 box27660_5_gram6
private theorem box27660_5_gram4_checked : box27660_5_gram4.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box27660_5_gram4_run box27660_5_gram4_left_eq box27660_5_gram4_right_eq box27660_5_gram5_checked box27660_5_gram6_checked

private def box27660_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram3_right.bind (run row27660Orientation.signs 1 0xb175))).map Grid.toRows)
private def box27660_5_gram9_run0 : Option (Grid 12) := box27660_5_gram9_run0Rows.map Grid.ofRows
private theorem box27660_5_gram9_run0_eq : (box27660_5_gram3_right.bind (run row27660Orientation.signs 1 0xb175)) = box27660_5_gram9_run0 := by decide +kernel

private theorem box27660_5_gram9_run : box27660_5_gram3_right.bind (run row27660Orientation.signs 1 0xb175) = box27660_5_gram9_run0 :=
  box27660_5_gram9_run0_eq

private def box27660_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram9_run0 0 0 3 4 (166732029938955) false).map Grid.toRows)
private def box27660_5_gram9_left : Option (Grid 12) := box27660_5_gram9_leftRows.map Grid.ofRows
private theorem box27660_5_gram9_left_eq : splitChild? row27660Orientation.signs box27660_5_gram9_run0 0 0 3 4 (166732029938955) false = box27660_5_gram9_left := by decide +kernel

private def box27660_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram9_run0 0 0 3 4 (166732029938955) true).map Grid.toRows)
private def box27660_5_gram9_right : Option (Grid 12) := box27660_5_gram9_rightRows.map Grid.ofRows
private theorem box27660_5_gram9_right_eq : splitChild? row27660Orientation.signs box27660_5_gram9_run0 0 0 3 4 (166732029938955) true = box27660_5_gram9_right := by decide +kernel

private def box27660_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram9_left.bind (run row27660Orientation.signs 8 0x50212150819391408493914380434031))).map Grid.toRows)
private def box27660_5_gram10_run0 : Option (Grid 12) := box27660_5_gram10_run0Rows.map Grid.ofRows
private theorem box27660_5_gram10_run0_eq : (box27660_5_gram9_left.bind (run row27660Orientation.signs 8 0x50212150819391408493914380434031)) = box27660_5_gram10_run0 := by decide +kernel

private theorem box27660_5_gram10_run : box27660_5_gram9_left.bind (run row27660Orientation.signs 8 0x50212150819391408493914380434031) = box27660_5_gram10_run0 :=
  box27660_5_gram10_run0_eq

private def box27660_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram10_run0 0 0 1 7 (-135871644451701) false).map Grid.toRows)
private def box27660_5_gram10_left : Option (Grid 12) := box27660_5_gram10_leftRows.map Grid.ofRows
private theorem box27660_5_gram10_left_eq : splitChild? row27660Orientation.signs box27660_5_gram10_run0 0 0 1 7 (-135871644451701) false = box27660_5_gram10_left := by decide +kernel

private def box27660_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram10_run0 0 0 1 7 (-135871644451701) true).map Grid.toRows)
private def box27660_5_gram10_right : Option (Grid 12) := box27660_5_gram10_rightRows.map Grid.ofRows
private theorem box27660_5_gram10_right_eq : splitChild? row27660Orientation.signs box27660_5_gram10_run0 0 0 1 7 (-135871644451701) true = box27660_5_gram10_right := by decide +kernel

private def box27660_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram10_left.bind (run row27660Orientation.signs 8 0x80b4b084b054b0735471b07173417041))).map Grid.toRows)
private def box27660_5_gram11_run0 : Option (Grid 12) := box27660_5_gram11_run0Rows.map Grid.ofRows
private theorem box27660_5_gram11_run0_eq : (box27660_5_gram10_left.bind (run row27660Orientation.signs 8 0x80b4b084b054b0735471b07173417041)) = box27660_5_gram11_run0 := by decide +kernel

private theorem box27660_5_gram11_run : box27660_5_gram10_left.bind (run row27660Orientation.signs 8 0x80b4b084b054b0735471b07173417041) = box27660_5_gram11_run0 :=
  box27660_5_gram11_run0_eq

def box27660_5_gram11 : Tree 12 := .close 8 0x80b4b084b054b0735471b07173417041
private theorem box27660_5_gram11_checked : box27660_5_gram11.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box27660_5_gram11_run (by decide +kernel)

private def box27660_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram10_right.bind (run row27660Orientation.signs 8 0x85b78541b540b0735471874173417041))).map Grid.toRows)
private def box27660_5_gram12_run0 : Option (Grid 12) := box27660_5_gram12_run0Rows.map Grid.ofRows
private theorem box27660_5_gram12_run0_eq : (box27660_5_gram10_right.bind (run row27660Orientation.signs 8 0x85b78541b540b0735471874173417041)) = box27660_5_gram12_run0 := by decide +kernel

private theorem box27660_5_gram12_run : box27660_5_gram10_right.bind (run row27660Orientation.signs 8 0x85b78541b540b0735471874173417041) = box27660_5_gram12_run0 :=
  box27660_5_gram12_run0_eq

def box27660_5_gram12 : Tree 12 := .close 8 0x85b78541b540b0735471874173417041
private theorem box27660_5_gram12_checked : box27660_5_gram12.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box27660_5_gram12_run (by decide +kernel)

def box27660_5_gram10 : Tree 12 := .split 8 0x50212150819391408493914380434031 1 7 (-135871644451701) box27660_5_gram11 box27660_5_gram12
private theorem box27660_5_gram10_checked : box27660_5_gram10.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box27660_5_gram10_run box27660_5_gram10_left_eq box27660_5_gram10_right_eq box27660_5_gram11_checked box27660_5_gram12_checked

private def box27660_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram9_right.bind (run row27660Orientation.signs 3 0x918484934031))).map Grid.toRows)
private def box27660_5_gram13_run0 : Option (Grid 12) := box27660_5_gram13_run0Rows.map Grid.ofRows
private theorem box27660_5_gram13_run0_eq : (box27660_5_gram9_right.bind (run row27660Orientation.signs 3 0x918484934031)) = box27660_5_gram13_run0 := by decide +kernel

private theorem box27660_5_gram13_run : box27660_5_gram9_right.bind (run row27660Orientation.signs 3 0x918484934031) = box27660_5_gram13_run0 :=
  box27660_5_gram13_run0_eq

private def box27660_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram13_run0 0 0 1 7 (-135871644451701) false).map Grid.toRows)
private def box27660_5_gram13_left : Option (Grid 12) := box27660_5_gram13_leftRows.map Grid.ofRows
private theorem box27660_5_gram13_left_eq : splitChild? row27660Orientation.signs box27660_5_gram13_run0 0 0 1 7 (-135871644451701) false = box27660_5_gram13_left := by decide +kernel

private def box27660_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram13_run0 0 0 1 7 (-135871644451701) true).map Grid.toRows)
private def box27660_5_gram13_right : Option (Grid 12) := box27660_5_gram13_rightRows.map Grid.ofRows
private theorem box27660_5_gram13_right_eq : splitChild? row27660Orientation.signs box27660_5_gram13_run0 0 0 1 7 (-135871644451701) true = box27660_5_gram13_right := by decide +kernel

private def box27660_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram13_left.bind (run row27660Orientation.signs 11 0x73b8b375b5a273b8b354b25442515341547187417341))).map Grid.toRows)
private def box27660_5_gram14_run0 : Option (Grid 12) := box27660_5_gram14_run0Rows.map Grid.ofRows
private theorem box27660_5_gram14_run0_eq : (box27660_5_gram13_left.bind (run row27660Orientation.signs 11 0x73b8b375b5a273b8b354b25442515341547187417341)) = box27660_5_gram14_run0 := by decide +kernel

private theorem box27660_5_gram14_run : box27660_5_gram13_left.bind (run row27660Orientation.signs 11 0x73b8b375b5a273b8b354b25442515341547187417341) = box27660_5_gram14_run0 :=
  box27660_5_gram14_run0_eq

def box27660_5_gram14 : Tree 12 := .close 11 0x73b8b375b5a273b8b354b25442515341547187417341
private theorem box27660_5_gram14_checked : box27660_5_gram14.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box27660_5_gram14_run (by decide +kernel)

private def box27660_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram13_right.bind (run row27660Orientation.signs 4 0xb074547187417041))).map Grid.toRows)
private def box27660_5_gram15_run0 : Option (Grid 12) := box27660_5_gram15_run0Rows.map Grid.ofRows
private theorem box27660_5_gram15_run0_eq : (box27660_5_gram13_right.bind (run row27660Orientation.signs 4 0xb074547187417041)) = box27660_5_gram15_run0 := by decide +kernel

private theorem box27660_5_gram15_run : box27660_5_gram13_right.bind (run row27660Orientation.signs 4 0xb074547187417041) = box27660_5_gram15_run0 :=
  box27660_5_gram15_run0_eq

private def box27660_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram15_run0 0 0 3 4 (186368264259532) false).map Grid.toRows)
private def box27660_5_gram15_left : Option (Grid 12) := box27660_5_gram15_leftRows.map Grid.ofRows
private theorem box27660_5_gram15_left_eq : splitChild? row27660Orientation.signs box27660_5_gram15_run0 0 0 3 4 (186368264259532) false = box27660_5_gram15_left := by decide +kernel

private def box27660_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram15_run0 0 0 3 4 (186368264259532) true).map Grid.toRows)
private def box27660_5_gram15_right : Option (Grid 12) := box27660_5_gram15_rightRows.map Grid.ofRows
private theorem box27660_5_gram15_right_eq : splitChild? row27660Orientation.signs box27660_5_gram15_run0 0 0 3 4 (186368264259532) true = box27660_5_gram15_right := by decide +kernel

private def box27660_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram15_left.bind (run row27660Orientation.signs 10 0x80b780b4b084b054849380438041704150414031))).map Grid.toRows)
private def box27660_5_gram16_run0 : Option (Grid 12) := box27660_5_gram16_run0Rows.map Grid.ofRows
private theorem box27660_5_gram16_run0_eq : (box27660_5_gram15_left.bind (run row27660Orientation.signs 10 0x80b780b4b084b054849380438041704150414031)) = box27660_5_gram16_run0 := by decide +kernel

private theorem box27660_5_gram16_run : box27660_5_gram15_left.bind (run row27660Orientation.signs 10 0x80b780b4b084b054849380438041704150414031) = box27660_5_gram16_run0 :=
  box27660_5_gram16_run0_eq

def box27660_5_gram16 : Tree 12 := .close 10 0x80b780b4b084b054849380438041704150414031
private theorem box27660_5_gram16_checked : box27660_5_gram16.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box27660_5_gram16_run (by decide +kernel)

private def box27660_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram15_right.bind (run row27660Orientation.signs 10 0x85b787418541b540b05484938193914350414031))).map Grid.toRows)
private def box27660_5_gram17_run0 : Option (Grid 12) := box27660_5_gram17_run0Rows.map Grid.ofRows
private theorem box27660_5_gram17_run0_eq : (box27660_5_gram15_right.bind (run row27660Orientation.signs 10 0x85b787418541b540b05484938193914350414031)) = box27660_5_gram17_run0 := by decide +kernel

private theorem box27660_5_gram17_run : box27660_5_gram15_right.bind (run row27660Orientation.signs 10 0x85b787418541b540b05484938193914350414031) = box27660_5_gram17_run0 :=
  box27660_5_gram17_run0_eq

def box27660_5_gram17 : Tree 12 := .close 10 0x85b787418541b540b05484938193914350414031
private theorem box27660_5_gram17_checked : box27660_5_gram17.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box27660_5_gram17_run (by decide +kernel)

def box27660_5_gram15 : Tree 12 := .split 4 0xb074547187417041 3 4 (186368264259532) box27660_5_gram16 box27660_5_gram17
private theorem box27660_5_gram15_checked : box27660_5_gram15.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box27660_5_gram15_run box27660_5_gram15_left_eq box27660_5_gram15_right_eq box27660_5_gram16_checked box27660_5_gram17_checked

def box27660_5_gram13 : Tree 12 := .split 3 0x918484934031 1 7 (-135871644451701) box27660_5_gram14 box27660_5_gram15
private theorem box27660_5_gram13_checked : box27660_5_gram13.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box27660_5_gram13_run box27660_5_gram13_left_eq box27660_5_gram13_right_eq box27660_5_gram14_checked box27660_5_gram15_checked

def box27660_5_gram9 : Tree 12 := .split 1 0xb175 3 4 (166732029938955) box27660_5_gram10 box27660_5_gram13
private theorem box27660_5_gram9_checked : box27660_5_gram9.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box27660_5_gram9_run box27660_5_gram9_left_eq box27660_5_gram9_right_eq box27660_5_gram10_checked box27660_5_gram13_checked

def box27660_5_gram3 : Tree 12 := .split 0 0x0 1 7 (-159249262494504) box27660_5_gram4 box27660_5_gram9
private theorem box27660_5_gram3_checked : box27660_5_gram3.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27660_5_gram3_run box27660_5_gram3_left_eq box27660_5_gram3_right_eq box27660_5_gram4_checked box27660_5_gram9_checked

def box27660_5_gram1 : Tree 12 := .split 1 0x9174 3 4 (127459561297800) box27660_5_gram2 box27660_5_gram3
private theorem box27660_5_gram1_checked : box27660_5_gram1.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27660_5_gram1_run box27660_5_gram1_left_eq box27660_5_gram1_right_eq box27660_5_gram2_checked box27660_5_gram3_checked

private theorem box27660_5_gram18_run : box27660_5_gram0_right.bind (run row27660Orientation.signs 0 0x0) = box27660_5_gram0_right :=
  run_from_zero row27660Orientation.signs 0 box27660_5_gram0_right

private def box27660_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram0_right 0 0 3 4 (127459561297800) false).map Grid.toRows)
private def box27660_5_gram18_left : Option (Grid 12) := box27660_5_gram18_leftRows.map Grid.ofRows
private theorem box27660_5_gram18_left_eq : splitChild? row27660Orientation.signs box27660_5_gram0_right 0 0 3 4 (127459561297800) false = box27660_5_gram18_left := by decide +kernel

private def box27660_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram0_right 0 0 3 4 (127459561297800) true).map Grid.toRows)
private def box27660_5_gram18_right : Option (Grid 12) := box27660_5_gram18_rightRows.map Grid.ofRows
private theorem box27660_5_gram18_right_eq : splitChild? row27660Orientation.signs box27660_5_gram0_right 0 0 3 4 (127459561297800) true = box27660_5_gram18_right := by decide +kernel

private def box27660_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram18_left.bind (run row27660Orientation.signs 9 0xb17571b4b184b193b983b183b543b3849143))).map Grid.toRows)
private def box27660_5_gram19_run0 : Option (Grid 12) := box27660_5_gram19_run0Rows.map Grid.ofRows
private theorem box27660_5_gram19_run0_eq : (box27660_5_gram18_left.bind (run row27660Orientation.signs 9 0xb17571b4b184b193b983b183b543b3849143)) = box27660_5_gram19_run0 := by decide +kernel

private theorem box27660_5_gram19_run : box27660_5_gram18_left.bind (run row27660Orientation.signs 9 0xb17571b4b184b193b983b183b543b3849143) = box27660_5_gram19_run0 :=
  box27660_5_gram19_run0_eq

def box27660_5_gram19 : Tree 12 := .close 9 0xb17571b4b184b193b983b183b543b3849143
private theorem box27660_5_gram19_checked : box27660_5_gram19.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box27660_5_gram19_run (by decide +kernel)

private theorem box27660_5_gram20_run : box27660_5_gram18_right.bind (run row27660Orientation.signs 0 0x0) = box27660_5_gram18_right :=
  run_from_zero row27660Orientation.signs 0 box27660_5_gram18_right

private def box27660_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram18_right 0 0 1 7 (-65738790323292) false).map Grid.toRows)
private def box27660_5_gram20_left : Option (Grid 12) := box27660_5_gram20_leftRows.map Grid.ofRows
private theorem box27660_5_gram20_left_eq : splitChild? row27660Orientation.signs box27660_5_gram18_right 0 0 1 7 (-65738790323292) false = box27660_5_gram20_left := by decide +kernel

private def box27660_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram18_right 0 0 1 7 (-65738790323292) true).map Grid.toRows)
private def box27660_5_gram20_right : Option (Grid 12) := box27660_5_gram20_rightRows.map Grid.ofRows
private theorem box27660_5_gram20_right_eq : splitChild? row27660Orientation.signs box27660_5_gram18_right 0 0 1 7 (-65738790323292) true = box27660_5_gram20_right := by decide +kernel

private theorem box27660_5_gram21_run : box27660_5_gram20_left.bind (run row27660Orientation.signs 0 0x0) = box27660_5_gram20_left :=
  run_from_zero row27660Orientation.signs 0 box27660_5_gram20_left

private def box27660_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram20_left 0 0 3 4 (166732029938955) false).map Grid.toRows)
private def box27660_5_gram21_left : Option (Grid 12) := box27660_5_gram21_leftRows.map Grid.ofRows
private theorem box27660_5_gram21_left_eq : splitChild? row27660Orientation.signs box27660_5_gram20_left 0 0 3 4 (166732029938955) false = box27660_5_gram21_left := by decide +kernel

private def box27660_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram20_left 0 0 3 4 (166732029938955) true).map Grid.toRows)
private def box27660_5_gram21_right : Option (Grid 12) := box27660_5_gram21_rightRows.map Grid.ofRows
private theorem box27660_5_gram21_right_eq : splitChild? row27660Orientation.signs box27660_5_gram20_left 0 0 3 4 (166732029938955) true = box27660_5_gram21_right := by decide +kernel

private def box27660_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram21_left.bind (run row27660Orientation.signs 6 0x819391408493914380434031))).map Grid.toRows)
private def box27660_5_gram22_run0 : Option (Grid 12) := box27660_5_gram22_run0Rows.map Grid.ofRows
private theorem box27660_5_gram22_run0_eq : (box27660_5_gram21_left.bind (run row27660Orientation.signs 6 0x819391408493914380434031)) = box27660_5_gram22_run0 := by decide +kernel

private theorem box27660_5_gram22_run : box27660_5_gram21_left.bind (run row27660Orientation.signs 6 0x819391408493914380434031) = box27660_5_gram22_run0 :=
  box27660_5_gram22_run0_eq

private def box27660_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram22_run0 0 0 1 7 (-89116408366095) false).map Grid.toRows)
private def box27660_5_gram22_left : Option (Grid 12) := box27660_5_gram22_leftRows.map Grid.ofRows
private theorem box27660_5_gram22_left_eq : splitChild? row27660Orientation.signs box27660_5_gram22_run0 0 0 1 7 (-89116408366095) false = box27660_5_gram22_left := by decide +kernel

private def box27660_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram22_run0 0 0 1 7 (-89116408366095) true).map Grid.toRows)
private def box27660_5_gram22_right : Option (Grid 12) := box27660_5_gram22_rightRows.map Grid.ofRows
private theorem box27660_5_gram22_right_eq : splitChild? row27660Orientation.signs box27660_5_gram22_run0 0 0 1 7 (-89116408366095) true = box27660_5_gram22_right := by decide +kernel

private def box27660_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram22_left.bind (run row27660Orientation.signs 1 0xb175))).map Grid.toRows)
private def box27660_5_gram23_run0 : Option (Grid 12) := box27660_5_gram23_run0Rows.map Grid.ofRows
private theorem box27660_5_gram23_run0_eq : (box27660_5_gram22_left.bind (run row27660Orientation.signs 1 0xb175)) = box27660_5_gram23_run0 := by decide +kernel

private theorem box27660_5_gram23_run : box27660_5_gram22_left.bind (run row27660Orientation.signs 1 0xb175) = box27660_5_gram23_run0 :=
  box27660_5_gram23_run0_eq

private def box27660_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram23_run0 0 0 3 4 (147095795618377) false).map Grid.toRows)
private def box27660_5_gram23_left : Option (Grid 12) := box27660_5_gram23_leftRows.map Grid.ofRows
private theorem box27660_5_gram23_left_eq : splitChild? row27660Orientation.signs box27660_5_gram23_run0 0 0 3 4 (147095795618377) false = box27660_5_gram23_left := by decide +kernel

private def box27660_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram23_run0 0 0 3 4 (147095795618377) true).map Grid.toRows)
private def box27660_5_gram23_right : Option (Grid 12) := box27660_5_gram23_rightRows.map Grid.ofRows
private theorem box27660_5_gram23_right_eq : splitChild? row27660Orientation.signs box27660_5_gram23_run0 0 0 3 4 (147095795618377) true = box27660_5_gram23_right := by decide +kernel

private def box27660_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram23_left.bind (run row27660Orientation.signs 11 0x10b4b184b08484938193b07391438043734170414031))).map Grid.toRows)
private def box27660_5_gram24_run0 : Option (Grid 12) := box27660_5_gram24_run0Rows.map Grid.ofRows
private theorem box27660_5_gram24_run0_eq : (box27660_5_gram23_left.bind (run row27660Orientation.signs 11 0x10b4b184b08484938193b07391438043734170414031)) = box27660_5_gram24_run0 := by decide +kernel

private theorem box27660_5_gram24_run : box27660_5_gram23_left.bind (run row27660Orientation.signs 11 0x10b4b184b08484938193b07391438043734170414031) = box27660_5_gram24_run0 :=
  box27660_5_gram24_run0_eq

def box27660_5_gram24 : Tree 12 := .close 11 0x10b4b184b08484938193b07391438043734170414031
private theorem box27660_5_gram24_checked : box27660_5_gram24.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box27660_5_gram24_run (by decide +kernel)

private def box27660_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram23_right.bind (run row27660Orientation.signs 18 0xb174b193b983b483b381b9409140b398b984b18484938193b07391439043734170414031))).map Grid.toRows)
private def box27660_5_gram25_run0 : Option (Grid 12) := box27660_5_gram25_run0Rows.map Grid.ofRows
private theorem box27660_5_gram25_run0_eq : (box27660_5_gram23_right.bind (run row27660Orientation.signs 18 0xb174b193b983b483b381b9409140b398b984b18484938193b07391439043734170414031)) = box27660_5_gram25_run0 := by decide +kernel

private theorem box27660_5_gram25_run : box27660_5_gram23_right.bind (run row27660Orientation.signs 18 0xb174b193b983b483b381b9409140b398b984b18484938193b07391439043734170414031) = box27660_5_gram25_run0 :=
  box27660_5_gram25_run0_eq

def box27660_5_gram25 : Tree 12 := .close 18 0xb174b193b983b483b381b9409140b398b984b18484938193b07391439043734170414031
private theorem box27660_5_gram25_checked : box27660_5_gram25.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box27660_5_gram25_run (by decide +kernel)

def box27660_5_gram23 : Tree 12 := .split 1 0xb175 3 4 (147095795618377) box27660_5_gram24 box27660_5_gram25
private theorem box27660_5_gram23_checked : box27660_5_gram23.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box27660_5_gram23_run box27660_5_gram23_left_eq box27660_5_gram23_right_eq box27660_5_gram24_checked box27660_5_gram25_checked

private def box27660_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram22_right.bind (run row27660Orientation.signs 11 0xb431b130b398b084b983b381b0717031b184b1747341))).map Grid.toRows)
private def box27660_5_gram26_run0 : Option (Grid 12) := box27660_5_gram26_run0Rows.map Grid.ofRows
private theorem box27660_5_gram26_run0_eq : (box27660_5_gram22_right.bind (run row27660Orientation.signs 11 0xb431b130b398b084b983b381b0717031b184b1747341)) = box27660_5_gram26_run0 := by decide +kernel

private theorem box27660_5_gram26_run : box27660_5_gram22_right.bind (run row27660Orientation.signs 11 0xb431b130b398b084b983b381b0717031b184b1747341) = box27660_5_gram26_run0 :=
  box27660_5_gram26_run0_eq

def box27660_5_gram26 : Tree 12 := .close 11 0xb431b130b398b084b983b381b0717031b184b1747341
private theorem box27660_5_gram26_checked : box27660_5_gram26.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box27660_5_gram26_run (by decide +kernel)

def box27660_5_gram22 : Tree 12 := .split 6 0x819391408493914380434031 1 7 (-89116408366095) box27660_5_gram23 box27660_5_gram26
private theorem box27660_5_gram22_checked : box27660_5_gram22.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box27660_5_gram22_run box27660_5_gram22_left_eq box27660_5_gram22_right_eq box27660_5_gram23_checked box27660_5_gram26_checked

private def box27660_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram21_right.bind (run row27660Orientation.signs 4 0x9184849391434031))).map Grid.toRows)
private def box27660_5_gram27_run0 : Option (Grid 12) := box27660_5_gram27_run0Rows.map Grid.ofRows
private theorem box27660_5_gram27_run0_eq : (box27660_5_gram21_right.bind (run row27660Orientation.signs 4 0x9184849391434031)) = box27660_5_gram27_run0 := by decide +kernel

private theorem box27660_5_gram27_run : box27660_5_gram21_right.bind (run row27660Orientation.signs 4 0x9184849391434031) = box27660_5_gram27_run0 :=
  box27660_5_gram27_run0_eq

private def box27660_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram27_run0 0 0 1 7 (-89116408366095) false).map Grid.toRows)
private def box27660_5_gram27_left : Option (Grid 12) := box27660_5_gram27_leftRows.map Grid.ofRows
private theorem box27660_5_gram27_left_eq : splitChild? row27660Orientation.signs box27660_5_gram27_run0 0 0 1 7 (-89116408366095) false = box27660_5_gram27_left := by decide +kernel

private def box27660_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram27_run0 0 0 1 7 (-89116408366095) true).map Grid.toRows)
private def box27660_5_gram27_right : Option (Grid 12) := box27660_5_gram27_rightRows.map Grid.ofRows
private theorem box27660_5_gram27_right_eq : splitChild? row27660Orientation.signs box27660_5_gram27_run0 0 0 1 7 (-89116408366095) true = box27660_5_gram27_right := by decide +kernel

private def box27660_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram27_left.bind (run row27660Orientation.signs 6 0xb175b5405041b07454717041))).map Grid.toRows)
private def box27660_5_gram28_run0 : Option (Grid 12) := box27660_5_gram28_run0Rows.map Grid.ofRows
private theorem box27660_5_gram28_run0_eq : (box27660_5_gram27_left.bind (run row27660Orientation.signs 6 0xb175b5405041b07454717041)) = box27660_5_gram28_run0 := by decide +kernel

private theorem box27660_5_gram28_run : box27660_5_gram27_left.bind (run row27660Orientation.signs 6 0xb175b5405041b07454717041) = box27660_5_gram28_run0 :=
  box27660_5_gram28_run0_eq

private def box27660_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram28_run0 0 0 3 4 (186368264259532) false).map Grid.toRows)
private def box27660_5_gram28_left : Option (Grid 12) := box27660_5_gram28_leftRows.map Grid.ofRows
private theorem box27660_5_gram28_left_eq : splitChild? row27660Orientation.signs box27660_5_gram28_run0 0 0 3 4 (186368264259532) false = box27660_5_gram28_left := by decide +kernel

private def box27660_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_5_gram28_run0 0 0 3 4 (186368264259532) true).map Grid.toRows)
private def box27660_5_gram28_right : Option (Grid 12) := box27660_5_gram28_rightRows.map Grid.ofRows
private theorem box27660_5_gram28_right_eq : splitChild? row27660Orientation.signs box27660_5_gram28_run0 0 0 3 4 (186368264259532) true = box27660_5_gram28_right := by decide +kernel

private def box27660_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram28_left.bind (run row27660Orientation.signs 11 0x80b780b4b0848043b07187418041b184849381939143))).map Grid.toRows)
private def box27660_5_gram29_run0 : Option (Grid 12) := box27660_5_gram29_run0Rows.map Grid.ofRows
private theorem box27660_5_gram29_run0_eq : (box27660_5_gram28_left.bind (run row27660Orientation.signs 11 0x80b780b4b0848043b07187418041b184849381939143)) = box27660_5_gram29_run0 := by decide +kernel

private theorem box27660_5_gram29_run : box27660_5_gram28_left.bind (run row27660Orientation.signs 11 0x80b780b4b0848043b07187418041b184849381939143) = box27660_5_gram29_run0 :=
  box27660_5_gram29_run0_eq

def box27660_5_gram29 : Tree 12 := .close 11 0x80b780b4b0848043b07187418041b184849381939143
private theorem box27660_5_gram29_checked : box27660_5_gram29.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box27660_5_gram29_run (by decide +kernel)

private def box27660_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram28_right.bind (run row27660Orientation.signs 13 0x80b780b4b0848043b0718741b184849381939143804170414031))).map Grid.toRows)
private def box27660_5_gram30_run0 : Option (Grid 12) := box27660_5_gram30_run0Rows.map Grid.ofRows
private theorem box27660_5_gram30_run0_eq : (box27660_5_gram28_right.bind (run row27660Orientation.signs 13 0x80b780b4b0848043b0718741b184849381939143804170414031)) = box27660_5_gram30_run0 := by decide +kernel

private theorem box27660_5_gram30_run : box27660_5_gram28_right.bind (run row27660Orientation.signs 13 0x80b780b4b0848043b0718741b184849381939143804170414031) = box27660_5_gram30_run0 :=
  box27660_5_gram30_run0_eq

def box27660_5_gram30 : Tree 12 := .close 13 0x80b780b4b0848043b0718741b184849381939143804170414031
private theorem box27660_5_gram30_checked : box27660_5_gram30.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box27660_5_gram30_run (by decide +kernel)

def box27660_5_gram28 : Tree 12 := .split 6 0xb175b5405041b07454717041 3 4 (186368264259532) box27660_5_gram29 box27660_5_gram30
private theorem box27660_5_gram28_checked : box27660_5_gram28.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram27_left = true :=
  Tree.checkToFrom_split_eq box27660_5_gram28_run box27660_5_gram28_left_eq box27660_5_gram28_right_eq box27660_5_gram29_checked box27660_5_gram30_checked

private def box27660_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram27_right.bind (run row27660Orientation.signs 32 0x21b3b273b173b372b231b13073b8b398b375b983b532b091b231b398b375b094b983b183b273b072b532b381b2312130b398b983b183b2733250b398b983b381534150417031b184b174547187417341))).map Grid.toRows)
private def box27660_5_gram31_run0 : Option (Grid 12) := box27660_5_gram31_run0Rows.map Grid.ofRows
private theorem box27660_5_gram31_run0_eq : (box27660_5_gram27_right.bind (run row27660Orientation.signs 32 0x21b3b273b173b372b231b13073b8b398b375b983b532b091b231b398b375b094b983b183b273b072b532b381b2312130b398b983b183b2733250b398b983b381534150417031b184b174547187417341)) = box27660_5_gram31_run0 := by decide +kernel

private def box27660_5_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram31_run0.bind (run row27660Orientation.signs 8 0x21b3b273b173b372b231b13073b8b398))).map Grid.toRows)
private def box27660_5_gram31_run32 : Option (Grid 12) := box27660_5_gram31_run32Rows.map Grid.ofRows
private theorem box27660_5_gram31_run32_eq : (box27660_5_gram31_run0.bind (run row27660Orientation.signs 8 0x21b3b273b173b372b231b13073b8b398)) = box27660_5_gram31_run32 := by decide +kernel

private theorem box27660_5_gram31_run : box27660_5_gram27_right.bind (run row27660Orientation.signs 40 0x21b3b273b173b372b231b13073b8b398b375b983b532b091b231b398b375b094b983b183b273b072b532b381b2312130b398b983b183b2733250b398b983b381534150417031b184b174547187417341) = box27660_5_gram31_run32 :=
  run_from_eq row27660Orientation.signs 32 8 0x21b3b273b173b372b231b13073b8b398b375b983b532b091b231b398b375b094b983b183b273b072b532b381b2312130b398b983b183b2733250b398b983b381534150417031b184b174547187417341 box27660_5_gram31_run0_eq (box27660_5_gram31_run32_eq)

def box27660_5_gram31 : Tree 12 := .close 40 0x21b3b273b173b372b231b13073b8b398b375b983b532b091b231b398b375b094b983b183b273b072b532b381b2312130b398b983b183b2733250b398b983b381534150417031b184b174547187417341
private theorem box27660_5_gram31_checked : box27660_5_gram31.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box27660_5_gram31_run (by decide +kernel)

def box27660_5_gram27 : Tree 12 := .split 4 0x9184849391434031 1 7 (-89116408366095) box27660_5_gram28 box27660_5_gram31
private theorem box27660_5_gram27_checked : box27660_5_gram27.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box27660_5_gram27_run box27660_5_gram27_left_eq box27660_5_gram27_right_eq box27660_5_gram28_checked box27660_5_gram31_checked

def box27660_5_gram21 : Tree 12 := .split 0 0x0 3 4 (166732029938955) box27660_5_gram22 box27660_5_gram27
private theorem box27660_5_gram21_checked : box27660_5_gram21.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box27660_5_gram21_run box27660_5_gram21_left_eq box27660_5_gram21_right_eq box27660_5_gram22_checked box27660_5_gram27_checked

private def box27660_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram20_right.bind (run row27660Orientation.signs 32 0x81b7b175875481547154b593b9839583845153419540b39885b7b3758754b593b983b381b571547150718741734153419540b39885b77154b593b983b183b381b571547150718741534170319540b3987154b983b183b3815471507173417031b3987154b983b183547185417341b3987154b983b3815471b184b174715454717351))).map Grid.toRows)
private def box27660_5_gram32_run0 : Option (Grid 12) := box27660_5_gram32_run0Rows.map Grid.ofRows
private theorem box27660_5_gram32_run0_eq : (box27660_5_gram20_right.bind (run row27660Orientation.signs 32 0x81b7b175875481547154b593b9839583845153419540b39885b7b3758754b593b983b381b571547150718741734153419540b39885b77154b593b983b183b381b571547150718741534170319540b3987154b983b183b3815471507173417031b3987154b983b183547185417341b3987154b983b3815471b184b174715454717351)) = box27660_5_gram32_run0 := by decide +kernel

private def box27660_5_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram32_run0.bind (run row27660Orientation.signs 32 0x81b7b175875481547154b593b9839583845153419540b39885b7b3758754b593b983b381b571547150718741734153419540b39885b77154b593b983b183b381b571))).map Grid.toRows)
private def box27660_5_gram32_run32 : Option (Grid 12) := box27660_5_gram32_run32Rows.map Grid.ofRows
private theorem box27660_5_gram32_run32_eq : (box27660_5_gram32_run0.bind (run row27660Orientation.signs 32 0x81b7b175875481547154b593b9839583845153419540b39885b7b3758754b593b983b381b571547150718741734153419540b39885b77154b593b983b183b381b571)) = box27660_5_gram32_run32 := by decide +kernel

private def box27660_5_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_5_gram32_run32.bind (run row27660Orientation.signs 1 0x81b7))).map Grid.toRows)
private def box27660_5_gram32_run64 : Option (Grid 12) := box27660_5_gram32_run64Rows.map Grid.ofRows
private theorem box27660_5_gram32_run64_eq : (box27660_5_gram32_run32.bind (run row27660Orientation.signs 1 0x81b7)) = box27660_5_gram32_run64 := by decide +kernel

private theorem box27660_5_gram32_run : box27660_5_gram20_right.bind (run row27660Orientation.signs 65 0x81b7b175875481547154b593b9839583845153419540b39885b7b3758754b593b983b381b571547150718741734153419540b39885b77154b593b983b183b381b571547150718741534170319540b3987154b983b183b3815471507173417031b3987154b983b183547185417341b3987154b983b3815471b184b174715454717351) = box27660_5_gram32_run64 :=
  run_from_eq row27660Orientation.signs 32 33 0x81b7b175875481547154b593b9839583845153419540b39885b7b3758754b593b983b381b571547150718741734153419540b39885b77154b593b983b183b381b571547150718741534170319540b3987154b983b183b3815471507173417031b3987154b983b183547185417341b3987154b983b3815471b184b174715454717351 box27660_5_gram32_run0_eq (run_from_eq row27660Orientation.signs 32 1 0x81b7b175875481547154b593b9839583845153419540b39885b7b3758754b593b983b381b571547150718741734153419540b39885b77154b593b983b183b381b571 box27660_5_gram32_run32_eq (box27660_5_gram32_run64_eq))

def box27660_5_gram32 : Tree 12 := .close 65 0x81b7b175875481547154b593b9839583845153419540b39885b7b3758754b593b983b381b571547150718741734153419540b39885b77154b593b983b183b381b571547150718741534170319540b3987154b983b183b3815471507173417031b3987154b983b183547185417341b3987154b983b3815471b184b174715454717351
private theorem box27660_5_gram32_checked : box27660_5_gram32.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box27660_5_gram32_run (by decide +kernel)

def box27660_5_gram20 : Tree 12 := .split 0 0x0 1 7 (-65738790323292) box27660_5_gram21 box27660_5_gram32
private theorem box27660_5_gram20_checked : box27660_5_gram20.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box27660_5_gram20_run box27660_5_gram20_left_eq box27660_5_gram20_right_eq box27660_5_gram21_checked box27660_5_gram32_checked

def box27660_5_gram18 : Tree 12 := .split 0 0x0 3 4 (127459561297800) box27660_5_gram19 box27660_5_gram20
private theorem box27660_5_gram18_checked : box27660_5_gram18.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27660_5_gram18_run box27660_5_gram18_left_eq box27660_5_gram18_right_eq box27660_5_gram19_checked box27660_5_gram20_checked

def box27660_5_gram0 : Tree 12 := .split 4 0xb398b5a285315021 1 7 (-112494026408898) box27660_5_gram1 box27660_5_gram18
private theorem box27660_5_gram0_checked : box27660_5_gram0.checkToFrom row27660Orientation.signs (fun _ => false) box27660_5_start = true :=
  Tree.checkToFrom_split_eq box27660_5_gram0_run box27660_5_gram0_left_eq box27660_5_gram0_right_eq box27660_5_gram1_checked box27660_5_gram18_checked

def box27660_5 : CoherenceTree 12 := .box box27660_5_gram0

theorem box27660_5_checked : box27660_5.withAngles row27660Pattern row27660Orientation.signs row27660Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27660Pattern) (s := row27660Orientation.signs) (cuts := row27660Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27660_5_gram0)
    box27660_5_start_eq box27660_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
