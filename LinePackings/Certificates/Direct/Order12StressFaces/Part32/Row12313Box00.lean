module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12313 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12313_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12313Pattern row12313Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box12313_0_start : Option (Grid 12) := box12313_0_startRows.map Grid.ofRows
private theorem box12313_0_start_eq : (some (angleStart row12313Pattern row12313Cuts (203787883138514, 204157319045446))) = box12313_0_start := by decide +kernel

private def box12313_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_start.bind (run row12313Orientation.signs 11 0x32102130321021303210a386a086a041403121303210))).map Grid.toRows)
private def box12313_0_gram0_run0 : Option (Grid 12) := box12313_0_gram0_run0Rows.map Grid.ofRows
private theorem box12313_0_gram0_run0_eq : (box12313_0_start.bind (run row12313Orientation.signs 11 0x32102130321021303210a386a086a041403121303210)) = box12313_0_gram0_run0 := by decide +kernel

private theorem box12313_0_gram0_run : box12313_0_start.bind (run row12313Orientation.signs 11 0x32102130321021303210a386a086a041403121303210) = box12313_0_gram0_run0 :=
  box12313_0_gram0_run0_eq

private def box12313_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram0_run0 0 0 6 11 (-108883598559678) false).map Grid.toRows)
private def box12313_0_gram0_left : Option (Grid 12) := box12313_0_gram0_leftRows.map Grid.ofRows
private theorem box12313_0_gram0_left_eq : splitChild? row12313Orientation.signs box12313_0_gram0_run0 0 0 6 11 (-108883598559678) false = box12313_0_gram0_left := by decide +kernel

private def box12313_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram0_run0 0 0 6 11 (-108883598559678) true).map Grid.toRows)
private def box12313_0_gram0_right : Option (Grid 12) := box12313_0_gram0_rightRows.map Grid.ofRows
private theorem box12313_0_gram0_right_eq : splitChild? row12313Orientation.signs box12313_0_gram0_run0 0 0 6 11 (-108883598559678) true = box12313_0_gram0_right := by decide +kernel

private def box12313_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram0_left.bind (run row12313Orientation.signs 4 0x64ba85b6b386b976))).map Grid.toRows)
private def box12313_0_gram1_run0 : Option (Grid 12) := box12313_0_gram1_run0Rows.map Grid.ofRows
private theorem box12313_0_gram1_run0_eq : (box12313_0_gram0_left.bind (run row12313Orientation.signs 4 0x64ba85b6b386b976)) = box12313_0_gram1_run0 := by decide +kernel

private theorem box12313_0_gram1_run : box12313_0_gram0_left.bind (run row12313Orientation.signs 4 0x64ba85b6b386b976) = box12313_0_gram1_run0 :=
  box12313_0_gram1_run0_eq

private def box12313_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram1_run0 0 0 9 11 (-82219221017799) false).map Grid.toRows)
private def box12313_0_gram1_left : Option (Grid 12) := box12313_0_gram1_leftRows.map Grid.ofRows
private theorem box12313_0_gram1_left_eq : splitChild? row12313Orientation.signs box12313_0_gram1_run0 0 0 9 11 (-82219221017799) false = box12313_0_gram1_left := by decide +kernel

private def box12313_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram1_run0 0 0 9 11 (-82219221017799) true).map Grid.toRows)
private def box12313_0_gram1_right : Option (Grid 12) := box12313_0_gram1_rightRows.map Grid.ofRows
private theorem box12313_0_gram1_right_eq : splitChild? row12313Orientation.signs box12313_0_gram1_run0 0 0 9 11 (-82219221017799) true = box12313_0_gram1_right := by decide +kernel

private def box12313_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram1_left.bind (run row12313Orientation.signs 32 0xa082a0424031a086a0764375705460b250b2b082b04240315320431043b774a64296b052504240314310a7b974b964b982b953b843b774a6b295a964b4a2b962403174b964b943b774a6b295b4a2b962a7b9a7b682b64296b2958295a96474b964b9b69792b6))).map Grid.toRows)
private def box12313_0_gram2_run0 : Option (Grid 12) := box12313_0_gram2_run0Rows.map Grid.ofRows
private theorem box12313_0_gram2_run0_eq : (box12313_0_gram1_left.bind (run row12313Orientation.signs 32 0xa082a0424031a086a0764375705460b250b2b082b04240315320431043b774a64296b052504240314310a7b974b964b982b953b843b774a6b295a964b4a2b962403174b964b943b774a6b295b4a2b962a7b9a7b682b64296b2958295a96474b964b9b69792b6)) = box12313_0_gram2_run0 := by decide +kernel

private def box12313_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram2_run0.bind (run row12313Orientation.signs 19 0xa082a0424031a086a0764375705460b250b2b082b04240315320431043b774a64296b0525042))).map Grid.toRows)
private def box12313_0_gram2_run32 : Option (Grid 12) := box12313_0_gram2_run32Rows.map Grid.ofRows
private theorem box12313_0_gram2_run32_eq : (box12313_0_gram2_run0.bind (run row12313Orientation.signs 19 0xa082a0424031a086a0764375705460b250b2b082b04240315320431043b774a64296b0525042)) = box12313_0_gram2_run32 := by decide +kernel

private theorem box12313_0_gram2_run : box12313_0_gram1_left.bind (run row12313Orientation.signs 51 0xa082a0424031a086a0764375705460b250b2b082b04240315320431043b774a64296b052504240314310a7b974b964b982b953b843b774a6b295a964b4a2b962403174b964b943b774a6b295b4a2b962a7b9a7b682b64296b2958295a96474b964b9b69792b6) = box12313_0_gram2_run32 :=
  run_from_eq row12313Orientation.signs 32 19 0xa082a0424031a086a0764375705460b250b2b082b04240315320431043b774a64296b052504240314310a7b974b964b982b953b843b774a6b295a964b4a2b962403174b964b943b774a6b295b4a2b962a7b9a7b682b64296b2958295a96474b964b9b69792b6 box12313_0_gram2_run0_eq (box12313_0_gram2_run32_eq)

def box12313_0_gram2 : Tree 12 := .close 51 0xa082a0424031a086a0764375705460b250b2b082b04240315320431043b774a64296b052504240314310a7b974b964b982b953b843b774a6b295a964b4a2b962403174b964b943b774a6b295b4a2b962a7b9a7b682b64296b2958295a96474b964b9b69792b6
private theorem box12313_0_gram2_checked : box12313_0_gram2.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box12313_0_gram2_run (by decide +kernel)

private def box12313_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram1_right.bind (run row12313Orientation.signs 4 0x65b853b885b964b9))).map Grid.toRows)
private def box12313_0_gram3_run0 : Option (Grid 12) := box12313_0_gram3_run0Rows.map Grid.ofRows
private theorem box12313_0_gram3_run0_eq : (box12313_0_gram1_right.bind (run row12313Orientation.signs 4 0x65b853b885b964b9)) = box12313_0_gram3_run0 := by decide +kernel

private theorem box12313_0_gram3_run : box12313_0_gram1_right.bind (run row12313Orientation.signs 4 0x65b853b885b964b9) = box12313_0_gram3_run0 :=
  box12313_0_gram3_run0_eq

private def box12313_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram3_run0 0 0 6 11 (-151404746763873) false).map Grid.toRows)
private def box12313_0_gram3_left : Option (Grid 12) := box12313_0_gram3_leftRows.map Grid.ofRows
private theorem box12313_0_gram3_left_eq : splitChild? row12313Orientation.signs box12313_0_gram3_run0 0 0 6 11 (-151404746763873) false = box12313_0_gram3_left := by decide +kernel

private def box12313_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram3_run0 0 0 6 11 (-151404746763873) true).map Grid.toRows)
private def box12313_0_gram3_right : Option (Grid 12) := box12313_0_gram3_rightRows.map Grid.ofRows
private theorem box12313_0_gram3_right_eq : splitChild? row12313Orientation.signs box12313_0_gram3_run0 0 0 6 11 (-151404746763873) true = box12313_0_gram3_right := by decide +kernel

private def box12313_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram3_left.bind (run row12313Orientation.signs 5 0x958292b682b682959265))).map Grid.toRows)
private def box12313_0_gram4_run0 : Option (Grid 12) := box12313_0_gram4_run0Rows.map Grid.ofRows
private theorem box12313_0_gram4_run0_eq : (box12313_0_gram3_left.bind (run row12313Orientation.signs 5 0x958292b682b682959265)) = box12313_0_gram4_run0 := by decide +kernel

private theorem box12313_0_gram4_run : box12313_0_gram3_left.bind (run row12313Orientation.signs 5 0x958292b682b682959265) = box12313_0_gram4_run0 :=
  box12313_0_gram4_run0_eq

def box12313_0_gram4 : Tree 12 := .close 5 0x958292b682b682959265
private theorem box12313_0_gram4_checked : box12313_0_gram4.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box12313_0_gram4_run (by decide +kernel)

private def box12313_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram3_right.bind (run row12313Orientation.signs 3 0x74a6a7b682b6))).map Grid.toRows)
private def box12313_0_gram5_run0 : Option (Grid 12) := box12313_0_gram5_run0Rows.map Grid.ofRows
private theorem box12313_0_gram5_run0_eq : (box12313_0_gram3_right.bind (run row12313Orientation.signs 3 0x74a6a7b682b6)) = box12313_0_gram5_run0 := by decide +kernel

private theorem box12313_0_gram5_run : box12313_0_gram3_right.bind (run row12313Orientation.signs 3 0x74a6a7b682b6) = box12313_0_gram5_run0 :=
  box12313_0_gram5_run0_eq

private def box12313_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram5_run0 0 0 9 11 (-47914549545855) false).map Grid.toRows)
private def box12313_0_gram5_left : Option (Grid 12) := box12313_0_gram5_leftRows.map Grid.ofRows
private theorem box12313_0_gram5_left_eq : splitChild? row12313Orientation.signs box12313_0_gram5_run0 0 0 9 11 (-47914549545855) false = box12313_0_gram5_left := by decide +kernel

private def box12313_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram5_run0 0 0 9 11 (-47914549545855) true).map Grid.toRows)
private def box12313_0_gram5_right : Option (Grid 12) := box12313_0_gram5_rightRows.map Grid.ofRows
private theorem box12313_0_gram5_right_eq : splitChild? row12313Orientation.signs box12313_0_gram5_run0 0 0 9 11 (-47914549545855) true = box12313_0_gram5_right := by decide +kernel

private def box12313_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram5_left.bind (run row12313Orientation.signs 18 0xa042403142a04310a086a07643756082403153b874a642968295437585b974b964b992b6))).map Grid.toRows)
private def box12313_0_gram6_run0 : Option (Grid 12) := box12313_0_gram6_run0Rows.map Grid.ofRows
private theorem box12313_0_gram6_run0_eq : (box12313_0_gram5_left.bind (run row12313Orientation.signs 18 0xa042403142a04310a086a07643756082403153b874a642968295437585b974b964b992b6)) = box12313_0_gram6_run0 := by decide +kernel

private theorem box12313_0_gram6_run : box12313_0_gram5_left.bind (run row12313Orientation.signs 18 0xa042403142a04310a086a07643756082403153b874a642968295437585b974b964b992b6) = box12313_0_gram6_run0 :=
  box12313_0_gram6_run0_eq

def box12313_0_gram6 : Tree 12 := .close 18 0xa042403142a04310a086a07643756082403153b874a642968295437585b974b964b992b6
private theorem box12313_0_gram6_checked : box12313_0_gram6.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box12313_0_gram6_run (by decide +kernel)

private def box12313_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram5_right.bind (run row12313Orientation.signs 1 0xb895))).map Grid.toRows)
private def box12313_0_gram7_run0 : Option (Grid 12) := box12313_0_gram7_run0Rows.map Grid.ofRows
private theorem box12313_0_gram7_run0_eq : (box12313_0_gram5_right.bind (run row12313Orientation.signs 1 0xb895)) = box12313_0_gram7_run0 := by decide +kernel

private theorem box12313_0_gram7_run : box12313_0_gram5_right.bind (run row12313Orientation.signs 1 0xb895) = box12313_0_gram7_run0 :=
  box12313_0_gram7_run0_eq

def box12313_0_gram7 : Tree 12 := .close 1 0xb895
private theorem box12313_0_gram7_checked : box12313_0_gram7.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box12313_0_gram7_run (by decide +kernel)

def box12313_0_gram5 : Tree 12 := .split 3 0x74a6a7b682b6 9 11 (-47914549545855) box12313_0_gram6 box12313_0_gram7
private theorem box12313_0_gram5_checked : box12313_0_gram5.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box12313_0_gram5_run box12313_0_gram5_left_eq box12313_0_gram5_right_eq box12313_0_gram6_checked box12313_0_gram7_checked

def box12313_0_gram3 : Tree 12 := .split 4 0x65b853b885b964b9 6 11 (-151404746763873) box12313_0_gram4 box12313_0_gram5
private theorem box12313_0_gram3_checked : box12313_0_gram3.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box12313_0_gram3_run box12313_0_gram3_left_eq box12313_0_gram3_right_eq box12313_0_gram4_checked box12313_0_gram5_checked

def box12313_0_gram1 : Tree 12 := .split 4 0x64ba85b6b386b976 9 11 (-82219221017799) box12313_0_gram2 box12313_0_gram3
private theorem box12313_0_gram1_checked : box12313_0_gram1.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box12313_0_gram1_run box12313_0_gram1_left_eq box12313_0_gram1_right_eq box12313_0_gram2_checked box12313_0_gram3_checked

private theorem box12313_0_gram8_run : box12313_0_gram0_right.bind (run row12313Orientation.signs 0 0x0) = box12313_0_gram0_right :=
  run_from_zero row12313Orientation.signs 0 box12313_0_gram0_right

private def box12313_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram0_right 0 0 9 11 (-108883598559678) false).map Grid.toRows)
private def box12313_0_gram8_left : Option (Grid 12) := box12313_0_gram8_leftRows.map Grid.ofRows
private theorem box12313_0_gram8_left_eq : splitChild? row12313Orientation.signs box12313_0_gram0_right 0 0 9 11 (-108883598559678) false = box12313_0_gram8_left := by decide +kernel

private def box12313_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram0_right 0 0 9 11 (-108883598559678) true).map Grid.toRows)
private def box12313_0_gram8_right : Option (Grid 12) := box12313_0_gram8_rightRows.map Grid.ofRows
private theorem box12313_0_gram8_right_eq : splitChild? row12313Orientation.signs box12313_0_gram0_right 0 0 9 11 (-108883598559678) true = box12313_0_gram8_right := by decide +kernel

private def box12313_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram8_left.bind (run row12313Orientation.signs 3 0xb398b39792b5))).map Grid.toRows)
private def box12313_0_gram9_run0 : Option (Grid 12) := box12313_0_gram9_run0Rows.map Grid.ofRows
private theorem box12313_0_gram9_run0_eq : (box12313_0_gram8_left.bind (run row12313Orientation.signs 3 0xb398b39792b5)) = box12313_0_gram9_run0 := by decide +kernel

private theorem box12313_0_gram9_run : box12313_0_gram8_left.bind (run row12313Orientation.signs 3 0xb398b39792b5) = box12313_0_gram9_run0 :=
  box12313_0_gram9_run0_eq

private def box12313_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram9_run0 0 0 6 11 (-61246738316794) false).map Grid.toRows)
private def box12313_0_gram9_left : Option (Grid 12) := box12313_0_gram9_leftRows.map Grid.ofRows
private theorem box12313_0_gram9_left_eq : splitChild? row12313Orientation.signs box12313_0_gram9_run0 0 0 6 11 (-61246738316794) false = box12313_0_gram9_left := by decide +kernel

private def box12313_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram9_run0 0 0 6 11 (-61246738316794) true).map Grid.toRows)
private def box12313_0_gram9_right : Option (Grid 12) := box12313_0_gram9_rightRows.map Grid.ofRows
private theorem box12313_0_gram9_right_eq : splitChild? row12313Orientation.signs box12313_0_gram9_run0 0 0 6 11 (-61246738316794) true = box12313_0_gram9_right := by decide +kernel

private def box12313_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram9_left.bind (run row12313Orientation.signs 13 0x74a6429682b585b9a5b2b96264b993b882b6b295a7b692b6b986))).map Grid.toRows)
private def box12313_0_gram10_run0 : Option (Grid 12) := box12313_0_gram10_run0Rows.map Grid.ofRows
private theorem box12313_0_gram10_run0_eq : (box12313_0_gram9_left.bind (run row12313Orientation.signs 13 0x74a6429682b585b9a5b2b96264b993b882b6b295a7b692b6b986)) = box12313_0_gram10_run0 := by decide +kernel

private theorem box12313_0_gram10_run : box12313_0_gram9_left.bind (run row12313Orientation.signs 13 0x74a6429682b585b9a5b2b96264b993b882b6b295a7b692b6b986) = box12313_0_gram10_run0 :=
  box12313_0_gram10_run0_eq

private def box12313_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram10_run0 0 0 9 11 (-141398739977647) false).map Grid.toRows)
private def box12313_0_gram10_left : Option (Grid 12) := box12313_0_gram10_leftRows.map Grid.ofRows
private theorem box12313_0_gram10_left_eq : splitChild? row12313Orientation.signs box12313_0_gram10_run0 0 0 9 11 (-141398739977647) false = box12313_0_gram10_left := by decide +kernel

private def box12313_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram10_run0 0 0 9 11 (-141398739977647) true).map Grid.toRows)
private def box12313_0_gram10_right : Option (Grid 12) := box12313_0_gram10_rightRows.map Grid.ofRows
private theorem box12313_0_gram10_right_eq : splitChild? row12313Orientation.signs box12313_0_gram10_run0 0 0 9 11 (-141398739977647) true = box12313_0_gram10_right := by decide +kernel

private def box12313_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram10_left.bind (run row12313Orientation.signs 2 0xb29692b5))).map Grid.toRows)
private def box12313_0_gram11_run0 : Option (Grid 12) := box12313_0_gram11_run0Rows.map Grid.ofRows
private theorem box12313_0_gram11_run0_eq : (box12313_0_gram10_left.bind (run row12313Orientation.signs 2 0xb29692b5)) = box12313_0_gram11_run0 := by decide +kernel

private theorem box12313_0_gram11_run : box12313_0_gram10_left.bind (run row12313Orientation.signs 2 0xb29692b5) = box12313_0_gram11_run0 :=
  box12313_0_gram11_run0_eq

def box12313_0_gram11 : Tree 12 := .close 2 0xb29692b5
private theorem box12313_0_gram11_checked : box12313_0_gram11.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box12313_0_gram11_run (by decide +kernel)

private def box12313_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram10_right.bind (run row12313Orientation.signs 10 0x7195917551a45174a1825142213074b982b932b9))).map Grid.toRows)
private def box12313_0_gram12_run0 : Option (Grid 12) := box12313_0_gram12_run0Rows.map Grid.ofRows
private theorem box12313_0_gram12_run0_eq : (box12313_0_gram10_right.bind (run row12313Orientation.signs 10 0x7195917551a45174a1825142213074b982b932b9)) = box12313_0_gram12_run0 := by decide +kernel

private theorem box12313_0_gram12_run : box12313_0_gram10_right.bind (run row12313Orientation.signs 10 0x7195917551a45174a1825142213074b982b932b9) = box12313_0_gram12_run0 :=
  box12313_0_gram12_run0_eq

def box12313_0_gram12 : Tree 12 := .close 10 0x7195917551a45174a1825142213074b982b932b9
private theorem box12313_0_gram12_checked : box12313_0_gram12.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box12313_0_gram12_run (by decide +kernel)

def box12313_0_gram10 : Tree 12 := .split 13 0x74a6429682b585b9a5b2b96264b993b882b6b295a7b692b6b986 9 11 (-141398739977647) box12313_0_gram11 box12313_0_gram12
private theorem box12313_0_gram10_checked : box12313_0_gram10.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box12313_0_gram10_run box12313_0_gram10_left_eq box12313_0_gram10_right_eq box12313_0_gram11_checked box12313_0_gram12_checked

private def box12313_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram9_right.bind (run row12313Orientation.signs 11 0x312032a882b682b5b29592a393b8a9b7a3b7b6a7a7b6))).map Grid.toRows)
private def box12313_0_gram13_run0 : Option (Grid 12) := box12313_0_gram13_run0Rows.map Grid.ofRows
private theorem box12313_0_gram13_run0_eq : (box12313_0_gram9_right.bind (run row12313Orientation.signs 11 0x312032a882b682b5b29592a393b8a9b7a3b7b6a7a7b6)) = box12313_0_gram13_run0 := by decide +kernel

private theorem box12313_0_gram13_run : box12313_0_gram9_right.bind (run row12313Orientation.signs 11 0x312032a882b682b5b29592a393b8a9b7a3b7b6a7a7b6) = box12313_0_gram13_run0 :=
  box12313_0_gram13_run0_eq

def box12313_0_gram13 : Tree 12 := .close 11 0x312032a882b682b5b29592a393b8a9b7a3b7b6a7a7b6
private theorem box12313_0_gram13_checked : box12313_0_gram13.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box12313_0_gram13_run (by decide +kernel)

def box12313_0_gram9 : Tree 12 := .split 3 0xb398b39792b5 6 11 (-61246738316794) box12313_0_gram10 box12313_0_gram13
private theorem box12313_0_gram9_checked : box12313_0_gram9.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box12313_0_gram9_run box12313_0_gram9_left_eq box12313_0_gram9_right_eq box12313_0_gram10_checked box12313_0_gram13_checked

private def box12313_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram8_right.bind (run row12313Orientation.signs 1 0x85b9))).map Grid.toRows)
private def box12313_0_gram14_run0 : Option (Grid 12) := box12313_0_gram14_run0Rows.map Grid.ofRows
private theorem box12313_0_gram14_run0_eq : (box12313_0_gram8_right.bind (run row12313Orientation.signs 1 0x85b9)) = box12313_0_gram14_run0 := by decide +kernel

private theorem box12313_0_gram14_run : box12313_0_gram8_right.bind (run row12313Orientation.signs 1 0x85b9) = box12313_0_gram14_run0 :=
  box12313_0_gram14_run0_eq

private def box12313_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram14_run0 0 0 6 11 (-61246738316794) false).map Grid.toRows)
private def box12313_0_gram14_left : Option (Grid 12) := box12313_0_gram14_leftRows.map Grid.ofRows
private theorem box12313_0_gram14_left_eq : splitChild? row12313Orientation.signs box12313_0_gram14_run0 0 0 6 11 (-61246738316794) false = box12313_0_gram14_left := by decide +kernel

private def box12313_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram14_run0 0 0 6 11 (-61246738316794) true).map Grid.toRows)
private def box12313_0_gram14_right : Option (Grid 12) := box12313_0_gram14_rightRows.map Grid.ofRows
private theorem box12313_0_gram14_right_eq : splitChild? row12313Orientation.signs box12313_0_gram14_run0 0 0 6 11 (-61246738316794) true = box12313_0_gram14_right := by decide +kernel

private def box12313_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram14_left.bind (run row12313Orientation.signs 2 0xa7b6b386))).map Grid.toRows)
private def box12313_0_gram15_run0 : Option (Grid 12) := box12313_0_gram15_run0Rows.map Grid.ofRows
private theorem box12313_0_gram15_run0_eq : (box12313_0_gram14_left.bind (run row12313Orientation.signs 2 0xa7b6b386)) = box12313_0_gram15_run0 := by decide +kernel

private theorem box12313_0_gram15_run : box12313_0_gram14_left.bind (run row12313Orientation.signs 2 0xa7b6b386) = box12313_0_gram15_run0 :=
  box12313_0_gram15_run0_eq

private def box12313_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram15_run0 0 0 9 11 (-61246738316794) false).map Grid.toRows)
private def box12313_0_gram15_left : Option (Grid 12) := box12313_0_gram15_leftRows.map Grid.ofRows
private theorem box12313_0_gram15_left_eq : splitChild? row12313Orientation.signs box12313_0_gram15_run0 0 0 9 11 (-61246738316794) false = box12313_0_gram15_left := by decide +kernel

private def box12313_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram15_run0 0 0 9 11 (-61246738316794) true).map Grid.toRows)
private def box12313_0_gram15_right : Option (Grid 12) := box12313_0_gram15_rightRows.map Grid.ofRows
private theorem box12313_0_gram15_right_eq : splitChild? row12313Orientation.signs box12313_0_gram15_run0 0 0 9 11 (-61246738316794) true = box12313_0_gram15_right := by decide +kernel

private theorem box12313_0_gram16_run : box12313_0_gram15_left.bind (run row12313Orientation.signs 0 0x0) = box12313_0_gram15_left :=
  run_from_zero row12313Orientation.signs 0 box12313_0_gram15_left

private def box12313_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram15_left 0 0 6 11 (-85065168438236) false).map Grid.toRows)
private def box12313_0_gram16_left : Option (Grid 12) := box12313_0_gram16_leftRows.map Grid.ofRows
private theorem box12313_0_gram16_left_eq : splitChild? row12313Orientation.signs box12313_0_gram15_left 0 0 6 11 (-85065168438236) false = box12313_0_gram16_left := by decide +kernel

private def box12313_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram15_left 0 0 6 11 (-85065168438236) true).map Grid.toRows)
private def box12313_0_gram16_right : Option (Grid 12) := box12313_0_gram16_rightRows.map Grid.ofRows
private theorem box12313_0_gram16_right_eq : splitChild? row12313Orientation.signs box12313_0_gram15_left 0 0 6 11 (-85065168438236) true = box12313_0_gram16_right := by decide +kernel

private def box12313_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram16_left.bind (run row12313Orientation.signs 5 0x93b8a3b7a7b692b6b386))).map Grid.toRows)
private def box12313_0_gram17_run0 : Option (Grid 12) := box12313_0_gram17_run0Rows.map Grid.ofRows
private theorem box12313_0_gram17_run0_eq : (box12313_0_gram16_left.bind (run row12313Orientation.signs 5 0x93b8a3b7a7b692b6b386)) = box12313_0_gram17_run0 := by decide +kernel

private theorem box12313_0_gram17_run : box12313_0_gram16_left.bind (run row12313Orientation.signs 5 0x93b8a3b7a7b692b6b386) = box12313_0_gram17_run0 :=
  box12313_0_gram17_run0_eq

private def box12313_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram17_run0 0 0 9 11 (-85065168438236) false).map Grid.toRows)
private def box12313_0_gram17_left : Option (Grid 12) := box12313_0_gram17_leftRows.map Grid.ofRows
private theorem box12313_0_gram17_left_eq : splitChild? row12313Orientation.signs box12313_0_gram17_run0 0 0 9 11 (-85065168438236) false = box12313_0_gram17_left := by decide +kernel

private def box12313_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram17_run0 0 0 9 11 (-85065168438236) true).map Grid.toRows)
private def box12313_0_gram17_right : Option (Grid 12) := box12313_0_gram17_rightRows.map Grid.ofRows
private theorem box12313_0_gram17_right_eq : splitChild? row12313Orientation.signs box12313_0_gram17_run0 0 0 9 11 (-85065168438236) true = box12313_0_gram17_right := by decide +kernel

private def box12313_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram17_left.bind (run row12313Orientation.signs 16 0x21303210213032a8a276a5b272b674a64296b2958295729585b974b964b992b6))).map Grid.toRows)
private def box12313_0_gram18_run0 : Option (Grid 12) := box12313_0_gram18_run0Rows.map Grid.ofRows
private theorem box12313_0_gram18_run0_eq : (box12313_0_gram17_left.bind (run row12313Orientation.signs 16 0x21303210213032a8a276a5b272b674a64296b2958295729585b974b964b992b6)) = box12313_0_gram18_run0 := by decide +kernel

private theorem box12313_0_gram18_run : box12313_0_gram17_left.bind (run row12313Orientation.signs 16 0x21303210213032a8a276a5b272b674a64296b2958295729585b974b964b992b6) = box12313_0_gram18_run0 :=
  box12313_0_gram18_run0_eq

private def box12313_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram18_run0 0 0 6 11 (-96974383498957) false).map Grid.toRows)
private def box12313_0_gram18_left : Option (Grid 12) := box12313_0_gram18_leftRows.map Grid.ofRows
private theorem box12313_0_gram18_left_eq : splitChild? row12313Orientation.signs box12313_0_gram18_run0 0 0 6 11 (-96974383498957) false = box12313_0_gram18_left := by decide +kernel

private def box12313_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram18_run0 0 0 6 11 (-96974383498957) true).map Grid.toRows)
private def box12313_0_gram18_right : Option (Grid 12) := box12313_0_gram18_rightRows.map Grid.ofRows
private theorem box12313_0_gram18_right_eq : splitChild? row12313Orientation.signs box12313_0_gram18_run0 0 0 6 11 (-96974383498957) true = box12313_0_gram18_right := by decide +kernel

private def box12313_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram18_left.bind (run row12313Orientation.signs 18 0x917591a451a45174a9b291a271a2a1425142213032b8a197a9b6a7b692b682b672b6b386))).map Grid.toRows)
private def box12313_0_gram19_run0 : Option (Grid 12) := box12313_0_gram19_run0Rows.map Grid.ofRows
private theorem box12313_0_gram19_run0_eq : (box12313_0_gram18_left.bind (run row12313Orientation.signs 18 0x917591a451a45174a9b291a271a2a1425142213032b8a197a9b6a7b692b682b672b6b386)) = box12313_0_gram19_run0 := by decide +kernel

private theorem box12313_0_gram19_run : box12313_0_gram18_left.bind (run row12313Orientation.signs 18 0x917591a451a45174a9b291a271a2a1425142213032b8a197a9b6a7b692b682b672b6b386) = box12313_0_gram19_run0 :=
  box12313_0_gram19_run0_eq

def box12313_0_gram19 : Tree 12 := .close 18 0x917591a451a45174a9b291a271a2a1425142213032b8a197a9b6a7b692b682b672b6b386
private theorem box12313_0_gram19_checked : box12313_0_gram19.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box12313_0_gram19_run (by decide +kernel)

private def box12313_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram18_right.bind (run row12313Orientation.signs 14 0x917591a451a45174a9b2a182a1425142213032a8a3b7a9b6a7b63210))).map Grid.toRows)
private def box12313_0_gram20_run0 : Option (Grid 12) := box12313_0_gram20_run0Rows.map Grid.ofRows
private theorem box12313_0_gram20_run0_eq : (box12313_0_gram18_right.bind (run row12313Orientation.signs 14 0x917591a451a45174a9b2a182a1425142213032a8a3b7a9b6a7b63210)) = box12313_0_gram20_run0 := by decide +kernel

private theorem box12313_0_gram20_run : box12313_0_gram18_right.bind (run row12313Orientation.signs 14 0x917591a451a45174a9b2a182a1425142213032a8a3b7a9b6a7b63210) = box12313_0_gram20_run0 :=
  box12313_0_gram20_run0_eq

def box12313_0_gram20 : Tree 12 := .close 14 0x917591a451a45174a9b2a182a1425142213032a8a3b7a9b6a7b63210
private theorem box12313_0_gram20_checked : box12313_0_gram20.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box12313_0_gram20_run (by decide +kernel)

def box12313_0_gram18 : Tree 12 := .split 16 0x21303210213032a8a276a5b272b674a64296b2958295729585b974b964b992b6 6 11 (-96974383498957) box12313_0_gram19 box12313_0_gram20
private theorem box12313_0_gram18_checked : box12313_0_gram18.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box12313_0_gram18_run box12313_0_gram18_left_eq box12313_0_gram18_right_eq box12313_0_gram19_checked box12313_0_gram20_checked

private def box12313_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram17_right.bind (run row12313Orientation.signs 10 0x403143104031437553b874a6829586b985b964b9))).map Grid.toRows)
private def box12313_0_gram21_run0 : Option (Grid 12) := box12313_0_gram21_run0Rows.map Grid.ofRows
private theorem box12313_0_gram21_run0_eq : (box12313_0_gram17_right.bind (run row12313Orientation.signs 10 0x403143104031437553b874a6829586b985b964b9)) = box12313_0_gram21_run0 := by decide +kernel

private theorem box12313_0_gram21_run : box12313_0_gram17_right.bind (run row12313Orientation.signs 10 0x403143104031437553b874a6829586b985b964b9) = box12313_0_gram21_run0 :=
  box12313_0_gram21_run0_eq

private def box12313_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram21_run0 0 0 6 11 (-96974383498957) false).map Grid.toRows)
private def box12313_0_gram21_left : Option (Grid 12) := box12313_0_gram21_leftRows.map Grid.ofRows
private theorem box12313_0_gram21_left_eq : splitChild? row12313Orientation.signs box12313_0_gram21_run0 0 0 6 11 (-96974383498957) false = box12313_0_gram21_left := by decide +kernel

private def box12313_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram21_run0 0 0 6 11 (-96974383498957) true).map Grid.toRows)
private def box12313_0_gram21_right : Option (Grid 12) := box12313_0_gram21_rightRows.map Grid.ofRows
private theorem box12313_0_gram21_right_eq : splitChild? row12313Orientation.signs box12313_0_gram21_run0 0 0 6 11 (-96974383498957) true = box12313_0_gram21_right := by decide +kernel

private def box12313_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram21_left.bind (run row12313Orientation.signs 23 0xa042403142a0431040b6b4a64296b086b0a2a0826082a0414031431064ba86b964b9a197a9b6a8b6a7b697b682b6))).map Grid.toRows)
private def box12313_0_gram22_run0 : Option (Grid 12) := box12313_0_gram22_run0Rows.map Grid.ofRows
private theorem box12313_0_gram22_run0_eq : (box12313_0_gram21_left.bind (run row12313Orientation.signs 23 0xa042403142a0431040b6b4a64296b086b0a2a0826082a0414031431064ba86b964b9a197a9b6a8b6a7b697b682b6)) = box12313_0_gram22_run0 := by decide +kernel

private theorem box12313_0_gram22_run : box12313_0_gram21_left.bind (run row12313Orientation.signs 23 0xa042403142a0431040b6b4a64296b086b0a2a0826082a0414031431064ba86b964b9a197a9b6a8b6a7b697b682b6) = box12313_0_gram22_run0 :=
  box12313_0_gram22_run0_eq

def box12313_0_gram22 : Tree 12 := .close 23 0xa042403142a0431040b6b4a64296b086b0a2a0826082a0414031431064ba86b964b9a197a9b6a8b6a7b697b682b6
private theorem box12313_0_gram22_checked : box12313_0_gram22.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box12313_0_gram22_run (by decide +kernel)

private def box12313_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram21_right.bind (run row12313Orientation.signs 32 0xb1a2a14242a02130321032a8b197a197a8b64296a276b29582957295b1a491a4a394a082a0412130431086b932a8a9b7a3b7a197a9b6a8b6a7b697b692b682b672b640314310))).map Grid.toRows)
private def box12313_0_gram23_run0 : Option (Grid 12) := box12313_0_gram23_run0Rows.map Grid.ofRows
private theorem box12313_0_gram23_run0_eq : (box12313_0_gram21_right.bind (run row12313Orientation.signs 32 0xb1a2a14242a02130321032a8b197a197a8b64296a276b29582957295b1a491a4a394a082a0412130431086b932a8a9b7a3b7a197a9b6a8b6a7b697b692b682b672b640314310)) = box12313_0_gram23_run0 := by decide +kernel

private def box12313_0_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram23_run0.bind (run row12313Orientation.signs 3 0xb1a2a14242a0))).map Grid.toRows)
private def box12313_0_gram23_run32 : Option (Grid 12) := box12313_0_gram23_run32Rows.map Grid.ofRows
private theorem box12313_0_gram23_run32_eq : (box12313_0_gram23_run0.bind (run row12313Orientation.signs 3 0xb1a2a14242a0)) = box12313_0_gram23_run32 := by decide +kernel

private theorem box12313_0_gram23_run : box12313_0_gram21_right.bind (run row12313Orientation.signs 35 0xb1a2a14242a02130321032a8b197a197a8b64296a276b29582957295b1a491a4a394a082a0412130431086b932a8a9b7a3b7a197a9b6a8b6a7b697b692b682b672b640314310) = box12313_0_gram23_run32 :=
  run_from_eq row12313Orientation.signs 32 3 0xb1a2a14242a02130321032a8b197a197a8b64296a276b29582957295b1a491a4a394a082a0412130431086b932a8a9b7a3b7a197a9b6a8b6a7b697b692b682b672b640314310 box12313_0_gram23_run0_eq (box12313_0_gram23_run32_eq)

def box12313_0_gram23 : Tree 12 := .close 35 0xb1a2a14242a02130321032a8b197a197a8b64296a276b29582957295b1a491a4a394a082a0412130431086b932a8a9b7a3b7a197a9b6a8b6a7b697b692b682b672b640314310
private theorem box12313_0_gram23_checked : box12313_0_gram23.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box12313_0_gram23_run (by decide +kernel)

def box12313_0_gram21 : Tree 12 := .split 10 0x403143104031437553b874a6829586b985b964b9 6 11 (-96974383498957) box12313_0_gram22 box12313_0_gram23
private theorem box12313_0_gram21_checked : box12313_0_gram21.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box12313_0_gram21_run box12313_0_gram21_left_eq box12313_0_gram21_right_eq box12313_0_gram22_checked box12313_0_gram23_checked

def box12313_0_gram17 : Tree 12 := .split 5 0x93b8a3b7a7b692b6b386 9 11 (-85065168438236) box12313_0_gram18 box12313_0_gram21
private theorem box12313_0_gram17_checked : box12313_0_gram17.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box12313_0_gram17_run box12313_0_gram17_left_eq box12313_0_gram17_right_eq box12313_0_gram18_checked box12313_0_gram21_checked

private def box12313_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram16_right.bind (run row12313Orientation.signs 3 0xa7b692b682b6))).map Grid.toRows)
private def box12313_0_gram24_run0 : Option (Grid 12) := box12313_0_gram24_run0Rows.map Grid.ofRows
private theorem box12313_0_gram24_run0_eq : (box12313_0_gram16_right.bind (run row12313Orientation.signs 3 0xa7b692b682b6)) = box12313_0_gram24_run0 := by decide +kernel

private theorem box12313_0_gram24_run : box12313_0_gram16_right.bind (run row12313Orientation.signs 3 0xa7b692b682b6) = box12313_0_gram24_run0 :=
  box12313_0_gram24_run0_eq

private def box12313_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram24_run0 0 0 9 11 (-85065168438236) false).map Grid.toRows)
private def box12313_0_gram24_left : Option (Grid 12) := box12313_0_gram24_leftRows.map Grid.ofRows
private theorem box12313_0_gram24_left_eq : splitChild? row12313Orientation.signs box12313_0_gram24_run0 0 0 9 11 (-85065168438236) false = box12313_0_gram24_left := by decide +kernel

private def box12313_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram24_run0 0 0 9 11 (-85065168438236) true).map Grid.toRows)
private def box12313_0_gram24_right : Option (Grid 12) := box12313_0_gram24_rightRows.map Grid.ofRows
private theorem box12313_0_gram24_right_eq : splitChild? row12313Orientation.signs box12313_0_gram24_run0 0 0 9 11 (-85065168438236) true = box12313_0_gram24_right := by decide +kernel

private def box12313_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram24_left.bind (run row12313Orientation.signs 31 0x30616031613063206310321061a46082a14242a02130a1206120321060a8a082a04182a3a18221303210213032a84296829586b985b964b9a3b7b39792b6))).map Grid.toRows)
private def box12313_0_gram25_run0 : Option (Grid 12) := box12313_0_gram25_run0Rows.map Grid.ofRows
private theorem box12313_0_gram25_run0_eq : (box12313_0_gram24_left.bind (run row12313Orientation.signs 31 0x30616031613063206310321061a46082a14242a02130a1206120321060a8a082a04182a3a18221303210213032a84296829586b985b964b9a3b7b39792b6)) = box12313_0_gram25_run0 := by decide +kernel

private theorem box12313_0_gram25_run : box12313_0_gram24_left.bind (run row12313Orientation.signs 31 0x30616031613063206310321061a46082a14242a02130a1206120321060a8a082a04182a3a18221303210213032a84296829586b985b964b9a3b7b39792b6) = box12313_0_gram25_run0 :=
  box12313_0_gram25_run0_eq

def box12313_0_gram25 : Tree 12 := .close 31 0x30616031613063206310321061a46082a14242a02130a1206120321060a8a082a04182a3a18221303210213032a84296829586b985b964b9a3b7b39792b6
private theorem box12313_0_gram25_checked : box12313_0_gram25.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram24_left = true :=
  Tree.checkToFrom_close_eq box12313_0_gram25_run (by decide +kernel)

private def box12313_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram24_right.bind (run row12313Orientation.signs 10 0x42a5a59665b965b8a9b6829586b985b9a9b797b6))).map Grid.toRows)
private def box12313_0_gram26_run0 : Option (Grid 12) := box12313_0_gram26_run0Rows.map Grid.ofRows
private theorem box12313_0_gram26_run0_eq : (box12313_0_gram24_right.bind (run row12313Orientation.signs 10 0x42a5a59665b965b8a9b6829586b985b9a9b797b6)) = box12313_0_gram26_run0 := by decide +kernel

private theorem box12313_0_gram26_run : box12313_0_gram24_right.bind (run row12313Orientation.signs 10 0x42a5a59665b965b8a9b6829586b985b9a9b797b6) = box12313_0_gram26_run0 :=
  box12313_0_gram26_run0_eq

private def box12313_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram26_run0 0 0 6 11 (-73155953377515) false).map Grid.toRows)
private def box12313_0_gram26_left : Option (Grid 12) := box12313_0_gram26_leftRows.map Grid.ofRows
private theorem box12313_0_gram26_left_eq : splitChild? row12313Orientation.signs box12313_0_gram26_run0 0 0 6 11 (-73155953377515) false = box12313_0_gram26_left := by decide +kernel

private def box12313_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram26_run0 0 0 6 11 (-73155953377515) true).map Grid.toRows)
private def box12313_0_gram26_right : Option (Grid 12) := box12313_0_gram26_rightRows.map Grid.ofRows
private theorem box12313_0_gram26_right_eq : splitChild? row12313Orientation.signs box12313_0_gram26_run0 0 0 6 11 (-73155953377515) true = box12313_0_gram26_right := by decide +kernel

private def box12313_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram26_left.bind (run row12313Orientation.signs 26 0x71955194917451422130321074a932a8a8b697a674a642968295926591a4213086b965b964b964a932a8a3b7a9b6a7b692b6b386))).map Grid.toRows)
private def box12313_0_gram27_run0 : Option (Grid 12) := box12313_0_gram27_run0Rows.map Grid.ofRows
private theorem box12313_0_gram27_run0_eq : (box12313_0_gram26_left.bind (run row12313Orientation.signs 26 0x71955194917451422130321074a932a8a8b697a674a642968295926591a4213086b965b964b964a932a8a3b7a9b6a7b692b6b386)) = box12313_0_gram27_run0 := by decide +kernel

private theorem box12313_0_gram27_run : box12313_0_gram26_left.bind (run row12313Orientation.signs 26 0x71955194917451422130321074a932a8a8b697a674a642968295926591a4213086b965b964b964a932a8a3b7a9b6a7b692b6b386) = box12313_0_gram27_run0 :=
  box12313_0_gram27_run0_eq

def box12313_0_gram27 : Tree 12 := .close 26 0x71955194917451422130321074a932a8a8b697a674a642968295926591a4213086b965b964b964a932a8a3b7a9b6a7b692b6b386
private theorem box12313_0_gram27_checked : box12313_0_gram27.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram26_left = true :=
  Tree.checkToFrom_close_eq box12313_0_gram27_run (by decide +kernel)

private def box12313_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram26_right.bind (run row12313Orientation.signs 19 0x917591a451a4a18251422130321032a8429682959265213065b964a932a8a3b7a9b6a7b692b6))).map Grid.toRows)
private def box12313_0_gram28_run0 : Option (Grid 12) := box12313_0_gram28_run0Rows.map Grid.ofRows
private theorem box12313_0_gram28_run0_eq : (box12313_0_gram26_right.bind (run row12313Orientation.signs 19 0x917591a451a4a18251422130321032a8429682959265213065b964a932a8a3b7a9b6a7b692b6)) = box12313_0_gram28_run0 := by decide +kernel

private theorem box12313_0_gram28_run : box12313_0_gram26_right.bind (run row12313Orientation.signs 19 0x917591a451a4a18251422130321032a8429682959265213065b964a932a8a3b7a9b6a7b692b6) = box12313_0_gram28_run0 :=
  box12313_0_gram28_run0_eq

def box12313_0_gram28 : Tree 12 := .close 19 0x917591a451a4a18251422130321032a8429682959265213065b964a932a8a3b7a9b6a7b692b6
private theorem box12313_0_gram28_checked : box12313_0_gram28.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram26_right = true :=
  Tree.checkToFrom_close_eq box12313_0_gram28_run (by decide +kernel)

def box12313_0_gram26 : Tree 12 := .split 10 0x42a5a59665b965b8a9b6829586b985b9a9b797b6 6 11 (-73155953377515) box12313_0_gram27 box12313_0_gram28
private theorem box12313_0_gram26_checked : box12313_0_gram26.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram24_right = true :=
  Tree.checkToFrom_split_eq box12313_0_gram26_run box12313_0_gram26_left_eq box12313_0_gram26_right_eq box12313_0_gram27_checked box12313_0_gram28_checked

def box12313_0_gram24 : Tree 12 := .split 3 0xa7b692b682b6 9 11 (-85065168438236) box12313_0_gram25 box12313_0_gram26
private theorem box12313_0_gram24_checked : box12313_0_gram24.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box12313_0_gram24_run box12313_0_gram24_left_eq box12313_0_gram24_right_eq box12313_0_gram25_checked box12313_0_gram26_checked

def box12313_0_gram16 : Tree 12 := .split 0 0x0 6 11 (-85065168438236) box12313_0_gram17 box12313_0_gram24
private theorem box12313_0_gram16_checked : box12313_0_gram16.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box12313_0_gram16_run box12313_0_gram16_left_eq box12313_0_gram16_right_eq box12313_0_gram17_checked box12313_0_gram24_checked

private def box12313_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram15_right.bind (run row12313Orientation.signs 32 0x619491747183745381a2536291526152a142514292712130632043103210519774a6429691a4403142a0648032602130a12043106082403132605120a0865086a076829543759265608285b965b984b953b8b38774a68295b985926587b986b985b965b964b965b8b98586b985b9b98585b98795b98585b9a9b7))).map Grid.toRows)
private def box12313_0_gram29_run0 : Option (Grid 12) := box12313_0_gram29_run0Rows.map Grid.ofRows
private theorem box12313_0_gram29_run0_eq : (box12313_0_gram15_right.bind (run row12313Orientation.signs 32 0x619491747183745381a2536291526152a142514292712130632043103210519774a6429691a4403142a0648032602130a12043106082403132605120a0865086a076829543759265608285b965b984b953b8b38774a68295b985926587b986b985b965b964b965b8b98586b985b9b98585b98795b98585b9a9b7)) = box12313_0_gram29_run0 := by decide +kernel

private def box12313_0_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram29_run0.bind (run row12313Orientation.signs 29 0x619491747183745381a2536291526152a142514292712130632043103210519774a6429691a4403142a0648032602130a1204310608240313260))).map Grid.toRows)
private def box12313_0_gram29_run32 : Option (Grid 12) := box12313_0_gram29_run32Rows.map Grid.ofRows
private theorem box12313_0_gram29_run32_eq : (box12313_0_gram29_run0.bind (run row12313Orientation.signs 29 0x619491747183745381a2536291526152a142514292712130632043103210519774a6429691a4403142a0648032602130a1204310608240313260)) = box12313_0_gram29_run32 := by decide +kernel

private theorem box12313_0_gram29_run : box12313_0_gram15_right.bind (run row12313Orientation.signs 61 0x619491747183745381a2536291526152a142514292712130632043103210519774a6429691a4403142a0648032602130a12043106082403132605120a0865086a076829543759265608285b965b984b953b8b38774a68295b985926587b986b985b965b964b965b8b98586b985b9b98585b98795b98585b9a9b7) = box12313_0_gram29_run32 :=
  run_from_eq row12313Orientation.signs 32 29 0x619491747183745381a2536291526152a142514292712130632043103210519774a6429691a4403142a0648032602130a12043106082403132605120a0865086a076829543759265608285b965b984b953b8b38774a68295b985926587b986b985b965b964b965b8b98586b985b9b98585b98795b98585b9a9b7 box12313_0_gram29_run0_eq (box12313_0_gram29_run32_eq)

def box12313_0_gram29 : Tree 12 := .close 61 0x619491747183745381a2536291526152a142514292712130632043103210519774a6429691a4403142a0648032602130a12043106082403132605120a0865086a076829543759265608285b965b984b953b8b38774a68295b985926587b986b985b965b964b965b8b98586b985b9b98585b98795b98585b9a9b7
private theorem box12313_0_gram29_checked : box12313_0_gram29.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box12313_0_gram29_run (by decide +kernel)

def box12313_0_gram15 : Tree 12 := .split 2 0xa7b6b386 9 11 (-61246738316794) box12313_0_gram16 box12313_0_gram29
private theorem box12313_0_gram15_checked : box12313_0_gram15.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box12313_0_gram15_run box12313_0_gram15_left_eq box12313_0_gram15_right_eq box12313_0_gram16_checked box12313_0_gram29_checked

private def box12313_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram14_right.bind (run row12313Orientation.signs 20 0xb6a7a7b6b6a7a7b6a5b6b6a765a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a665b8b6a7a7b6))).map Grid.toRows)
private def box12313_0_gram30_run0 : Option (Grid 12) := box12313_0_gram30_run0Rows.map Grid.ofRows
private theorem box12313_0_gram30_run0_eq : (box12313_0_gram14_right.bind (run row12313Orientation.signs 20 0xb6a7a7b6b6a7a7b6a5b6b6a765a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a665b8b6a7a7b6)) = box12313_0_gram30_run0 := by decide +kernel

private theorem box12313_0_gram30_run : box12313_0_gram14_right.bind (run row12313Orientation.signs 20 0xb6a7a7b6b6a7a7b6a5b6b6a765a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a665b8b6a7a7b6) = box12313_0_gram30_run0 :=
  box12313_0_gram30_run0_eq

private def box12313_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram30_run0 0 0 9 11 (-61246738316794) false).map Grid.toRows)
private def box12313_0_gram30_left : Option (Grid 12) := box12313_0_gram30_leftRows.map Grid.ofRows
private theorem box12313_0_gram30_left_eq : splitChild? row12313Orientation.signs box12313_0_gram30_run0 0 0 9 11 (-61246738316794) false = box12313_0_gram30_left := by decide +kernel

private def box12313_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_0_gram30_run0 0 0 9 11 (-61246738316794) true).map Grid.toRows)
private def box12313_0_gram30_right : Option (Grid 12) := box12313_0_gram30_rightRows.map Grid.ofRows
private theorem box12313_0_gram30_right_eq : splitChild? row12313Orientation.signs box12313_0_gram30_run0 0 0 9 11 (-61246738316794) true = box12313_0_gram30_right := by decide +kernel

private def box12313_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram30_left.bind (run row12313Orientation.signs 28 0x219792b672b697a6b286b29591a482a3927121303210a19791a4a132213032a8a3b7a9b6b386829585b9a9b763b7b38797b687b692b672b6))).map Grid.toRows)
private def box12313_0_gram31_run0 : Option (Grid 12) := box12313_0_gram31_run0Rows.map Grid.ofRows
private theorem box12313_0_gram31_run0_eq : (box12313_0_gram30_left.bind (run row12313Orientation.signs 28 0x219792b672b697a6b286b29591a482a3927121303210a19791a4a132213032a8a3b7a9b6b386829585b9a9b763b7b38797b687b692b672b6)) = box12313_0_gram31_run0 := by decide +kernel

private theorem box12313_0_gram31_run : box12313_0_gram30_left.bind (run row12313Orientation.signs 28 0x219792b672b697a6b286b29591a482a3927121303210a19791a4a132213032a8a3b7a9b6b386829585b9a9b763b7b38797b687b692b672b6) = box12313_0_gram31_run0 :=
  box12313_0_gram31_run0_eq

def box12313_0_gram31 : Tree 12 := .close 28 0x219792b672b697a6b286b29591a482a3927121303210a19791a4a132213032a8a3b7a9b6b386829585b9a9b763b7b38797b687b692b672b6
private theorem box12313_0_gram31_checked : box12313_0_gram31.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram30_left = true :=
  Tree.checkToFrom_close_eq box12313_0_gram31_run (by decide +kernel)

private def box12313_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram30_right.bind (run row12313Orientation.signs 32 0x219621869265826591a461a4a194a182615292712130512086b965b964a932a850a8a3b7a597a9b697b672b6b3868295b98591a485b9a9b763b7b6a7b387a7b697b687b692b5b2a5))).map Grid.toRows)
private def box12313_0_gram32_run0 : Option (Grid 12) := box12313_0_gram32_run0Rows.map Grid.ofRows
private theorem box12313_0_gram32_run0_eq : (box12313_0_gram30_right.bind (run row12313Orientation.signs 32 0x219621869265826591a461a4a194a182615292712130512086b965b964a932a850a8a3b7a597a9b697b672b6b3868295b98591a485b9a9b763b7b6a7b387a7b697b687b692b5b2a5)) = box12313_0_gram32_run0 := by decide +kernel

private def box12313_0_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_0_gram32_run0.bind (run row12313Orientation.signs 4 0x2196218692658265))).map Grid.toRows)
private def box12313_0_gram32_run32 : Option (Grid 12) := box12313_0_gram32_run32Rows.map Grid.ofRows
private theorem box12313_0_gram32_run32_eq : (box12313_0_gram32_run0.bind (run row12313Orientation.signs 4 0x2196218692658265)) = box12313_0_gram32_run32 := by decide +kernel

private theorem box12313_0_gram32_run : box12313_0_gram30_right.bind (run row12313Orientation.signs 36 0x219621869265826591a461a4a194a182615292712130512086b965b964a932a850a8a3b7a597a9b697b672b6b3868295b98591a485b9a9b763b7b6a7b387a7b697b687b692b5b2a5) = box12313_0_gram32_run32 :=
  run_from_eq row12313Orientation.signs 32 4 0x219621869265826591a461a4a194a182615292712130512086b965b964a932a850a8a3b7a597a9b697b672b6b3868295b98591a485b9a9b763b7b6a7b387a7b697b687b692b5b2a5 box12313_0_gram32_run0_eq (box12313_0_gram32_run32_eq)

def box12313_0_gram32 : Tree 12 := .close 36 0x219621869265826591a461a4a194a182615292712130512086b965b964a932a850a8a3b7a597a9b697b672b6b3868295b98591a485b9a9b763b7b6a7b387a7b697b687b692b5b2a5
private theorem box12313_0_gram32_checked : box12313_0_gram32.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram30_right = true :=
  Tree.checkToFrom_close_eq box12313_0_gram32_run (by decide +kernel)

def box12313_0_gram30 : Tree 12 := .split 20 0xb6a7a7b6b6a7a7b6a5b6b6a765a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a665b8b6a7a7b6 9 11 (-61246738316794) box12313_0_gram31 box12313_0_gram32
private theorem box12313_0_gram30_checked : box12313_0_gram30.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box12313_0_gram30_run box12313_0_gram30_left_eq box12313_0_gram30_right_eq box12313_0_gram31_checked box12313_0_gram32_checked

def box12313_0_gram14 : Tree 12 := .split 1 0x85b9 6 11 (-61246738316794) box12313_0_gram15 box12313_0_gram30
private theorem box12313_0_gram14_checked : box12313_0_gram14.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box12313_0_gram14_run box12313_0_gram14_left_eq box12313_0_gram14_right_eq box12313_0_gram15_checked box12313_0_gram30_checked

def box12313_0_gram8 : Tree 12 := .split 0 0x0 9 11 (-108883598559678) box12313_0_gram9 box12313_0_gram14
private theorem box12313_0_gram8_checked : box12313_0_gram8.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box12313_0_gram8_run box12313_0_gram8_left_eq box12313_0_gram8_right_eq box12313_0_gram9_checked box12313_0_gram14_checked

def box12313_0_gram0 : Tree 12 := .split 11 0x32102130321021303210a386a086a041403121303210 6 11 (-108883598559678) box12313_0_gram1 box12313_0_gram8
private theorem box12313_0_gram0_checked : box12313_0_gram0.checkToFrom row12313Orientation.signs (fun _ => false) box12313_0_start = true :=
  Tree.checkToFrom_split_eq box12313_0_gram0_run box12313_0_gram0_left_eq box12313_0_gram0_right_eq box12313_0_gram1_checked box12313_0_gram8_checked

def box12313_0 : CoherenceTree 12 := .box box12313_0_gram0

theorem box12313_0_checked : box12313_0.withAngles row12313Pattern row12313Orientation.signs row12313Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12313Pattern) (s := row12313Orientation.signs) (cuts := row12313Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12313_0_gram0)
    box12313_0_start_eq box12313_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
