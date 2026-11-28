module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box12.Bounds

/-! # Gram checks for row 10458 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10458_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram10_right.bind (run row10458Orientation.signs 30 0x90a4a043a341a0414031a197a74182313270823021304310a19898747183874381438043704340313270874043107043403143104031431040314310))).map Grid.toRows)
private def box10458_12_gram52_run0 : Option (Grid 12) := box10458_12_gram52_run0Rows.map Grid.ofRows
private theorem box10458_12_gram52_run0_eq : (box10458_12_gram10_right.bind (run row10458Orientation.signs 30 0x90a4a043a341a0414031a197a74182313270823021304310a19898747183874381438043704340313270874043107043403143104031431040314310)) = box10458_12_gram52_run0 := by decide +kernel

private theorem box10458_12_gram52_run : box10458_12_gram10_right.bind (run row10458Orientation.signs 30 0x90a4a043a341a0414031a197a74182313270823021304310a19898747183874381438043704340313270874043107043403143104031431040314310) = box10458_12_gram52_run0 :=
  box10458_12_gram52_run0_eq

private def box10458_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram52_run0 0 0 3 9 (-87456498500359) false).map Grid.toRows)
private def box10458_12_gram52_left : Option (Grid 12) := box10458_12_gram52_leftRows.map Grid.ofRows
private theorem box10458_12_gram52_left_eq : splitChild? row10458Orientation.signs box10458_12_gram52_run0 0 0 3 9 (-87456498500359) false = box10458_12_gram52_left := by decide +kernel

private def box10458_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram52_run0 0 0 3 9 (-87456498500359) true).map Grid.toRows)
private def box10458_12_gram52_right : Option (Grid 12) := box10458_12_gram52_rightRows.map Grid.ofRows
private theorem box10458_12_gram52_right_eq : splitChild? row10458Orientation.signs box10458_12_gram52_run0 0 0 3 9 (-87456498500359) true = box10458_12_gram52_right := by decide +kernel

private def box10458_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram52_left.bind (run row10458Orientation.signs 32 0x82b6b27121303290928682b6b271a8402130431086bab3a8b19890a4b9a37183984387438143a0438043a34140313290a8404310b0a690a4b183a043804340314310b3a860a8a3978271a741a34140314310))).map Grid.toRows)
private def box10458_12_gram53_run0 : Option (Grid 12) := box10458_12_gram53_run0Rows.map Grid.ofRows
private theorem box10458_12_gram53_run0_eq : (box10458_12_gram52_left.bind (run row10458Orientation.signs 32 0x82b6b27121303290928682b6b271a8402130431086bab3a8b19890a4b9a37183984387438143a0438043a34140313290a8404310b0a690a4b183a043804340314310b3a860a8a3978271a741a34140314310)) = box10458_12_gram53_run0 := by decide +kernel

private def box10458_12_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram53_run0.bind (run row10458Orientation.signs 9 0x82b6b27121303290928682b6b271a8402130))).map Grid.toRows)
private def box10458_12_gram53_run32 : Option (Grid 12) := box10458_12_gram53_run32Rows.map Grid.ofRows
private theorem box10458_12_gram53_run32_eq : (box10458_12_gram53_run0.bind (run row10458Orientation.signs 9 0x82b6b27121303290928682b6b271a8402130)) = box10458_12_gram53_run32 := by decide +kernel

private theorem box10458_12_gram53_run : box10458_12_gram52_left.bind (run row10458Orientation.signs 41 0x82b6b27121303290928682b6b271a8402130431086bab3a8b19890a4b9a37183984387438143a0438043a34140313290a8404310b0a690a4b183a043804340314310b3a860a8a3978271a741a34140314310) = box10458_12_gram53_run32 :=
  run_from_eq row10458Orientation.signs 32 9 0x82b6b27121303290928682b6b271a8402130431086bab3a8b19890a4b9a37183984387438143a0438043a34140313290a8404310b0a690a4b183a043804340314310b3a860a8a3978271a741a34140314310 box10458_12_gram53_run0_eq (box10458_12_gram53_run32_eq)

private def box10458_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram53_run32 0 0 3 9 (-107768652374050) false).map Grid.toRows)
private def box10458_12_gram53_left : Option (Grid 12) := box10458_12_gram53_leftRows.map Grid.ofRows
private theorem box10458_12_gram53_left_eq : splitChild? row10458Orientation.signs box10458_12_gram53_run32 0 0 3 9 (-107768652374050) false = box10458_12_gram53_left := by decide +kernel

private def box10458_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram53_run32 0 0 3 9 (-107768652374050) true).map Grid.toRows)
private def box10458_12_gram53_right : Option (Grid 12) := box10458_12_gram53_rightRows.map Grid.ofRows
private theorem box10458_12_gram53_right_eq : splitChild? row10458Orientation.signs box10458_12_gram53_run32 0 0 3 9 (-107768652374050) true = box10458_12_gram53_right := by decide +kernel

private def box10458_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram53_left.bind (run row10458Orientation.signs 1 0x9043))).map Grid.toRows)
private def box10458_12_gram54_run0 : Option (Grid 12) := box10458_12_gram54_run0Rows.map Grid.ofRows
private theorem box10458_12_gram54_run0_eq : (box10458_12_gram53_left.bind (run row10458Orientation.signs 1 0x9043)) = box10458_12_gram54_run0 := by decide +kernel

private theorem box10458_12_gram54_run : box10458_12_gram53_left.bind (run row10458Orientation.signs 1 0x9043) = box10458_12_gram54_run0 :=
  box10458_12_gram54_run0_eq

def box10458_12_gram54 : Tree 12 := .close 1 0x9043
private theorem box10458_12_gram54_checked : box10458_12_gram54.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram53_left = true :=
  Tree.checkToFrom_close_eq box10458_12_gram54_run (by decide +kernel)

private def box10458_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram53_right.bind (run row10458Orientation.signs 32 0xb840b420b0a842b6a0b4b2a3b0624231b4a064a03290ba80b480a840a340a2402130a0b8b3a8b0a89286b2a3a243b06242313290a8402130642082b64296928690a4b2a3a243a043423132902130b3a8a39782b69286b2a39843a24342313290))).map Grid.toRows)
private def box10458_12_gram55_run0 : Option (Grid 12) := box10458_12_gram55_run0Rows.map Grid.ofRows
private theorem box10458_12_gram55_run0_eq : (box10458_12_gram53_right.bind (run row10458Orientation.signs 32 0xb840b420b0a842b6a0b4b2a3b0624231b4a064a03290ba80b480a840a340a2402130a0b8b3a8b0a89286b2a3a243b06242313290a8402130642082b64296928690a4b2a3a243a043423132902130b3a8a39782b69286b2a39843a24342313290)) = box10458_12_gram55_run0 := by decide +kernel

private def box10458_12_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram55_run0.bind (run row10458Orientation.signs 16 0xb840b420b0a842b6a0b4b2a3b0624231b4a064a03290ba80b480a840a340a240))).map Grid.toRows)
private def box10458_12_gram55_run32 : Option (Grid 12) := box10458_12_gram55_run32Rows.map Grid.ofRows
private theorem box10458_12_gram55_run32_eq : (box10458_12_gram55_run0.bind (run row10458Orientation.signs 16 0xb840b420b0a842b6a0b4b2a3b0624231b4a064a03290ba80b480a840a340a240)) = box10458_12_gram55_run32 := by decide +kernel

private theorem box10458_12_gram55_run : box10458_12_gram53_right.bind (run row10458Orientation.signs 48 0xb840b420b0a842b6a0b4b2a3b0624231b4a064a03290ba80b480a840a340a2402130a0b8b3a8b0a89286b2a3a243b06242313290a8402130642082b64296928690a4b2a3a243a043423132902130b3a8a39782b69286b2a39843a24342313290) = box10458_12_gram55_run32 :=
  run_from_eq row10458Orientation.signs 32 16 0xb840b420b0a842b6a0b4b2a3b0624231b4a064a03290ba80b480a840a340a2402130a0b8b3a8b0a89286b2a3a243b06242313290a8402130642082b64296928690a4b2a3a243a043423132902130b3a8a39782b69286b2a39843a24342313290 box10458_12_gram55_run0_eq (box10458_12_gram55_run32_eq)

def box10458_12_gram55 : Tree 12 := .close 48 0xb840b420b0a842b6a0b4b2a3b0624231b4a064a03290ba80b480a840a340a2402130a0b8b3a8b0a89286b2a3a243b06242313290a8402130642082b64296928690a4b2a3a243a043423132902130b3a8a39782b69286b2a39843a24342313290
private theorem box10458_12_gram55_checked : box10458_12_gram55.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram53_right = true :=
  Tree.checkToFrom_close_eq box10458_12_gram55_run (by decide +kernel)

def box10458_12_gram53 : Tree 12 := .split 41 0x82b6b27121303290928682b6b271a8402130431086bab3a8b19890a4b9a37183984387438143a0438043a34140313290a8404310b0a690a4b183a043804340314310b3a860a8a3978271a741a34140314310 3 9 (-107768652374050) box10458_12_gram54 box10458_12_gram55
private theorem box10458_12_gram53_checked : box10458_12_gram53.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram52_left = true :=
  Tree.checkToFrom_split_eq box10458_12_gram53_run box10458_12_gram53_left_eq box10458_12_gram53_right_eq box10458_12_gram54_checked box10458_12_gram55_checked

private def box10458_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram52_right.bind (run row10458Orientation.signs 16 0x829698a386908290a8409840a3409230a394a094907390438043704393724310))).map Grid.toRows)
private def box10458_12_gram56_run0 : Option (Grid 12) := box10458_12_gram56_run0Rows.map Grid.ofRows
private theorem box10458_12_gram56_run0_eq : (box10458_12_gram52_right.bind (run row10458Orientation.signs 16 0x829698a386908290a8409840a3409230a394a094907390438043704393724310)) = box10458_12_gram56_run0 := by decide +kernel

private theorem box10458_12_gram56_run : box10458_12_gram52_right.bind (run row10458Orientation.signs 16 0x829698a386908290a8409840a3409230a394a094907390438043704393724310) = box10458_12_gram56_run0 :=
  box10458_12_gram56_run0_eq

def box10458_12_gram56 : Tree 12 := .close 16 0x829698a386908290a8409840a3409230a394a094907390438043704393724310
private theorem box10458_12_gram56_checked : box10458_12_gram56.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram52_right = true :=
  Tree.checkToFrom_close_eq box10458_12_gram56_run (by decide +kernel)

def box10458_12_gram52 : Tree 12 := .split 30 0x90a4a043a341a0414031a197a74182313270823021304310a19898747183874381438043704340313270874043107043403143104031431040314310 3 9 (-87456498500359) box10458_12_gram53 box10458_12_gram56
theorem box10458_12_gram52_checked : box10458_12_gram52.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box10458_12_gram52_run box10458_12_gram52_left_eq box10458_12_gram52_right_eq box10458_12_gram53_checked box10458_12_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
