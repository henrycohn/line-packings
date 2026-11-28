module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box08.Bounds

/-! # Gram checks for row 27689 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram4_right.bind (run row27689Orientation.signs 4 0x2130321021303210))).map Grid.toRows)
private def box27689_8_gram66_run0 : Option (Grid 12) := box27689_8_gram66_run0Rows.map Grid.ofRows
private theorem box27689_8_gram66_run0_eq : (box27689_8_gram4_right.bind (run row27689Orientation.signs 4 0x2130321021303210)) = box27689_8_gram66_run0 := by decide +kernel

private theorem box27689_8_gram66_run : box27689_8_gram4_right.bind (run row27689Orientation.signs 4 0x2130321021303210) = box27689_8_gram66_run0 :=
  box27689_8_gram66_run0_eq

private def box27689_8_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram66_run0 0 0 1 7 (-68451477373796) false).map Grid.toRows)
private def box27689_8_gram66_left : Option (Grid 12) := box27689_8_gram66_leftRows.map Grid.ofRows
private theorem box27689_8_gram66_left_eq : splitChild? row27689Orientation.signs box27689_8_gram66_run0 0 0 1 7 (-68451477373796) false = box27689_8_gram66_left := by decide +kernel

private def box27689_8_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram66_run0 0 0 1 7 (-68451477373796) true).map Grid.toRows)
private def box27689_8_gram66_right : Option (Grid 12) := box27689_8_gram66_rightRows.map Grid.ofRows
private theorem box27689_8_gram66_right_eq : splitChild? row27689Orientation.signs box27689_8_gram66_run0 0 0 1 7 (-68451477373796) true = box27689_8_gram66_right := by decide +kernel

private def box27689_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram66_left.bind (run row27689Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27689_8_gram67_run0 : Option (Grid 12) := box27689_8_gram67_run0Rows.map Grid.ofRows
private theorem box27689_8_gram67_run0_eq : (box27689_8_gram66_left.bind (run row27689Orientation.signs 2 0x31203271)) = box27689_8_gram67_run0 := by decide +kernel

private theorem box27689_8_gram67_run : box27689_8_gram66_left.bind (run row27689Orientation.signs 2 0x31203271) = box27689_8_gram67_run0 :=
  box27689_8_gram67_run0_eq

def box27689_8_gram67 : Tree 12 := .close 2 0x31203271
private theorem box27689_8_gram67_checked : box27689_8_gram67.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram66_left = true :=
  Tree.checkToFrom_close_eq box27689_8_gram67_run (by decide +kernel)

private theorem box27689_8_gram68_run : box27689_8_gram66_right.bind (run row27689Orientation.signs 0 0x0) = box27689_8_gram66_right :=
  run_from_zero row27689Orientation.signs 0 box27689_8_gram66_right

private def box27689_8_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram66_right 0 0 3 7 (161973164625161) false).map Grid.toRows)
private def box27689_8_gram68_left : Option (Grid 12) := box27689_8_gram68_leftRows.map Grid.ofRows
private theorem box27689_8_gram68_left_eq : splitChild? row27689Orientation.signs box27689_8_gram66_right 0 0 3 7 (161973164625161) false = box27689_8_gram68_left := by decide +kernel

private def box27689_8_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram66_right 0 0 3 7 (161973164625161) true).map Grid.toRows)
private def box27689_8_gram68_right : Option (Grid 12) := box27689_8_gram68_rightRows.map Grid.ofRows
private theorem box27689_8_gram68_right_eq : splitChild? row27689Orientation.signs box27689_8_gram66_right 0 0 3 7 (161973164625161) true = box27689_8_gram68_right := by decide +kernel

private def box27689_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram68_left.bind (run row27689Orientation.signs 2 0xa3878273))).map Grid.toRows)
private def box27689_8_gram69_run0 : Option (Grid 12) := box27689_8_gram69_run0Rows.map Grid.ofRows
private theorem box27689_8_gram69_run0_eq : (box27689_8_gram68_left.bind (run row27689Orientation.signs 2 0xa3878273)) = box27689_8_gram69_run0 := by decide +kernel

private theorem box27689_8_gram69_run : box27689_8_gram68_left.bind (run row27689Orientation.signs 2 0xa3878273) = box27689_8_gram69_run0 :=
  box27689_8_gram69_run0_eq

private def box27689_8_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram69_run0 0 0 1 7 (-45341255885944) false).map Grid.toRows)
private def box27689_8_gram69_left : Option (Grid 12) := box27689_8_gram69_leftRows.map Grid.ofRows
private theorem box27689_8_gram69_left_eq : splitChild? row27689Orientation.signs box27689_8_gram69_run0 0 0 1 7 (-45341255885944) false = box27689_8_gram69_left := by decide +kernel

private def box27689_8_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram69_run0 0 0 1 7 (-45341255885944) true).map Grid.toRows)
private def box27689_8_gram69_right : Option (Grid 12) := box27689_8_gram69_rightRows.map Grid.ofRows
private theorem box27689_8_gram69_right_eq : splitChild? row27689Orientation.signs box27689_8_gram69_run0 0 0 1 7 (-45341255885944) true = box27689_8_gram69_right := by decide +kernel

private def box27689_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram69_left.bind (run row27689Orientation.signs 10 0x758385a775a3752152a321303210213032717531))).map Grid.toRows)
private def box27689_8_gram70_run0 : Option (Grid 12) := box27689_8_gram70_run0Rows.map Grid.ofRows
private theorem box27689_8_gram70_run0_eq : (box27689_8_gram69_left.bind (run row27689Orientation.signs 10 0x758385a775a3752152a321303210213032717531)) = box27689_8_gram70_run0 := by decide +kernel

private theorem box27689_8_gram70_run : box27689_8_gram69_left.bind (run row27689Orientation.signs 10 0x758385a775a3752152a321303210213032717531) = box27689_8_gram70_run0 :=
  box27689_8_gram70_run0_eq

def box27689_8_gram70 : Tree 12 := .close 10 0x758385a775a3752152a321303210213032717531
private theorem box27689_8_gram70_checked : box27689_8_gram70.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram69_left = true :=
  Tree.checkToFrom_close_eq box27689_8_gram70_run (by decide +kernel)

private def box27689_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram69_right.bind (run row27689Orientation.signs 4 0x75a1a187a1744371))).map Grid.toRows)
private def box27689_8_gram71_run0 : Option (Grid 12) := box27689_8_gram71_run0Rows.map Grid.ofRows
private theorem box27689_8_gram71_run0_eq : (box27689_8_gram69_right.bind (run row27689Orientation.signs 4 0x75a1a187a1744371)) = box27689_8_gram71_run0 := by decide +kernel

private theorem box27689_8_gram71_run : box27689_8_gram69_right.bind (run row27689Orientation.signs 4 0x75a1a187a1744371) = box27689_8_gram71_run0 :=
  box27689_8_gram71_run0_eq

private def box27689_8_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram71_run0 0 0 3 7 (139403343787288) false).map Grid.toRows)
private def box27689_8_gram71_left : Option (Grid 12) := box27689_8_gram71_leftRows.map Grid.ofRows
private theorem box27689_8_gram71_left_eq : splitChild? row27689Orientation.signs box27689_8_gram71_run0 0 0 3 7 (139403343787288) false = box27689_8_gram71_left := by decide +kernel

private def box27689_8_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram71_run0 0 0 3 7 (139403343787288) true).map Grid.toRows)
private def box27689_8_gram71_right : Option (Grid 12) := box27689_8_gram71_rightRows.map Grid.ofRows
private theorem box27689_8_gram71_right_eq : splitChild? row27689Orientation.signs box27689_8_gram71_run0 0 0 3 7 (139403343787288) true = box27689_8_gram71_right := by decide +kernel

private def box27689_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram71_left.bind (run row27689Orientation.signs 32 0x8271218082712180b597b19797a395a3957182712180a94080739753a0517051403175a39143a0438043504343519541534154a3548775a38573a471a387a087a17575a380737031))).map Grid.toRows)
private def box27689_8_gram72_run0 : Option (Grid 12) := box27689_8_gram72_run0Rows.map Grid.ofRows
private theorem box27689_8_gram72_run0_eq : (box27689_8_gram71_left.bind (run row27689Orientation.signs 32 0x8271218082712180b597b19797a395a3957182712180a94080739753a0517051403175a39143a0438043504343519541534154a3548775a38573a471a387a087a17575a380737031)) = box27689_8_gram72_run0 := by decide +kernel

private def box27689_8_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram72_run0.bind (run row27689Orientation.signs 4 0x8271218082712180))).map Grid.toRows)
private def box27689_8_gram72_run32 : Option (Grid 12) := box27689_8_gram72_run32Rows.map Grid.ofRows
private theorem box27689_8_gram72_run32_eq : (box27689_8_gram72_run0.bind (run row27689Orientation.signs 4 0x8271218082712180)) = box27689_8_gram72_run32 := by decide +kernel

private theorem box27689_8_gram72_run : box27689_8_gram71_left.bind (run row27689Orientation.signs 36 0x8271218082712180b597b19797a395a3957182712180a94080739753a0517051403175a39143a0438043504343519541534154a3548775a38573a471a387a087a17575a380737031) = box27689_8_gram72_run32 :=
  run_from_eq row27689Orientation.signs 32 4 0x8271218082712180b597b19797a395a3957182712180a94080739753a0517051403175a39143a0438043504343519541534154a3548775a38573a471a387a087a17575a380737031 box27689_8_gram72_run0_eq (box27689_8_gram72_run32_eq)

private def box27689_8_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram72_run32 0 0 1 7 (-33786145142018) false).map Grid.toRows)
private def box27689_8_gram72_left : Option (Grid 12) := box27689_8_gram72_leftRows.map Grid.ofRows
private theorem box27689_8_gram72_left_eq : splitChild? row27689Orientation.signs box27689_8_gram72_run32 0 0 1 7 (-33786145142018) false = box27689_8_gram72_left := by decide +kernel

private def box27689_8_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram72_run32 0 0 1 7 (-33786145142018) true).map Grid.toRows)
private def box27689_8_gram72_right : Option (Grid 12) := box27689_8_gram72_rightRows.map Grid.ofRows
private theorem box27689_8_gram72_right_eq : splitChild? row27689Orientation.signs box27689_8_gram72_run32 0 0 1 7 (-33786145142018) true = box27689_8_gram72_right := by decide +kernel

private def box27689_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram72_left.bind (run row27689Orientation.signs 32 0x21b66175b281827176212180b197b1756175807475a3819398539753984391438043b562b281957182715271435170515341403176212180984085a784a7b597b19761a5b175807475a354a381739753a1539143804353714371827170512180))).map Grid.toRows)
private def box27689_8_gram73_run0 : Option (Grid 12) := box27689_8_gram73_run0Rows.map Grid.ofRows
private theorem box27689_8_gram73_run0_eq : (box27689_8_gram72_left.bind (run row27689Orientation.signs 32 0x21b66175b281827176212180b197b1756175807475a3819398539753984391438043b562b281957182715271435170515341403176212180984085a784a7b597b19761a5b175807475a354a381739753a1539143804353714371827170512180)) = box27689_8_gram73_run0 := by decide +kernel

private def box27689_8_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram73_run0.bind (run row27689Orientation.signs 16 0x21b66175b281827176212180b197b1756175807475a381939853975398439143))).map Grid.toRows)
private def box27689_8_gram73_run32 : Option (Grid 12) := box27689_8_gram73_run32Rows.map Grid.ofRows
private theorem box27689_8_gram73_run32_eq : (box27689_8_gram73_run0.bind (run row27689Orientation.signs 16 0x21b66175b281827176212180b197b1756175807475a381939853975398439143)) = box27689_8_gram73_run32 := by decide +kernel

private theorem box27689_8_gram73_run : box27689_8_gram72_left.bind (run row27689Orientation.signs 48 0x21b66175b281827176212180b197b1756175807475a3819398539753984391438043b562b281957182715271435170515341403176212180984085a784a7b597b19761a5b175807475a354a381739753a1539143804353714371827170512180) = box27689_8_gram73_run32 :=
  run_from_eq row27689Orientation.signs 32 16 0x21b66175b281827176212180b197b1756175807475a3819398539753984391438043b562b281957182715271435170515341403176212180984085a784a7b597b19761a5b175807475a354a381739753a1539143804353714371827170512180 box27689_8_gram73_run0_eq (box27689_8_gram73_run32_eq)

def box27689_8_gram73 : Tree 12 := .close 48 0x21b66175b281827176212180b197b1756175807475a3819398539753984391438043b562b281957182715271435170515341403176212180984085a784a7b597b19761a5b175807475a354a381739753a1539143804353714371827170512180
private theorem box27689_8_gram73_checked : box27689_8_gram73.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram72_left = true :=
  Tree.checkToFrom_close_eq box27689_8_gram73_run (by decide +kernel)

private def box27689_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram72_right.bind (run row27689Orientation.signs 4 0x8031817480747051))).map Grid.toRows)
private def box27689_8_gram74_run0 : Option (Grid 12) := box27689_8_gram74_run0Rows.map Grid.ofRows
private theorem box27689_8_gram74_run0_eq : (box27689_8_gram72_right.bind (run row27689Orientation.signs 4 0x8031817480747051)) = box27689_8_gram74_run0 := by decide +kernel

private theorem box27689_8_gram74_run : box27689_8_gram72_right.bind (run row27689Orientation.signs 4 0x8031817480747051) = box27689_8_gram74_run0 :=
  box27689_8_gram74_run0_eq

def box27689_8_gram74 : Tree 12 := .close 4 0x8031817480747051
private theorem box27689_8_gram74_checked : box27689_8_gram74.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram72_right = true :=
  Tree.checkToFrom_close_eq box27689_8_gram74_run (by decide +kernel)

def box27689_8_gram72 : Tree 12 := .split 36 0x8271218082712180b597b19797a395a3957182712180a94080739753a0517051403175a39143a0438043504343519541534154a3548775a38573a471a387a087a17575a380737031 1 7 (-33786145142018) box27689_8_gram73 box27689_8_gram74
private theorem box27689_8_gram72_checked : box27689_8_gram72.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram71_left = true :=
  Tree.checkToFrom_split_eq box27689_8_gram72_run box27689_8_gram72_left_eq box27689_8_gram72_right_eq box27689_8_gram73_checked box27689_8_gram74_checked

private def box27689_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram71_right.bind (run row27689Orientation.signs 5 0x758385a775a385737531))).map Grid.toRows)
private def box27689_8_gram75_run0 : Option (Grid 12) := box27689_8_gram75_run0Rows.map Grid.ofRows
private theorem box27689_8_gram75_run0_eq : (box27689_8_gram71_right.bind (run row27689Orientation.signs 5 0x758385a775a385737531)) = box27689_8_gram75_run0 := by decide +kernel

private theorem box27689_8_gram75_run : box27689_8_gram71_right.bind (run row27689Orientation.signs 5 0x758385a775a385737531) = box27689_8_gram75_run0 :=
  box27689_8_gram75_run0_eq

def box27689_8_gram75 : Tree 12 := .close 5 0x758385a775a385737531
private theorem box27689_8_gram75_checked : box27689_8_gram75.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram71_right = true :=
  Tree.checkToFrom_close_eq box27689_8_gram75_run (by decide +kernel)

def box27689_8_gram71 : Tree 12 := .split 4 0x75a1a187a1744371 3 7 (139403343787288) box27689_8_gram72 box27689_8_gram75
private theorem box27689_8_gram71_checked : box27689_8_gram71.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram69_right = true :=
  Tree.checkToFrom_split_eq box27689_8_gram71_run box27689_8_gram71_left_eq box27689_8_gram71_right_eq box27689_8_gram72_checked box27689_8_gram75_checked

def box27689_8_gram69 : Tree 12 := .split 2 0xa3878273 1 7 (-45341255885944) box27689_8_gram70 box27689_8_gram71
private theorem box27689_8_gram69_checked : box27689_8_gram69.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram68_left = true :=
  Tree.checkToFrom_split_eq box27689_8_gram69_run box27689_8_gram69_left_eq box27689_8_gram69_right_eq box27689_8_gram70_checked box27689_8_gram71_checked

private def box27689_8_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram68_right.bind (run row27689Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27689_8_gram76_run0 : Option (Grid 12) := box27689_8_gram76_run0Rows.map Grid.ofRows
private theorem box27689_8_gram76_run0_eq : (box27689_8_gram68_right.bind (run row27689Orientation.signs 1 0x7043)) = box27689_8_gram76_run0 := by decide +kernel

private theorem box27689_8_gram76_run : box27689_8_gram68_right.bind (run row27689Orientation.signs 1 0x7043) = box27689_8_gram76_run0 :=
  box27689_8_gram76_run0_eq

def box27689_8_gram76 : Tree 12 := .close 1 0x7043
private theorem box27689_8_gram76_checked : box27689_8_gram76.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram68_right = true :=
  Tree.checkToFrom_close_eq box27689_8_gram76_run (by decide +kernel)

def box27689_8_gram68 : Tree 12 := .split 0 0x0 3 7 (161973164625161) box27689_8_gram69 box27689_8_gram76
private theorem box27689_8_gram68_checked : box27689_8_gram68.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram66_right = true :=
  Tree.checkToFrom_split_eq box27689_8_gram68_run box27689_8_gram68_left_eq box27689_8_gram68_right_eq box27689_8_gram69_checked box27689_8_gram76_checked

def box27689_8_gram66 : Tree 12 := .split 4 0x2130321021303210 1 7 (-68451477373796) box27689_8_gram67 box27689_8_gram68
theorem box27689_8_gram66_checked : box27689_8_gram66.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box27689_8_gram66_run box27689_8_gram66_left_eq box27689_8_gram66_right_eq box27689_8_gram67_checked box27689_8_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
