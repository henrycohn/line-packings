module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27121 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27121_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27121Pattern row27121Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27121_7_start : Option (Grid 12) := box27121_7_startRows.map Grid.ofRows
private theorem box27121_7_start_eq : (some (angleStart row27121Pattern row27121Cuts (206373934487043, 206743370393976))) = box27121_7_start := by decide +kernel

private def box27121_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_7_start.bind (run row27121Orientation.signs 16 0x32102130321021303210a2b742b67495927554a350a3b043a043849190418531))).map Grid.toRows)
private def box27121_7_gram0_run0 : Option (Grid 12) := box27121_7_gram0_run0Rows.map Grid.ofRows
private theorem box27121_7_gram0_run0_eq : (box27121_7_start.bind (run row27121Orientation.signs 16 0x32102130321021303210a2b742b67495927554a350a3b043a043849190418531)) = box27121_7_gram0_run0 := by decide +kernel

private theorem box27121_7_gram0_run : box27121_7_start.bind (run row27121Orientation.signs 16 0x32102130321021303210a2b742b67495927554a350a3b043a043849190418531) = box27121_7_gram0_run0 :=
  box27121_7_gram0_run0_eq

private def box27121_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_7_gram0_run0 0 0 0 7 (113944985933378) false).map Grid.toRows)
private def box27121_7_gram0_left : Option (Grid 12) := box27121_7_gram0_leftRows.map Grid.ofRows
private theorem box27121_7_gram0_left_eq : splitChild? row27121Orientation.signs box27121_7_gram0_run0 0 0 0 7 (113944985933378) false = box27121_7_gram0_left := by decide +kernel

private def box27121_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_7_gram0_run0 0 0 0 7 (113944985933378) true).map Grid.toRows)
private def box27121_7_gram0_right : Option (Grid 12) := box27121_7_gram0_rightRows.map Grid.ofRows
private theorem box27121_7_gram0_right_eq : splitChild? row27121Orientation.signs box27121_7_gram0_run0 0 0 0 7 (113944985933378) true = box27121_7_gram0_right := by decide +kernel

private def box27121_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_7_gram0_left.bind (run row27121Orientation.signs 1 0xb072))).map Grid.toRows)
private def box27121_7_gram1_run0 : Option (Grid 12) := box27121_7_gram1_run0Rows.map Grid.ofRows
private theorem box27121_7_gram1_run0_eq : (box27121_7_gram0_left.bind (run row27121Orientation.signs 1 0xb072)) = box27121_7_gram1_run0 := by decide +kernel

private theorem box27121_7_gram1_run : box27121_7_gram0_left.bind (run row27121Orientation.signs 1 0xb072) = box27121_7_gram1_run0 :=
  box27121_7_gram1_run0_eq

private def box27121_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_7_gram1_run0 0 0 4 7 (-122592619270012) false).map Grid.toRows)
private def box27121_7_gram1_left : Option (Grid 12) := box27121_7_gram1_leftRows.map Grid.ofRows
private theorem box27121_7_gram1_left_eq : splitChild? row27121Orientation.signs box27121_7_gram1_run0 0 0 4 7 (-122592619270012) false = box27121_7_gram1_left := by decide +kernel

private def box27121_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_7_gram1_run0 0 0 4 7 (-122592619270012) true).map Grid.toRows)
private def box27121_7_gram1_right : Option (Grid 12) := box27121_7_gram1_rightRows.map Grid.ofRows
private theorem box27121_7_gram1_right_eq : splitChild? row27121Orientation.signs box27121_7_gram1_run0 0 0 4 7 (-122592619270012) true = box27121_7_gram1_right := by decide +kernel

private theorem box27121_7_gram2_run : box27121_7_gram1_left.bind (run row27121Orientation.signs 0 0x0) = box27121_7_gram1_left :=
  run_from_zero row27121Orientation.signs 0 box27121_7_gram1_left

private def box27121_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_7_gram1_left 0 0 0 7 (67545793703079) false).map Grid.toRows)
private def box27121_7_gram2_left : Option (Grid 12) := box27121_7_gram2_leftRows.map Grid.ofRows
private theorem box27121_7_gram2_left_eq : splitChild? row27121Orientation.signs box27121_7_gram1_left 0 0 0 7 (67545793703079) false = box27121_7_gram2_left := by decide +kernel

private def box27121_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_7_gram1_left 0 0 0 7 (67545793703079) true).map Grid.toRows)
private def box27121_7_gram2_right : Option (Grid 12) := box27121_7_gram2_rightRows.map Grid.ofRows
private theorem box27121_7_gram2_right_eq : splitChild? row27121Orientation.signs box27121_7_gram1_left 0 0 0 7 (67545793703079) true = box27121_7_gram2_right := by decide +kernel

private def box27121_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_7_gram2_left.bind (run row27121Orientation.signs 5 0x70bab0a7a0b4b072b740))).map Grid.toRows)
private def box27121_7_gram3_run0 : Option (Grid 12) := box27121_7_gram3_run0Rows.map Grid.ofRows
private theorem box27121_7_gram3_run0_eq : (box27121_7_gram2_left.bind (run row27121Orientation.signs 5 0x70bab0a7a0b4b072b740)) = box27121_7_gram3_run0 := by decide +kernel

private theorem box27121_7_gram3_run : box27121_7_gram2_left.bind (run row27121Orientation.signs 5 0x70bab0a7a0b4b072b740) = box27121_7_gram3_run0 :=
  box27121_7_gram3_run0_eq

def box27121_7_gram3 : Tree 12 := .close 5 0x70bab0a7a0b4b072b740
private theorem box27121_7_gram3_checked : box27121_7_gram3.checkToFrom row27121Orientation.signs (fun _ => false) box27121_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box27121_7_gram3_run (by decide +kernel)

private def box27121_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_7_gram2_right.bind (run row27121Orientation.signs 26 0x70a4a074a073a05350915371749073507130732073107195907571a47394a1947094a97450917490931090755091907550919072))).map Grid.toRows)
private def box27121_7_gram4_run0 : Option (Grid 12) := box27121_7_gram4_run0Rows.map Grid.ofRows
private theorem box27121_7_gram4_run0_eq : (box27121_7_gram2_right.bind (run row27121Orientation.signs 26 0x70a4a074a073a05350915371749073507130732073107195907571a47394a1947094a97450917490931090755091907550919072)) = box27121_7_gram4_run0 := by decide +kernel

private theorem box27121_7_gram4_run : box27121_7_gram2_right.bind (run row27121Orientation.signs 26 0x70a4a074a073a05350915371749073507130732073107195907571a47394a1947094a97450917490931090755091907550919072) = box27121_7_gram4_run0 :=
  box27121_7_gram4_run0_eq

def box27121_7_gram4 : Tree 12 := .close 26 0x70a4a074a073a05350915371749073507130732073107195907571a47394a1947094a97450917490931090755091907550919072
private theorem box27121_7_gram4_checked : box27121_7_gram4.checkToFrom row27121Orientation.signs (fun _ => false) box27121_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box27121_7_gram4_run (by decide +kernel)

def box27121_7_gram2 : Tree 12 := .split 0 0x0 0 7 (67545793703079) box27121_7_gram3 box27121_7_gram4
private theorem box27121_7_gram2_checked : box27121_7_gram2.checkToFrom row27121Orientation.signs (fun _ => false) box27121_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27121_7_gram2_run box27121_7_gram2_left_eq box27121_7_gram2_right_eq box27121_7_gram3_checked box27121_7_gram4_checked

private def box27121_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_7_gram1_right.bind (run row27121Orientation.signs 13 0x40a7a0979087a0b490b4b974a974b0748074706476b2b072b740))).map Grid.toRows)
private def box27121_7_gram5_run0 : Option (Grid 12) := box27121_7_gram5_run0Rows.map Grid.ofRows
private theorem box27121_7_gram5_run0_eq : (box27121_7_gram1_right.bind (run row27121Orientation.signs 13 0x40a7a0979087a0b490b4b974a974b0748074706476b2b072b740)) = box27121_7_gram5_run0 := by decide +kernel

private theorem box27121_7_gram5_run : box27121_7_gram1_right.bind (run row27121Orientation.signs 13 0x40a7a0979087a0b490b4b974a974b0748074706476b2b072b740) = box27121_7_gram5_run0 :=
  box27121_7_gram5_run0_eq

def box27121_7_gram5 : Tree 12 := .close 13 0x40a7a0979087a0b490b4b974a974b0748074706476b2b072b740
private theorem box27121_7_gram5_checked : box27121_7_gram5.checkToFrom row27121Orientation.signs (fun _ => false) box27121_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box27121_7_gram5_run (by decide +kernel)

def box27121_7_gram1 : Tree 12 := .split 1 0xb072 4 7 (-122592619270012) box27121_7_gram2 box27121_7_gram5
private theorem box27121_7_gram1_checked : box27121_7_gram1.checkToFrom row27121Orientation.signs (fun _ => false) box27121_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27121_7_gram1_run box27121_7_gram1_left_eq box27121_7_gram1_right_eq box27121_7_gram2_checked box27121_7_gram5_checked

private def box27121_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_7_gram0_right.bind (run row27121Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27121_7_gram6_run0 : Option (Grid 12) := box27121_7_gram6_run0Rows.map Grid.ofRows
private theorem box27121_7_gram6_run0_eq : (box27121_7_gram0_right.bind (run row27121Orientation.signs 1 0x7320)) = box27121_7_gram6_run0 := by decide +kernel

private theorem box27121_7_gram6_run : box27121_7_gram0_right.bind (run row27121Orientation.signs 1 0x7320) = box27121_7_gram6_run0 :=
  box27121_7_gram6_run0_eq

private def box27121_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_7_gram6_run0 0 0 4 7 (-122592619270012) false).map Grid.toRows)
private def box27121_7_gram6_left : Option (Grid 12) := box27121_7_gram6_leftRows.map Grid.ofRows
private theorem box27121_7_gram6_left_eq : splitChild? row27121Orientation.signs box27121_7_gram6_run0 0 0 4 7 (-122592619270012) false = box27121_7_gram6_left := by decide +kernel

private def box27121_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_7_gram6_run0 0 0 4 7 (-122592619270012) true).map Grid.toRows)
private def box27121_7_gram6_right : Option (Grid 12) := box27121_7_gram6_rightRows.map Grid.ofRows
private theorem box27121_7_gram6_right_eq : splitChild? row27121Orientation.signs box27121_7_gram6_run0 0 0 4 7 (-122592619270012) true = box27121_7_gram6_right := by decide +kernel

private theorem box27121_7_gram7_run : box27121_7_gram6_left.bind (run row27121Orientation.signs 0 0x0) = box27121_7_gram6_left :=
  run_from_zero row27121Orientation.signs 0 box27121_7_gram6_left

private def box27121_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_7_gram6_left 0 0 0 7 (160344178163677) false).map Grid.toRows)
private def box27121_7_gram7_left : Option (Grid 12) := box27121_7_gram7_leftRows.map Grid.ofRows
private theorem box27121_7_gram7_left_eq : splitChild? row27121Orientation.signs box27121_7_gram6_left 0 0 0 7 (160344178163677) false = box27121_7_gram7_left := by decide +kernel

private def box27121_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_7_gram6_left 0 0 0 7 (160344178163677) true).map Grid.toRows)
private def box27121_7_gram7_right : Option (Grid 12) := box27121_7_gram7_rightRows.map Grid.ofRows
private theorem box27121_7_gram7_right_eq : splitChild? row27121Orientation.signs box27121_7_gram6_left 0 0 0 7 (160344178163677) true = box27121_7_gram7_right := by decide +kernel

private def box27121_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_7_gram7_left.bind (run row27121Orientation.signs 2 0x60727340))).map Grid.toRows)
private def box27121_7_gram8_run0 : Option (Grid 12) := box27121_7_gram8_run0Rows.map Grid.ofRows
private theorem box27121_7_gram8_run0_eq : (box27121_7_gram7_left.bind (run row27121Orientation.signs 2 0x60727340)) = box27121_7_gram8_run0 := by decide +kernel

private theorem box27121_7_gram8_run : box27121_7_gram7_left.bind (run row27121Orientation.signs 2 0x60727340) = box27121_7_gram8_run0 :=
  box27121_7_gram8_run0_eq

private def box27121_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_7_gram8_run0 0 0 4 7 (-164667994831994) false).map Grid.toRows)
private def box27121_7_gram8_left : Option (Grid 12) := box27121_7_gram8_leftRows.map Grid.ofRows
private theorem box27121_7_gram8_left_eq : splitChild? row27121Orientation.signs box27121_7_gram8_run0 0 0 4 7 (-164667994831994) false = box27121_7_gram8_left := by decide +kernel

private def box27121_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_7_gram8_run0 0 0 4 7 (-164667994831994) true).map Grid.toRows)
private def box27121_7_gram8_right : Option (Grid 12) := box27121_7_gram8_rightRows.map Grid.ofRows
private theorem box27121_7_gram8_right_eq : splitChild? row27121Orientation.signs box27121_7_gram8_run0 0 0 4 7 (-164667994831994) true = box27121_7_gram8_right := by decide +kernel

private def box27121_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_7_gram8_left.bind (run row27121Orientation.signs 8 0xb7a8b3a8719571a4a194a974a8737340))).map Grid.toRows)
private def box27121_7_gram9_run0 : Option (Grid 12) := box27121_7_gram9_run0Rows.map Grid.ofRows
private theorem box27121_7_gram9_run0_eq : (box27121_7_gram8_left.bind (run row27121Orientation.signs 8 0xb7a8b3a8719571a4a194a974a8737340)) = box27121_7_gram9_run0 := by decide +kernel

private theorem box27121_7_gram9_run : box27121_7_gram8_left.bind (run row27121Orientation.signs 8 0xb7a8b3a8719571a4a194a974a8737340) = box27121_7_gram9_run0 :=
  box27121_7_gram9_run0_eq

private def box27121_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_7_gram9_run0 0 0 0 7 (137144582048527) false).map Grid.toRows)
private def box27121_7_gram9_left : Option (Grid 12) := box27121_7_gram9_leftRows.map Grid.ofRows
private theorem box27121_7_gram9_left_eq : splitChild? row27121Orientation.signs box27121_7_gram9_run0 0 0 0 7 (137144582048527) false = box27121_7_gram9_left := by decide +kernel

private def box27121_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_7_gram9_run0 0 0 0 7 (137144582048527) true).map Grid.toRows)
private def box27121_7_gram9_right : Option (Grid 12) := box27121_7_gram9_rightRows.map Grid.ofRows
private theorem box27121_7_gram9_right_eq : splitChild? row27121Orientation.signs box27121_7_gram9_run0 0 0 0 7 (137144582048527) true = box27121_7_gram9_right := by decide +kernel

private def box27121_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_7_gram9_left.bind (run row27121Orientation.signs 21 0x214021304210321042972197928142318270713021308296869592758273527380738571327073407130))).map Grid.toRows)
private def box27121_7_gram10_run0 : Option (Grid 12) := box27121_7_gram10_run0Rows.map Grid.ofRows
private theorem box27121_7_gram10_run0_eq : (box27121_7_gram9_left.bind (run row27121Orientation.signs 21 0x214021304210321042972197928142318270713021308296869592758273527380738571327073407130)) = box27121_7_gram10_run0 := by decide +kernel

private theorem box27121_7_gram10_run : box27121_7_gram9_left.bind (run row27121Orientation.signs 21 0x214021304210321042972197928142318270713021308296869592758273527380738571327073407130) = box27121_7_gram10_run0 :=
  box27121_7_gram10_run0_eq

def box27121_7_gram10 : Tree 12 := .close 21 0x214021304210321042972197928142318270713021308296869592758273527380738571327073407130
private theorem box27121_7_gram10_checked : box27121_7_gram10.checkToFrom row27121Orientation.signs (fun _ => false) box27121_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box27121_7_gram10_run (by decide +kernel)

private def box27121_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_7_gram9_right.bind (run row27121Orientation.signs 24 0x519885b686758175867376328791857132a07130632063b885b6b3a58695b573a273a073a07285713270734071307320))).map Grid.toRows)
private def box27121_7_gram11_run0 : Option (Grid 12) := box27121_7_gram11_run0Rows.map Grid.ofRows
private theorem box27121_7_gram11_run0_eq : (box27121_7_gram9_right.bind (run row27121Orientation.signs 24 0x519885b686758175867376328791857132a07130632063b885b6b3a58695b573a273a073a07285713270734071307320)) = box27121_7_gram11_run0 := by decide +kernel

private theorem box27121_7_gram11_run : box27121_7_gram9_right.bind (run row27121Orientation.signs 24 0x519885b686758175867376328791857132a07130632063b885b6b3a58695b573a273a073a07285713270734071307320) = box27121_7_gram11_run0 :=
  box27121_7_gram11_run0_eq

def box27121_7_gram11 : Tree 12 := .close 24 0x519885b686758175867376328791857132a07130632063b885b6b3a58695b573a273a073a07285713270734071307320
private theorem box27121_7_gram11_checked : box27121_7_gram11.checkToFrom row27121Orientation.signs (fun _ => false) box27121_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box27121_7_gram11_run (by decide +kernel)

def box27121_7_gram9 : Tree 12 := .split 8 0xb7a8b3a8719571a4a194a974a8737340 0 7 (137144582048527) box27121_7_gram10 box27121_7_gram11
private theorem box27121_7_gram9_checked : box27121_7_gram9.checkToFrom row27121Orientation.signs (fun _ => false) box27121_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box27121_7_gram9_run box27121_7_gram9_left_eq box27121_7_gram9_right_eq box27121_7_gram10_checked box27121_7_gram11_checked

private def box27121_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_7_gram8_right.bind (run row27121Orientation.signs 3 0x84a771957140))).map Grid.toRows)
private def box27121_7_gram12_run0 : Option (Grid 12) := box27121_7_gram12_run0Rows.map Grid.ofRows
private theorem box27121_7_gram12_run0_eq : (box27121_7_gram8_right.bind (run row27121Orientation.signs 3 0x84a771957140)) = box27121_7_gram12_run0 := by decide +kernel

private theorem box27121_7_gram12_run : box27121_7_gram8_right.bind (run row27121Orientation.signs 3 0x84a771957140) = box27121_7_gram12_run0 :=
  box27121_7_gram12_run0_eq

private def box27121_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_7_gram12_run0 0 0 0 7 (137144582048527) false).map Grid.toRows)
private def box27121_7_gram12_left : Option (Grid 12) := box27121_7_gram12_leftRows.map Grid.ofRows
private theorem box27121_7_gram12_left_eq : splitChild? row27121Orientation.signs box27121_7_gram12_run0 0 0 0 7 (137144582048527) false = box27121_7_gram12_left := by decide +kernel

private def box27121_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_7_gram12_run0 0 0 0 7 (137144582048527) true).map Grid.toRows)
private def box27121_7_gram12_right : Option (Grid 12) := box27121_7_gram12_rightRows.map Grid.ofRows
private theorem box27121_7_gram12_right_eq : splitChild? row27121Orientation.signs box27121_7_gram12_run0 0 0 0 7 (137144582048527) true = box27121_7_gram12_right := by decide +kernel

private def box27121_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_7_gram12_left.bind (run row27121Orientation.signs 31 0x60546042547160515041423171805470327087405410619842a7508785b686b48074a27381438043b532509173a084702130b3a8a0738073907232707340))).map Grid.toRows)
private def box27121_7_gram13_run0 : Option (Grid 12) := box27121_7_gram13_run0Rows.map Grid.ofRows
private theorem box27121_7_gram13_run0_eq : (box27121_7_gram12_left.bind (run row27121Orientation.signs 31 0x60546042547160515041423171805470327087405410619842a7508785b686b48074a27381438043b532509173a084702130b3a8a0738073907232707340)) = box27121_7_gram13_run0 := by decide +kernel

private theorem box27121_7_gram13_run : box27121_7_gram12_left.bind (run row27121Orientation.signs 31 0x60546042547160515041423171805470327087405410619842a7508785b686b48074a27381438043b532509173a084702130b3a8a0738073907232707340) = box27121_7_gram13_run0 :=
  box27121_7_gram13_run0_eq

def box27121_7_gram13 : Tree 12 := .close 31 0x60546042547160515041423171805470327087405410619842a7508785b686b48074a27381438043b532509173a084702130b3a8a0738073907232707340
private theorem box27121_7_gram13_checked : box27121_7_gram13.checkToFrom row27121Orientation.signs (fun _ => false) box27121_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box27121_7_gram13_run (by decide +kernel)

private def box27121_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_7_gram12_right.bind (run row27121Orientation.signs 21 0x809490748043907292818471827071407130213082968695927582735273807385713270734071307320))).map Grid.toRows)
private def box27121_7_gram14_run0 : Option (Grid 12) := box27121_7_gram14_run0Rows.map Grid.ofRows
private theorem box27121_7_gram14_run0_eq : (box27121_7_gram12_right.bind (run row27121Orientation.signs 21 0x809490748043907292818471827071407130213082968695927582735273807385713270734071307320)) = box27121_7_gram14_run0 := by decide +kernel

private theorem box27121_7_gram14_run : box27121_7_gram12_right.bind (run row27121Orientation.signs 21 0x809490748043907292818471827071407130213082968695927582735273807385713270734071307320) = box27121_7_gram14_run0 :=
  box27121_7_gram14_run0_eq

def box27121_7_gram14 : Tree 12 := .close 21 0x809490748043907292818471827071407130213082968695927582735273807385713270734071307320
private theorem box27121_7_gram14_checked : box27121_7_gram14.checkToFrom row27121Orientation.signs (fun _ => false) box27121_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box27121_7_gram14_run (by decide +kernel)

def box27121_7_gram12 : Tree 12 := .split 3 0x84a771957140 0 7 (137144582048527) box27121_7_gram13 box27121_7_gram14
private theorem box27121_7_gram12_checked : box27121_7_gram12.checkToFrom row27121Orientation.signs (fun _ => false) box27121_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box27121_7_gram12_run box27121_7_gram12_left_eq box27121_7_gram12_right_eq box27121_7_gram13_checked box27121_7_gram14_checked

def box27121_7_gram8 : Tree 12 := .split 2 0x60727340 4 7 (-164667994831994) box27121_7_gram9 box27121_7_gram12
private theorem box27121_7_gram8_checked : box27121_7_gram8.checkToFrom row27121Orientation.signs (fun _ => false) box27121_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box27121_7_gram8_run box27121_7_gram8_left_eq box27121_7_gram8_right_eq box27121_7_gram9_checked box27121_7_gram12_checked

private def box27121_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_7_gram7_right.bind (run row27121Orientation.signs 11 0x732073a832a7a873a273732073a832a7a87373407320))).map Grid.toRows)
private def box27121_7_gram15_run0 : Option (Grid 12) := box27121_7_gram15_run0Rows.map Grid.ofRows
private theorem box27121_7_gram15_run0_eq : (box27121_7_gram7_right.bind (run row27121Orientation.signs 11 0x732073a832a7a873a273732073a832a7a87373407320)) = box27121_7_gram15_run0 := by decide +kernel

private theorem box27121_7_gram15_run : box27121_7_gram7_right.bind (run row27121Orientation.signs 11 0x732073a832a7a873a273732073a832a7a87373407320) = box27121_7_gram15_run0 :=
  box27121_7_gram15_run0_eq

def box27121_7_gram15 : Tree 12 := .close 11 0x732073a832a7a873a273732073a832a7a87373407320
private theorem box27121_7_gram15_checked : box27121_7_gram15.checkToFrom row27121Orientation.signs (fun _ => false) box27121_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box27121_7_gram15_run (by decide +kernel)

def box27121_7_gram7 : Tree 12 := .split 0 0x0 0 7 (160344178163677) box27121_7_gram8 box27121_7_gram15
private theorem box27121_7_gram7_checked : box27121_7_gram7.checkToFrom row27121Orientation.signs (fun _ => false) box27121_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box27121_7_gram7_run box27121_7_gram7_left_eq box27121_7_gram7_right_eq box27121_7_gram8_checked box27121_7_gram15_checked

private def box27121_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_7_gram6_right.bind (run row27121Orientation.signs 16 0x6074764260427032324142313240214073a842a7a897a29792b6b9a57694a974))).map Grid.toRows)
private def box27121_7_gram16_run0 : Option (Grid 12) := box27121_7_gram16_run0Rows.map Grid.ofRows
private theorem box27121_7_gram16_run0_eq : (box27121_7_gram6_right.bind (run row27121Orientation.signs 16 0x6074764260427032324142313240214073a842a7a897a29792b6b9a57694a974)) = box27121_7_gram16_run0 := by decide +kernel

private theorem box27121_7_gram16_run : box27121_7_gram6_right.bind (run row27121Orientation.signs 16 0x6074764260427032324142313240214073a842a7a897a29792b6b9a57694a974) = box27121_7_gram16_run0 :=
  box27121_7_gram16_run0_eq

def box27121_7_gram16 : Tree 12 := .close 16 0x6074764260427032324142313240214073a842a7a897a29792b6b9a57694a974
private theorem box27121_7_gram16_checked : box27121_7_gram16.checkToFrom row27121Orientation.signs (fun _ => false) box27121_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box27121_7_gram16_run (by decide +kernel)

def box27121_7_gram6 : Tree 12 := .split 1 0x7320 4 7 (-122592619270012) box27121_7_gram7 box27121_7_gram16
private theorem box27121_7_gram6_checked : box27121_7_gram6.checkToFrom row27121Orientation.signs (fun _ => false) box27121_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27121_7_gram6_run box27121_7_gram6_left_eq box27121_7_gram6_right_eq box27121_7_gram7_checked box27121_7_gram16_checked

def box27121_7_gram0 : Tree 12 := .split 16 0x32102130321021303210a2b742b67495927554a350a3b043a043849190418531 0 7 (113944985933378) box27121_7_gram1 box27121_7_gram6
private theorem box27121_7_gram0_checked : box27121_7_gram0.checkToFrom row27121Orientation.signs (fun _ => false) box27121_7_start = true :=
  Tree.checkToFrom_split_eq box27121_7_gram0_run box27121_7_gram0_left_eq box27121_7_gram0_right_eq box27121_7_gram1_checked box27121_7_gram6_checked

def box27121_7 : CoherenceTree 12 := .box box27121_7_gram0

theorem box27121_7_checked : box27121_7.withAngles row27121Pattern row27121Orientation.signs row27121Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27121Pattern) (s := row27121Orientation.signs) (cuts := row27121Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27121_7_gram0)
    box27121_7_start_eq box27121_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
