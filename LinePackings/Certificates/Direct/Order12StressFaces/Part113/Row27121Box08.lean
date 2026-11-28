module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27121 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27121_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27121Pattern row27121Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27121_8_start : Option (Grid 12) := box27121_8_startRows.map Grid.ofRows
private theorem box27121_8_start_eq : (some (angleStart row27121Pattern row27121Cuts (206743370393976, 207112806300908))) = box27121_8_start := by decide +kernel

private def box27121_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_8_start.bind (run row27121Orientation.signs 21 0x321021303210213032102130a2b742b67495739571959275a9b454a350a3a153b043a043938190418531))).map Grid.toRows)
private def box27121_8_gram0_run0 : Option (Grid 12) := box27121_8_gram0_run0Rows.map Grid.ofRows
private theorem box27121_8_gram0_run0_eq : (box27121_8_start.bind (run row27121Orientation.signs 21 0x321021303210213032102130a2b742b67495739571959275a9b454a350a3a153b043a043938190418531)) = box27121_8_gram0_run0 := by decide +kernel

private theorem box27121_8_gram0_run : box27121_8_start.bind (run row27121Orientation.signs 21 0x321021303210213032102130a2b742b67495739571959275a9b454a350a3a153b043a043938190418531) = box27121_8_gram0_run0 :=
  box27121_8_gram0_run0_eq

private def box27121_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_8_gram0_run0 0 0 0 7 (114671920349500) false).map Grid.toRows)
private def box27121_8_gram0_left : Option (Grid 12) := box27121_8_gram0_leftRows.map Grid.ofRows
private theorem box27121_8_gram0_left_eq : splitChild? row27121Orientation.signs box27121_8_gram0_run0 0 0 0 7 (114671920349500) false = box27121_8_gram0_left := by decide +kernel

private def box27121_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_8_gram0_run0 0 0 0 7 (114671920349500) true).map Grid.toRows)
private def box27121_8_gram0_right : Option (Grid 12) := box27121_8_gram0_rightRows.map Grid.ofRows
private theorem box27121_8_gram0_right_eq : splitChild? row27121Orientation.signs box27121_8_gram0_run0 0 0 0 7 (114671920349500) true = box27121_8_gram0_right := by decide +kernel

private def box27121_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_8_gram0_left.bind (run row27121Orientation.signs 1 0xb072))).map Grid.toRows)
private def box27121_8_gram1_run0 : Option (Grid 12) := box27121_8_gram1_run0Rows.map Grid.ofRows
private theorem box27121_8_gram1_run0_eq : (box27121_8_gram0_left.bind (run row27121Orientation.signs 1 0xb072)) = box27121_8_gram1_run0 := by decide +kernel

private theorem box27121_8_gram1_run : box27121_8_gram0_left.bind (run row27121Orientation.signs 1 0xb072) = box27121_8_gram1_run0 :=
  box27121_8_gram1_run0_eq

private def box27121_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_8_gram1_run0 0 0 4 7 (-123950781345937) false).map Grid.toRows)
private def box27121_8_gram1_left : Option (Grid 12) := box27121_8_gram1_leftRows.map Grid.ofRows
private theorem box27121_8_gram1_left_eq : splitChild? row27121Orientation.signs box27121_8_gram1_run0 0 0 4 7 (-123950781345937) false = box27121_8_gram1_left := by decide +kernel

private def box27121_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_8_gram1_run0 0 0 4 7 (-123950781345937) true).map Grid.toRows)
private def box27121_8_gram1_right : Option (Grid 12) := box27121_8_gram1_rightRows.map Grid.ofRows
private theorem box27121_8_gram1_right_eq : splitChild? row27121Orientation.signs box27121_8_gram1_run0 0 0 4 7 (-123950781345937) true = box27121_8_gram1_right := by decide +kernel

private theorem box27121_8_gram2_run : box27121_8_gram1_left.bind (run row27121Orientation.signs 0 0x0) = box27121_8_gram1_left :=
  run_from_zero row27121Orientation.signs 0 box27121_8_gram1_left

private def box27121_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_8_gram1_left 0 0 0 7 (68451477373796) false).map Grid.toRows)
private def box27121_8_gram2_left : Option (Grid 12) := box27121_8_gram2_leftRows.map Grid.ofRows
private theorem box27121_8_gram2_left_eq : splitChild? row27121Orientation.signs box27121_8_gram1_left 0 0 0 7 (68451477373796) false = box27121_8_gram2_left := by decide +kernel

private def box27121_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_8_gram1_left 0 0 0 7 (68451477373796) true).map Grid.toRows)
private def box27121_8_gram2_right : Option (Grid 12) := box27121_8_gram2_rightRows.map Grid.ofRows
private theorem box27121_8_gram2_right_eq : splitChild? row27121Orientation.signs box27121_8_gram1_left 0 0 0 7 (68451477373796) true = box27121_8_gram2_right := by decide +kernel

private def box27121_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_8_gram2_left.bind (run row27121Orientation.signs 5 0x70bab0a7a0b4b072b740))).map Grid.toRows)
private def box27121_8_gram3_run0 : Option (Grid 12) := box27121_8_gram3_run0Rows.map Grid.ofRows
private theorem box27121_8_gram3_run0_eq : (box27121_8_gram2_left.bind (run row27121Orientation.signs 5 0x70bab0a7a0b4b072b740)) = box27121_8_gram3_run0 := by decide +kernel

private theorem box27121_8_gram3_run : box27121_8_gram2_left.bind (run row27121Orientation.signs 5 0x70bab0a7a0b4b072b740) = box27121_8_gram3_run0 :=
  box27121_8_gram3_run0_eq

def box27121_8_gram3 : Tree 12 := .close 5 0x70bab0a7a0b4b072b740
private theorem box27121_8_gram3_checked : box27121_8_gram3.checkToFrom row27121Orientation.signs (fun _ => false) box27121_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27121_8_gram3_run (by decide +kernel)

private def box27121_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_8_gram2_right.bind (run row27121Orientation.signs 32 0x7540543054105387508785b68695709475a385738073b532879150915371527032707350713073207310b3a885b6869571959075709475a3a8738573b532509171903270735071307320907571a47394a1947094a974509174909310b3a89075509190755091907550919072))).map Grid.toRows)
private def box27121_8_gram4_run0 : Option (Grid 12) := box27121_8_gram4_run0Rows.map Grid.ofRows
private theorem box27121_8_gram4_run0_eq : (box27121_8_gram2_right.bind (run row27121Orientation.signs 32 0x7540543054105387508785b68695709475a385738073b532879150915371527032707350713073207310b3a885b6869571959075709475a3a8738573b532509171903270735071307320907571a47394a1947094a974509174909310b3a89075509190755091907550919072)) = box27121_8_gram4_run0 := by decide +kernel

private def box27121_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_8_gram4_run0.bind (run row27121Orientation.signs 22 0x7540543054105387508785b68695709475a385738073b532879150915371527032707350713073207310b3a8))).map Grid.toRows)
private def box27121_8_gram4_run32 : Option (Grid 12) := box27121_8_gram4_run32Rows.map Grid.ofRows
private theorem box27121_8_gram4_run32_eq : (box27121_8_gram4_run0.bind (run row27121Orientation.signs 22 0x7540543054105387508785b68695709475a385738073b532879150915371527032707350713073207310b3a8)) = box27121_8_gram4_run32 := by decide +kernel

private theorem box27121_8_gram4_run : box27121_8_gram2_right.bind (run row27121Orientation.signs 54 0x7540543054105387508785b68695709475a385738073b532879150915371527032707350713073207310b3a885b6869571959075709475a3a8738573b532509171903270735071307320907571a47394a1947094a974509174909310b3a89075509190755091907550919072) = box27121_8_gram4_run32 :=
  run_from_eq row27121Orientation.signs 32 22 0x7540543054105387508785b68695709475a385738073b532879150915371527032707350713073207310b3a885b6869571959075709475a3a8738573b532509171903270735071307320907571a47394a1947094a974509174909310b3a89075509190755091907550919072 box27121_8_gram4_run0_eq (box27121_8_gram4_run32_eq)

def box27121_8_gram4 : Tree 12 := .close 54 0x7540543054105387508785b68695709475a385738073b532879150915371527032707350713073207310b3a885b6869571959075709475a3a8738573b532509171903270735071307320907571a47394a1947094a974509174909310b3a89075509190755091907550919072
private theorem box27121_8_gram4_checked : box27121_8_gram4.checkToFrom row27121Orientation.signs (fun _ => false) box27121_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box27121_8_gram4_run (by decide +kernel)

def box27121_8_gram2 : Tree 12 := .split 0 0x0 0 7 (68451477373796) box27121_8_gram3 box27121_8_gram4
private theorem box27121_8_gram2_checked : box27121_8_gram2.checkToFrom row27121Orientation.signs (fun _ => false) box27121_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27121_8_gram2_run box27121_8_gram2_left_eq box27121_8_gram2_right_eq box27121_8_gram3_checked box27121_8_gram4_checked

private def box27121_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_8_gram1_right.bind (run row27121Orientation.signs 13 0x40a7a0979087a0b490b4b974a974b0748074706476b2b072b740))).map Grid.toRows)
private def box27121_8_gram5_run0 : Option (Grid 12) := box27121_8_gram5_run0Rows.map Grid.ofRows
private theorem box27121_8_gram5_run0_eq : (box27121_8_gram1_right.bind (run row27121Orientation.signs 13 0x40a7a0979087a0b490b4b974a974b0748074706476b2b072b740)) = box27121_8_gram5_run0 := by decide +kernel

private theorem box27121_8_gram5_run : box27121_8_gram1_right.bind (run row27121Orientation.signs 13 0x40a7a0979087a0b490b4b974a974b0748074706476b2b072b740) = box27121_8_gram5_run0 :=
  box27121_8_gram5_run0_eq

def box27121_8_gram5 : Tree 12 := .close 13 0x40a7a0979087a0b490b4b974a974b0748074706476b2b072b740
private theorem box27121_8_gram5_checked : box27121_8_gram5.checkToFrom row27121Orientation.signs (fun _ => false) box27121_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box27121_8_gram5_run (by decide +kernel)

def box27121_8_gram1 : Tree 12 := .split 1 0xb072 4 7 (-123950781345937) box27121_8_gram2 box27121_8_gram5
private theorem box27121_8_gram1_checked : box27121_8_gram1.checkToFrom row27121Orientation.signs (fun _ => false) box27121_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27121_8_gram1_run box27121_8_gram1_left_eq box27121_8_gram1_right_eq box27121_8_gram2_checked box27121_8_gram5_checked

private def box27121_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_8_gram0_right.bind (run row27121Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27121_8_gram6_run0 : Option (Grid 12) := box27121_8_gram6_run0Rows.map Grid.ofRows
private theorem box27121_8_gram6_run0_eq : (box27121_8_gram0_right.bind (run row27121Orientation.signs 1 0x7320)) = box27121_8_gram6_run0 := by decide +kernel

private theorem box27121_8_gram6_run : box27121_8_gram0_right.bind (run row27121Orientation.signs 1 0x7320) = box27121_8_gram6_run0 :=
  box27121_8_gram6_run0_eq

private def box27121_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_8_gram6_run0 0 0 4 7 (-123950781345937) false).map Grid.toRows)
private def box27121_8_gram6_left : Option (Grid 12) := box27121_8_gram6_leftRows.map Grid.ofRows
private theorem box27121_8_gram6_left_eq : splitChild? row27121Orientation.signs box27121_8_gram6_run0 0 0 4 7 (-123950781345937) false = box27121_8_gram6_left := by decide +kernel

private def box27121_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_8_gram6_run0 0 0 4 7 (-123950781345937) true).map Grid.toRows)
private def box27121_8_gram6_right : Option (Grid 12) := box27121_8_gram6_rightRows.map Grid.ofRows
private theorem box27121_8_gram6_right_eq : splitChild? row27121Orientation.signs box27121_8_gram6_run0 0 0 4 7 (-123950781345937) true = box27121_8_gram6_right := by decide +kernel

private def box27121_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_8_gram6_left.bind (run row27121Orientation.signs 3 0x8591857171a4))).map Grid.toRows)
private def box27121_8_gram7_run0 : Option (Grid 12) := box27121_8_gram7_run0Rows.map Grid.ofRows
private theorem box27121_8_gram7_run0_eq : (box27121_8_gram6_left.bind (run row27121Orientation.signs 3 0x8591857171a4)) = box27121_8_gram7_run0 := by decide +kernel

private theorem box27121_8_gram7_run : box27121_8_gram6_left.bind (run row27121Orientation.signs 3 0x8591857171a4) = box27121_8_gram7_run0 :=
  box27121_8_gram7_run0_eq

private def box27121_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_8_gram7_run0 0 0 0 7 (160892363325204) false).map Grid.toRows)
private def box27121_8_gram7_left : Option (Grid 12) := box27121_8_gram7_leftRows.map Grid.ofRows
private theorem box27121_8_gram7_left_eq : splitChild? row27121Orientation.signs box27121_8_gram7_run0 0 0 0 7 (160892363325204) false = box27121_8_gram7_left := by decide +kernel

private def box27121_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_8_gram7_run0 0 0 0 7 (160892363325204) true).map Grid.toRows)
private def box27121_8_gram7_right : Option (Grid 12) := box27121_8_gram7_rightRows.map Grid.ofRows
private theorem box27121_8_gram7_right_eq : splitChild? row27121Orientation.signs box27121_8_gram7_run0 0 0 0 7 (160892363325204) true = box27121_8_gram7_right := by decide +kernel

private theorem box27121_8_gram8_run : box27121_8_gram7_left.bind (run row27121Orientation.signs 0 0x0) = box27121_8_gram7_left :=
  run_from_zero row27121Orientation.signs 0 box27121_8_gram7_left

private def box27121_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_8_gram7_left 0 0 4 7 (-165531793823423) false).map Grid.toRows)
private def box27121_8_gram8_left : Option (Grid 12) := box27121_8_gram8_leftRows.map Grid.ofRows
private theorem box27121_8_gram8_left_eq : splitChild? row27121Orientation.signs box27121_8_gram7_left 0 0 4 7 (-165531793823423) false = box27121_8_gram8_left := by decide +kernel

private def box27121_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_8_gram7_left 0 0 4 7 (-165531793823423) true).map Grid.toRows)
private def box27121_8_gram8_right : Option (Grid 12) := box27121_8_gram8_rightRows.map Grid.ofRows
private theorem box27121_8_gram8_right_eq : splitChild? row27121Orientation.signs box27121_8_gram7_left 0 0 4 7 (-165531793823423) true = box27121_8_gram8_right := by decide +kernel

private def box27121_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_8_gram8_left.bind (run row27121Orientation.signs 13 0x85b6869585b68695b573b7a8b3a8719571a4a194a974a8737340))).map Grid.toRows)
private def box27121_8_gram9_run0 : Option (Grid 12) := box27121_8_gram9_run0Rows.map Grid.ofRows
private theorem box27121_8_gram9_run0_eq : (box27121_8_gram8_left.bind (run row27121Orientation.signs 13 0x85b6869585b68695b573b7a8b3a8719571a4a194a974a8737340)) = box27121_8_gram9_run0 := by decide +kernel

private theorem box27121_8_gram9_run : box27121_8_gram8_left.bind (run row27121Orientation.signs 13 0x85b6869585b68695b573b7a8b3a8719571a4a194a974a8737340) = box27121_8_gram9_run0 :=
  box27121_8_gram9_run0_eq

private def box27121_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_8_gram9_run0 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box27121_8_gram9_left : Option (Grid 12) := box27121_8_gram9_leftRows.map Grid.ofRows
private theorem box27121_8_gram9_left_eq : splitChild? row27121Orientation.signs box27121_8_gram9_run0 0 0 0 7 (137782141837352) false = box27121_8_gram9_left := by decide +kernel

private def box27121_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_8_gram9_run0 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box27121_8_gram9_right : Option (Grid 12) := box27121_8_gram9_rightRows.map Grid.ofRows
private theorem box27121_8_gram9_right_eq : splitChild? row27121Orientation.signs box27121_8_gram9_run0 0 0 0 7 (137782141837352) true = box27121_8_gram9_right := by decide +kernel

private def box27121_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_8_gram9_left.bind (run row27121Orientation.signs 32 0x2185826452a3a2735263814384b2738286426342857142318490827032402140213071204210321063b84297219785b68296b3a5869563b4b573b7a29072879192818571423182707130213085b6829686959275a273827352738073b53287918571327073407130))).map Grid.toRows)
private def box27121_8_gram10_run0 : Option (Grid 12) := box27121_8_gram10_run0Rows.map Grid.ofRows
private theorem box27121_8_gram10_run0_eq : (box27121_8_gram9_left.bind (run row27121Orientation.signs 32 0x2185826452a3a2735263814384b2738286426342857142318490827032402140213071204210321063b84297219785b68296b3a5869563b4b573b7a29072879192818571423182707130213085b6829686959275a273827352738073b53287918571327073407130)) = box27121_8_gram10_run0 := by decide +kernel

private def box27121_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_8_gram10_run0.bind (run row27121Orientation.signs 20 0x2185826452a3a2735263814384b27382864263428571423184908270324021402130712042103210))).map Grid.toRows)
private def box27121_8_gram10_run32 : Option (Grid 12) := box27121_8_gram10_run32Rows.map Grid.ofRows
private theorem box27121_8_gram10_run32_eq : (box27121_8_gram10_run0.bind (run row27121Orientation.signs 20 0x2185826452a3a2735263814384b27382864263428571423184908270324021402130712042103210)) = box27121_8_gram10_run32 := by decide +kernel

private theorem box27121_8_gram10_run : box27121_8_gram9_left.bind (run row27121Orientation.signs 52 0x2185826452a3a2735263814384b2738286426342857142318490827032402140213071204210321063b84297219785b68296b3a5869563b4b573b7a29072879192818571423182707130213085b6829686959275a273827352738073b53287918571327073407130) = box27121_8_gram10_run32 :=
  run_from_eq row27121Orientation.signs 32 20 0x2185826452a3a2735263814384b2738286426342857142318490827032402140213071204210321063b84297219785b68296b3a5869563b4b573b7a29072879192818571423182707130213085b6829686959275a273827352738073b53287918571327073407130 box27121_8_gram10_run0_eq (box27121_8_gram10_run32_eq)

def box27121_8_gram10 : Tree 12 := .close 52 0x2185826452a3a2735263814384b2738286426342857142318490827032402140213071204210321063b84297219785b68296b3a5869563b4b573b7a29072879192818571423182707130213085b6829686959275a273827352738073b53287918571327073407130
private theorem box27121_8_gram10_checked : box27121_8_gram10.checkToFrom row27121Orientation.signs (fun _ => false) box27121_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box27121_8_gram10_run (by decide +kernel)

private def box27121_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_8_gram9_right.bind (run row27121Orientation.signs 32 0x31203287218782969276867576328791857132a086407130632063b8b3a885b6b3a58695719575a3a873b5738473a2738273a073807376b2a0726072327073407320))).map Grid.toRows)
private def box27121_8_gram11_run0 : Option (Grid 12) := box27121_8_gram11_run0Rows.map Grid.ofRows
private theorem box27121_8_gram11_run0_eq : (box27121_8_gram9_right.bind (run row27121Orientation.signs 32 0x31203287218782969276867576328791857132a086407130632063b8b3a885b6b3a58695719575a3a873b5738473a2738273a073807376b2a0726072327073407320)) = box27121_8_gram11_run0 := by decide +kernel

private def box27121_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_8_gram11_run0.bind (run row27121Orientation.signs 1 0x3120))).map Grid.toRows)
private def box27121_8_gram11_run32 : Option (Grid 12) := box27121_8_gram11_run32Rows.map Grid.ofRows
private theorem box27121_8_gram11_run32_eq : (box27121_8_gram11_run0.bind (run row27121Orientation.signs 1 0x3120)) = box27121_8_gram11_run32 := by decide +kernel

private theorem box27121_8_gram11_run : box27121_8_gram9_right.bind (run row27121Orientation.signs 33 0x31203287218782969276867576328791857132a086407130632063b8b3a885b6b3a58695719575a3a873b5738473a2738273a073807376b2a0726072327073407320) = box27121_8_gram11_run32 :=
  run_from_eq row27121Orientation.signs 32 1 0x31203287218782969276867576328791857132a086407130632063b8b3a885b6b3a58695719575a3a873b5738473a2738273a073807376b2a0726072327073407320 box27121_8_gram11_run0_eq (box27121_8_gram11_run32_eq)

def box27121_8_gram11 : Tree 12 := .close 33 0x31203287218782969276867576328791857132a086407130632063b8b3a885b6b3a58695719575a3a873b5738473a2738273a073807376b2a0726072327073407320
private theorem box27121_8_gram11_checked : box27121_8_gram11.checkToFrom row27121Orientation.signs (fun _ => false) box27121_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box27121_8_gram11_run (by decide +kernel)

def box27121_8_gram9 : Tree 12 := .split 13 0x85b6869585b68695b573b7a8b3a8719571a4a194a974a8737340 0 7 (137782141837352) box27121_8_gram10 box27121_8_gram11
private theorem box27121_8_gram9_checked : box27121_8_gram9.checkToFrom row27121Orientation.signs (fun _ => false) box27121_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box27121_8_gram9_run box27121_8_gram9_left_eq box27121_8_gram9_right_eq box27121_8_gram10_checked box27121_8_gram11_checked

private def box27121_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_8_gram8_right.bind (run row27121Orientation.signs 4 0x84a77195a9747140))).map Grid.toRows)
private def box27121_8_gram12_run0 : Option (Grid 12) := box27121_8_gram12_run0Rows.map Grid.ofRows
private theorem box27121_8_gram12_run0_eq : (box27121_8_gram8_right.bind (run row27121Orientation.signs 4 0x84a77195a9747140)) = box27121_8_gram12_run0 := by decide +kernel

private theorem box27121_8_gram12_run : box27121_8_gram8_right.bind (run row27121Orientation.signs 4 0x84a77195a9747140) = box27121_8_gram12_run0 :=
  box27121_8_gram12_run0_eq

private def box27121_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_8_gram12_run0 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box27121_8_gram12_left : Option (Grid 12) := box27121_8_gram12_leftRows.map Grid.ofRows
private theorem box27121_8_gram12_left_eq : splitChild? row27121Orientation.signs box27121_8_gram12_run0 0 0 0 7 (137782141837352) false = box27121_8_gram12_left := by decide +kernel

private def box27121_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_8_gram12_run0 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box27121_8_gram12_right : Option (Grid 12) := box27121_8_gram12_rightRows.map Grid.ofRows
private theorem box27121_8_gram12_right_eq : splitChild? row27121Orientation.signs box27121_8_gram12_run0 0 0 0 7 (137782141837352) true = box27121_8_gram12_right := by decide +kernel

private def box27121_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_8_gram12_left.bind (run row27121Orientation.signs 20 0x87517180874085b686b4807481438043b532847032708410b3a8a8735273807373a0a07332707340))).map Grid.toRows)
private def box27121_8_gram13_run0 : Option (Grid 12) := box27121_8_gram13_run0Rows.map Grid.ofRows
private theorem box27121_8_gram13_run0_eq : (box27121_8_gram12_left.bind (run row27121Orientation.signs 20 0x87517180874085b686b4807481438043b532847032708410b3a8a8735273807373a0a07332707340)) = box27121_8_gram13_run0 := by decide +kernel

private theorem box27121_8_gram13_run : box27121_8_gram12_left.bind (run row27121Orientation.signs 20 0x87517180874085b686b4807481438043b532847032708410b3a8a8735273807373a0a07332707340) = box27121_8_gram13_run0 :=
  box27121_8_gram13_run0_eq

def box27121_8_gram13 : Tree 12 := .close 20 0x87517180874085b686b4807481438043b532847032708410b3a8a8735273807373a0a07332707340
private theorem box27121_8_gram13_checked : box27121_8_gram13.checkToFrom row27121Orientation.signs (fun _ => false) box27121_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box27121_8_gram13_run (by decide +kernel)

private def box27121_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_8_gram12_right.bind (run row27121Orientation.signs 22 0x42104297219792a471a4a273a132423173a0a3707140713021304297927552a3a273a073a072327073407320))).map Grid.toRows)
private def box27121_8_gram14_run0 : Option (Grid 12) := box27121_8_gram14_run0Rows.map Grid.ofRows
private theorem box27121_8_gram14_run0_eq : (box27121_8_gram12_right.bind (run row27121Orientation.signs 22 0x42104297219792a471a4a273a132423173a0a3707140713021304297927552a3a273a073a072327073407320)) = box27121_8_gram14_run0 := by decide +kernel

private theorem box27121_8_gram14_run : box27121_8_gram12_right.bind (run row27121Orientation.signs 22 0x42104297219792a471a4a273a132423173a0a3707140713021304297927552a3a273a073a072327073407320) = box27121_8_gram14_run0 :=
  box27121_8_gram14_run0_eq

def box27121_8_gram14 : Tree 12 := .close 22 0x42104297219792a471a4a273a132423173a0a3707140713021304297927552a3a273a073a072327073407320
private theorem box27121_8_gram14_checked : box27121_8_gram14.checkToFrom row27121Orientation.signs (fun _ => false) box27121_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box27121_8_gram14_run (by decide +kernel)

def box27121_8_gram12 : Tree 12 := .split 4 0x84a77195a9747140 0 7 (137782141837352) box27121_8_gram13 box27121_8_gram14
private theorem box27121_8_gram12_checked : box27121_8_gram12.checkToFrom row27121Orientation.signs (fun _ => false) box27121_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box27121_8_gram12_run box27121_8_gram12_left_eq box27121_8_gram12_right_eq box27121_8_gram13_checked box27121_8_gram14_checked

def box27121_8_gram8 : Tree 12 := .split 0 0x0 4 7 (-165531793823423) box27121_8_gram9 box27121_8_gram12
private theorem box27121_8_gram8_checked : box27121_8_gram8.checkToFrom row27121Orientation.signs (fun _ => false) box27121_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box27121_8_gram8_run box27121_8_gram8_left_eq box27121_8_gram8_right_eq box27121_8_gram9_checked box27121_8_gram12_checked

private def box27121_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_8_gram7_right.bind (run row27121Orientation.signs 11 0x732073a832a7a873a2733270732073a832a7a8737320))).map Grid.toRows)
private def box27121_8_gram15_run0 : Option (Grid 12) := box27121_8_gram15_run0Rows.map Grid.ofRows
private theorem box27121_8_gram15_run0_eq : (box27121_8_gram7_right.bind (run row27121Orientation.signs 11 0x732073a832a7a873a2733270732073a832a7a8737320)) = box27121_8_gram15_run0 := by decide +kernel

private theorem box27121_8_gram15_run : box27121_8_gram7_right.bind (run row27121Orientation.signs 11 0x732073a832a7a873a2733270732073a832a7a8737320) = box27121_8_gram15_run0 :=
  box27121_8_gram15_run0_eq

def box27121_8_gram15 : Tree 12 := .close 11 0x732073a832a7a873a2733270732073a832a7a8737320
private theorem box27121_8_gram15_checked : box27121_8_gram15.checkToFrom row27121Orientation.signs (fun _ => false) box27121_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box27121_8_gram15_run (by decide +kernel)

def box27121_8_gram7 : Tree 12 := .split 3 0x8591857171a4 0 7 (160892363325204) box27121_8_gram8 box27121_8_gram15
private theorem box27121_8_gram7_checked : box27121_8_gram7.checkToFrom row27121Orientation.signs (fun _ => false) box27121_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box27121_8_gram7_run box27121_8_gram7_left_eq box27121_8_gram7_right_eq box27121_8_gram8_checked box27121_8_gram15_checked

private def box27121_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_8_gram6_right.bind (run row27121Orientation.signs 16 0x6074764260427032324142313240214073a842a7a897a29792b6b9a57694a974))).map Grid.toRows)
private def box27121_8_gram16_run0 : Option (Grid 12) := box27121_8_gram16_run0Rows.map Grid.ofRows
private theorem box27121_8_gram16_run0_eq : (box27121_8_gram6_right.bind (run row27121Orientation.signs 16 0x6074764260427032324142313240214073a842a7a897a29792b6b9a57694a974)) = box27121_8_gram16_run0 := by decide +kernel

private theorem box27121_8_gram16_run : box27121_8_gram6_right.bind (run row27121Orientation.signs 16 0x6074764260427032324142313240214073a842a7a897a29792b6b9a57694a974) = box27121_8_gram16_run0 :=
  box27121_8_gram16_run0_eq

def box27121_8_gram16 : Tree 12 := .close 16 0x6074764260427032324142313240214073a842a7a897a29792b6b9a57694a974
private theorem box27121_8_gram16_checked : box27121_8_gram16.checkToFrom row27121Orientation.signs (fun _ => false) box27121_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box27121_8_gram16_run (by decide +kernel)

def box27121_8_gram6 : Tree 12 := .split 1 0x7320 4 7 (-123950781345937) box27121_8_gram7 box27121_8_gram16
private theorem box27121_8_gram6_checked : box27121_8_gram6.checkToFrom row27121Orientation.signs (fun _ => false) box27121_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27121_8_gram6_run box27121_8_gram6_left_eq box27121_8_gram6_right_eq box27121_8_gram7_checked box27121_8_gram16_checked

def box27121_8_gram0 : Tree 12 := .split 21 0x321021303210213032102130a2b742b67495739571959275a9b454a350a3a153b043a043938190418531 0 7 (114671920349500) box27121_8_gram1 box27121_8_gram6
private theorem box27121_8_gram0_checked : box27121_8_gram0.checkToFrom row27121Orientation.signs (fun _ => false) box27121_8_start = true :=
  Tree.checkToFrom_split_eq box27121_8_gram0_run box27121_8_gram0_left_eq box27121_8_gram0_right_eq box27121_8_gram1_checked box27121_8_gram6_checked

def box27121_8 : CoherenceTree 12 := .box box27121_8_gram0

theorem box27121_8_checked : box27121_8.withAngles row27121Pattern row27121Orientation.signs row27121Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27121Pattern) (s := row27121Orientation.signs) (cuts := row27121Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27121_8_gram0)
    box27121_8_start_eq box27121_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
