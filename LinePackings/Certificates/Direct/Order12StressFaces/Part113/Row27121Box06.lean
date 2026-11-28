module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27121 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27121_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27121Pattern row27121Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27121_6_start : Option (Grid 12) := box27121_6_startRows.map Grid.ofRows
private theorem box27121_6_start_eq : (some (angleStart row27121Pattern row27121Cuts (206004498580110, 206373934487043))) = box27121_6_start := by decide +kernel

private def box27121_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_6_start.bind (run row27121Orientation.signs 17 0x21303210a2b742b674957195927554a350a3a153b043a04384919041853121303210))).map Grid.toRows)
private def box27121_6_gram0_run0 : Option (Grid 12) := box27121_6_gram0_run0Rows.map Grid.ofRows
private theorem box27121_6_gram0_run0_eq : (box27121_6_start.bind (run row27121Orientation.signs 17 0x21303210a2b742b674957195927554a350a3a153b043a04384919041853121303210)) = box27121_6_gram0_run0 := by decide +kernel

private theorem box27121_6_gram0_run : box27121_6_start.bind (run row27121Orientation.signs 17 0x21303210a2b742b674957195927554a350a3a153b043a04384919041853121303210) = box27121_6_gram0_run0 :=
  box27121_6_gram0_run0_eq

private def box27121_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_6_gram0_run0 0 0 0 7 (113219021286510) false).map Grid.toRows)
private def box27121_6_gram0_left : Option (Grid 12) := box27121_6_gram0_leftRows.map Grid.ofRows
private theorem box27121_6_gram0_left_eq : splitChild? row27121Orientation.signs box27121_6_gram0_run0 0 0 0 7 (113219021286510) false = box27121_6_gram0_left := by decide +kernel

private def box27121_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_6_gram0_run0 0 0 0 7 (113219021286510) true).map Grid.toRows)
private def box27121_6_gram0_right : Option (Grid 12) := box27121_6_gram0_rightRows.map Grid.ofRows
private theorem box27121_6_gram0_right_eq : splitChild? row27121Orientation.signs box27121_6_gram0_run0 0 0 0 7 (113219021286510) true = box27121_6_gram0_right := by decide +kernel

private def box27121_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_6_gram0_left.bind (run row27121Orientation.signs 1 0xb072))).map Grid.toRows)
private def box27121_6_gram1_run0 : Option (Grid 12) := box27121_6_gram1_run0Rows.map Grid.ofRows
private theorem box27121_6_gram1_run0_eq : (box27121_6_gram0_left.bind (run row27121Orientation.signs 1 0xb072)) = box27121_6_gram1_run0 := by decide +kernel

private theorem box27121_6_gram1_run : box27121_6_gram0_left.bind (run row27121Orientation.signs 1 0xb072) = box27121_6_gram1_run0 :=
  box27121_6_gram1_run0_eq

private def box27121_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_6_gram1_run0 0 0 4 7 (-121260457671213) false).map Grid.toRows)
private def box27121_6_gram1_left : Option (Grid 12) := box27121_6_gram1_leftRows.map Grid.ofRows
private theorem box27121_6_gram1_left_eq : splitChild? row27121Orientation.signs box27121_6_gram1_run0 0 0 4 7 (-121260457671213) false = box27121_6_gram1_left := by decide +kernel

private def box27121_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_6_gram1_run0 0 0 4 7 (-121260457671213) true).map Grid.toRows)
private def box27121_6_gram1_right : Option (Grid 12) := box27121_6_gram1_rightRows.map Grid.ofRows
private theorem box27121_6_gram1_right_eq : splitChild? row27121Orientation.signs box27121_6_gram1_run0 0 0 4 7 (-121260457671213) true = box27121_6_gram1_right := by decide +kernel

private theorem box27121_6_gram2_run : box27121_6_gram1_left.bind (run row27121Orientation.signs 0 0x0) = box27121_6_gram1_left :=
  run_from_zero row27121Orientation.signs 0 box27121_6_gram1_left

private def box27121_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_6_gram1_left 0 0 0 7 (66641564686244) false).map Grid.toRows)
private def box27121_6_gram2_left : Option (Grid 12) := box27121_6_gram2_leftRows.map Grid.ofRows
private theorem box27121_6_gram2_left_eq : splitChild? row27121Orientation.signs box27121_6_gram1_left 0 0 0 7 (66641564686244) false = box27121_6_gram2_left := by decide +kernel

private def box27121_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_6_gram1_left 0 0 0 7 (66641564686244) true).map Grid.toRows)
private def box27121_6_gram2_right : Option (Grid 12) := box27121_6_gram2_rightRows.map Grid.ofRows
private theorem box27121_6_gram2_right_eq : splitChild? row27121Orientation.signs box27121_6_gram1_left 0 0 0 7 (66641564686244) true = box27121_6_gram2_right := by decide +kernel

private def box27121_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_6_gram2_left.bind (run row27121Orientation.signs 5 0x70bab0a7a0b4b072b740))).map Grid.toRows)
private def box27121_6_gram3_run0 : Option (Grid 12) := box27121_6_gram3_run0Rows.map Grid.ofRows
private theorem box27121_6_gram3_run0_eq : (box27121_6_gram2_left.bind (run row27121Orientation.signs 5 0x70bab0a7a0b4b072b740)) = box27121_6_gram3_run0 := by decide +kernel

private theorem box27121_6_gram3_run : box27121_6_gram2_left.bind (run row27121Orientation.signs 5 0x70bab0a7a0b4b072b740) = box27121_6_gram3_run0 :=
  box27121_6_gram3_run0_eq

def box27121_6_gram3 : Tree 12 := .close 5 0x70bab0a7a0b4b072b740
private theorem box27121_6_gram3_checked : box27121_6_gram3.checkToFrom row27121Orientation.signs (fun _ => false) box27121_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27121_6_gram3_run (by decide +kernel)

private def box27121_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_6_gram2_right.bind (run row27121Orientation.signs 10 0x7094907490437490931090755091907550919072))).map Grid.toRows)
private def box27121_6_gram4_run0 : Option (Grid 12) := box27121_6_gram4_run0Rows.map Grid.ofRows
private theorem box27121_6_gram4_run0_eq : (box27121_6_gram2_right.bind (run row27121Orientation.signs 10 0x7094907490437490931090755091907550919072)) = box27121_6_gram4_run0 := by decide +kernel

private theorem box27121_6_gram4_run : box27121_6_gram2_right.bind (run row27121Orientation.signs 10 0x7094907490437490931090755091907550919072) = box27121_6_gram4_run0 :=
  box27121_6_gram4_run0_eq

def box27121_6_gram4 : Tree 12 := .close 10 0x7094907490437490931090755091907550919072
private theorem box27121_6_gram4_checked : box27121_6_gram4.checkToFrom row27121Orientation.signs (fun _ => false) box27121_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box27121_6_gram4_run (by decide +kernel)

def box27121_6_gram2 : Tree 12 := .split 0 0x0 0 7 (66641564686244) box27121_6_gram3 box27121_6_gram4
private theorem box27121_6_gram2_checked : box27121_6_gram2.checkToFrom row27121Orientation.signs (fun _ => false) box27121_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27121_6_gram2_run box27121_6_gram2_left_eq box27121_6_gram2_right_eq box27121_6_gram3_checked box27121_6_gram4_checked

private def box27121_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_6_gram1_right.bind (run row27121Orientation.signs 13 0x40a7a0979087a0b490b4b974a974b0748074706476b2b072b740))).map Grid.toRows)
private def box27121_6_gram5_run0 : Option (Grid 12) := box27121_6_gram5_run0Rows.map Grid.ofRows
private theorem box27121_6_gram5_run0_eq : (box27121_6_gram1_right.bind (run row27121Orientation.signs 13 0x40a7a0979087a0b490b4b974a974b0748074706476b2b072b740)) = box27121_6_gram5_run0 := by decide +kernel

private theorem box27121_6_gram5_run : box27121_6_gram1_right.bind (run row27121Orientation.signs 13 0x40a7a0979087a0b490b4b974a974b0748074706476b2b072b740) = box27121_6_gram5_run0 :=
  box27121_6_gram5_run0_eq

def box27121_6_gram5 : Tree 12 := .close 13 0x40a7a0979087a0b490b4b974a974b0748074706476b2b072b740
private theorem box27121_6_gram5_checked : box27121_6_gram5.checkToFrom row27121Orientation.signs (fun _ => false) box27121_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box27121_6_gram5_run (by decide +kernel)

def box27121_6_gram1 : Tree 12 := .split 1 0xb072 4 7 (-121260457671213) box27121_6_gram2 box27121_6_gram5
private theorem box27121_6_gram1_checked : box27121_6_gram1.checkToFrom row27121Orientation.signs (fun _ => false) box27121_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27121_6_gram1_run box27121_6_gram1_left_eq box27121_6_gram1_right_eq box27121_6_gram2_checked box27121_6_gram5_checked

private def box27121_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_6_gram0_right.bind (run row27121Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27121_6_gram6_run0 : Option (Grid 12) := box27121_6_gram6_run0Rows.map Grid.ofRows
private theorem box27121_6_gram6_run0_eq : (box27121_6_gram0_right.bind (run row27121Orientation.signs 1 0x7320)) = box27121_6_gram6_run0 := by decide +kernel

private theorem box27121_6_gram6_run : box27121_6_gram0_right.bind (run row27121Orientation.signs 1 0x7320) = box27121_6_gram6_run0 :=
  box27121_6_gram6_run0_eq

private def box27121_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_6_gram6_run0 0 0 4 7 (-121260457671213) false).map Grid.toRows)
private def box27121_6_gram6_left : Option (Grid 12) := box27121_6_gram6_leftRows.map Grid.ofRows
private theorem box27121_6_gram6_left_eq : splitChild? row27121Orientation.signs box27121_6_gram6_run0 0 0 4 7 (-121260457671213) false = box27121_6_gram6_left := by decide +kernel

private def box27121_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_6_gram6_run0 0 0 4 7 (-121260457671213) true).map Grid.toRows)
private def box27121_6_gram6_right : Option (Grid 12) := box27121_6_gram6_rightRows.map Grid.ofRows
private theorem box27121_6_gram6_right_eq : splitChild? row27121Orientation.signs box27121_6_gram6_run0 0 0 4 7 (-121260457671213) true = box27121_6_gram6_right := by decide +kernel

private def box27121_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_6_gram6_left.bind (run row27121Orientation.signs 3 0x8591857171a4))).map Grid.toRows)
private def box27121_6_gram7_run0 : Option (Grid 12) := box27121_6_gram7_run0Rows.map Grid.ofRows
private theorem box27121_6_gram7_run0_eq : (box27121_6_gram6_left.bind (run row27121Orientation.signs 3 0x8591857171a4)) = box27121_6_gram7_run0 := by decide +kernel

private theorem box27121_6_gram7_run : box27121_6_gram6_left.bind (run row27121Orientation.signs 3 0x8591857171a4) = box27121_6_gram7_run0 :=
  box27121_6_gram7_run0_eq

private def box27121_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_6_gram7_run0 0 0 0 7 (159796477886776) false).map Grid.toRows)
private def box27121_6_gram7_left : Option (Grid 12) := box27121_6_gram7_leftRows.map Grid.ofRows
private theorem box27121_6_gram7_left_eq : splitChild? row27121Orientation.signs box27121_6_gram7_run0 0 0 0 7 (159796477886776) false = box27121_6_gram7_left := by decide +kernel

private def box27121_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_6_gram7_run0 0 0 0 7 (159796477886776) true).map Grid.toRows)
private def box27121_6_gram7_right : Option (Grid 12) := box27121_6_gram7_rightRows.map Grid.ofRows
private theorem box27121_6_gram7_right_eq : splitChild? row27121Orientation.signs box27121_6_gram7_run0 0 0 0 7 (159796477886776) true = box27121_6_gram7_right := by decide +kernel

private theorem box27121_6_gram8_run : box27121_6_gram7_left.bind (run row27121Orientation.signs 0 0x0) = box27121_6_gram7_left :=
  run_from_zero row27121Orientation.signs 0 box27121_6_gram7_left

private def box27121_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_6_gram7_left 0 0 4 7 (-163817196079128) false).map Grid.toRows)
private def box27121_6_gram8_left : Option (Grid 12) := box27121_6_gram8_leftRows.map Grid.ofRows
private theorem box27121_6_gram8_left_eq : splitChild? row27121Orientation.signs box27121_6_gram7_left 0 0 4 7 (-163817196079128) false = box27121_6_gram8_left := by decide +kernel

private def box27121_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_6_gram7_left 0 0 4 7 (-163817196079128) true).map Grid.toRows)
private def box27121_6_gram8_right : Option (Grid 12) := box27121_6_gram8_rightRows.map Grid.ofRows
private theorem box27121_6_gram8_right_eq : splitChild? row27121Orientation.signs box27121_6_gram7_left 0 0 4 7 (-163817196079128) true = box27121_6_gram8_right := by decide +kernel

private def box27121_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_6_gram8_left.bind (run row27121Orientation.signs 16 0x85b686955041b57350432130b7a8b3a85497719571a4a194a974a87332707340))).map Grid.toRows)
private def box27121_6_gram9_run0 : Option (Grid 12) := box27121_6_gram9_run0Rows.map Grid.ofRows
private theorem box27121_6_gram9_run0_eq : (box27121_6_gram8_left.bind (run row27121Orientation.signs 16 0x85b686955041b57350432130b7a8b3a85497719571a4a194a974a87332707340)) = box27121_6_gram9_run0 := by decide +kernel

private theorem box27121_6_gram9_run : box27121_6_gram8_left.bind (run row27121Orientation.signs 16 0x85b686955041b57350432130b7a8b3a85497719571a4a194a974a87332707340) = box27121_6_gram9_run0 :=
  box27121_6_gram9_run0_eq

private def box27121_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_6_gram9_run0 0 0 0 7 (136507749586643) false).map Grid.toRows)
private def box27121_6_gram9_left : Option (Grid 12) := box27121_6_gram9_leftRows.map Grid.ofRows
private theorem box27121_6_gram9_left_eq : splitChild? row27121Orientation.signs box27121_6_gram9_run0 0 0 0 7 (136507749586643) false = box27121_6_gram9_left := by decide +kernel

private def box27121_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_6_gram9_run0 0 0 0 7 (136507749586643) true).map Grid.toRows)
private def box27121_6_gram9_right : Option (Grid 12) := box27121_6_gram9_rightRows.map Grid.ofRows
private theorem box27121_6_gram9_right_eq : splitChild? row27121Orientation.signs box27121_6_gram9_run0 0 0 0 7 (136507749586643) true = box27121_6_gram9_right := by decide +kernel

private def box27121_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_6_gram9_left.bind (run row27121Orientation.signs 32 0x53105098538785b6869580539072b5328791958192815081857153418270713021305410508785b6829686959275827352738073b532879185715270327073507130))).map Grid.toRows)
private def box27121_6_gram10_run0 : Option (Grid 12) := box27121_6_gram10_run0Rows.map Grid.ofRows
private theorem box27121_6_gram10_run0_eq : (box27121_6_gram9_left.bind (run row27121Orientation.signs 32 0x53105098538785b6869580539072b5328791958192815081857153418270713021305410508785b6829686959275827352738073b532879185715270327073507130)) = box27121_6_gram10_run0 := by decide +kernel

private def box27121_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_6_gram10_run0.bind (run row27121Orientation.signs 1 0x5310))).map Grid.toRows)
private def box27121_6_gram10_run32 : Option (Grid 12) := box27121_6_gram10_run32Rows.map Grid.ofRows
private theorem box27121_6_gram10_run32_eq : (box27121_6_gram10_run0.bind (run row27121Orientation.signs 1 0x5310)) = box27121_6_gram10_run32 := by decide +kernel

private theorem box27121_6_gram10_run : box27121_6_gram9_left.bind (run row27121Orientation.signs 33 0x53105098538785b6869580539072b5328791958192815081857153418270713021305410508785b6829686959275827352738073b532879185715270327073507130) = box27121_6_gram10_run32 :=
  run_from_eq row27121Orientation.signs 32 1 0x53105098538785b6869580539072b5328791958192815081857153418270713021305410508785b6829686959275827352738073b532879185715270327073507130 box27121_6_gram10_run0_eq (box27121_6_gram10_run32_eq)

def box27121_6_gram10 : Tree 12 := .close 33 0x53105098538785b6869580539072b5328791958192815081857153418270713021305410508785b6829686959275827352738073b532879185715270327073507130
private theorem box27121_6_gram10_checked : box27121_6_gram10.checkToFrom row27121Orientation.signs (fun _ => false) box27121_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box27121_6_gram10_run (by decide +kernel)

private def box27121_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_6_gram9_right.bind (run row27121Orientation.signs 30 0x71867185867561758765763275818571614071306320321063b8b3a82197928785b6b3a58695a873b57382736072b732879185713270734071307320))).map Grid.toRows)
private def box27121_6_gram11_run0 : Option (Grid 12) := box27121_6_gram11_run0Rows.map Grid.ofRows
private theorem box27121_6_gram11_run0_eq : (box27121_6_gram9_right.bind (run row27121Orientation.signs 30 0x71867185867561758765763275818571614071306320321063b8b3a82197928785b6b3a58695a873b57382736072b732879185713270734071307320)) = box27121_6_gram11_run0 := by decide +kernel

private theorem box27121_6_gram11_run : box27121_6_gram9_right.bind (run row27121Orientation.signs 30 0x71867185867561758765763275818571614071306320321063b8b3a82197928785b6b3a58695a873b57382736072b732879185713270734071307320) = box27121_6_gram11_run0 :=
  box27121_6_gram11_run0_eq

def box27121_6_gram11 : Tree 12 := .close 30 0x71867185867561758765763275818571614071306320321063b8b3a82197928785b6b3a58695a873b57382736072b732879185713270734071307320
private theorem box27121_6_gram11_checked : box27121_6_gram11.checkToFrom row27121Orientation.signs (fun _ => false) box27121_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box27121_6_gram11_run (by decide +kernel)

def box27121_6_gram9 : Tree 12 := .split 16 0x85b686955041b57350432130b7a8b3a85497719571a4a194a974a87332707340 0 7 (136507749586643) box27121_6_gram10 box27121_6_gram11
private theorem box27121_6_gram9_checked : box27121_6_gram9.checkToFrom row27121Orientation.signs (fun _ => false) box27121_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box27121_6_gram9_run box27121_6_gram9_left_eq box27121_6_gram9_right_eq box27121_6_gram10_checked box27121_6_gram11_checked

private def box27121_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_6_gram8_right.bind (run row27121Orientation.signs 4 0x84a7719571a4a974))).map Grid.toRows)
private def box27121_6_gram12_run0 : Option (Grid 12) := box27121_6_gram12_run0Rows.map Grid.ofRows
private theorem box27121_6_gram12_run0_eq : (box27121_6_gram8_right.bind (run row27121Orientation.signs 4 0x84a7719571a4a974)) = box27121_6_gram12_run0 := by decide +kernel

private theorem box27121_6_gram12_run : box27121_6_gram8_right.bind (run row27121Orientation.signs 4 0x84a7719571a4a974) = box27121_6_gram12_run0 :=
  box27121_6_gram12_run0_eq

private def box27121_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_6_gram12_run0 0 0 0 7 (136507749586643) false).map Grid.toRows)
private def box27121_6_gram12_left : Option (Grid 12) := box27121_6_gram12_leftRows.map Grid.ofRows
private theorem box27121_6_gram12_left_eq : splitChild? row27121Orientation.signs box27121_6_gram12_run0 0 0 0 7 (136507749586643) false = box27121_6_gram12_left := by decide +kernel

private def box27121_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_6_gram12_run0 0 0 0 7 (136507749586643) true).map Grid.toRows)
private def box27121_6_gram12_right : Option (Grid 12) := box27121_6_gram12_rightRows.map Grid.ofRows
private theorem box27121_6_gram12_right_eq : splitChild? row27121Orientation.signs box27121_6_gram12_run0 0 0 0 7 (136507749586643) true = box27121_6_gram12_right := by decide +kernel

private def box27121_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_6_gram12_left.bind (run row27121Orientation.signs 22 0x8543534184905470541084a7508785b686b4908480748043b5328791509184707130b3a890a7807332707340))).map Grid.toRows)
private def box27121_6_gram13_run0 : Option (Grid 12) := box27121_6_gram13_run0Rows.map Grid.ofRows
private theorem box27121_6_gram13_run0_eq : (box27121_6_gram12_left.bind (run row27121Orientation.signs 22 0x8543534184905470541084a7508785b686b4908480748043b5328791509184707130b3a890a7807332707340)) = box27121_6_gram13_run0 := by decide +kernel

private theorem box27121_6_gram13_run : box27121_6_gram12_left.bind (run row27121Orientation.signs 22 0x8543534184905470541084a7508785b686b4908480748043b5328791509184707130b3a890a7807332707340) = box27121_6_gram13_run0 :=
  box27121_6_gram13_run0_eq

def box27121_6_gram13 : Tree 12 := .close 22 0x8543534184905470541084a7508785b686b4908480748043b5328791509184707130b3a890a7807332707340
private theorem box27121_6_gram13_checked : box27121_6_gram13.checkToFrom row27121Orientation.signs (fun _ => false) box27121_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box27121_6_gram13_run (by decide +kernel)

private def box27121_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_6_gram12_right.bind (run row27121Orientation.signs 16 0x8094907490729281847021308410829686959275827352738073327073407320))).map Grid.toRows)
private def box27121_6_gram14_run0 : Option (Grid 12) := box27121_6_gram14_run0Rows.map Grid.ofRows
private theorem box27121_6_gram14_run0_eq : (box27121_6_gram12_right.bind (run row27121Orientation.signs 16 0x8094907490729281847021308410829686959275827352738073327073407320)) = box27121_6_gram14_run0 := by decide +kernel

private theorem box27121_6_gram14_run : box27121_6_gram12_right.bind (run row27121Orientation.signs 16 0x8094907490729281847021308410829686959275827352738073327073407320) = box27121_6_gram14_run0 :=
  box27121_6_gram14_run0_eq

def box27121_6_gram14 : Tree 12 := .close 16 0x8094907490729281847021308410829686959275827352738073327073407320
private theorem box27121_6_gram14_checked : box27121_6_gram14.checkToFrom row27121Orientation.signs (fun _ => false) box27121_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box27121_6_gram14_run (by decide +kernel)

def box27121_6_gram12 : Tree 12 := .split 4 0x84a7719571a4a974 0 7 (136507749586643) box27121_6_gram13 box27121_6_gram14
private theorem box27121_6_gram12_checked : box27121_6_gram12.checkToFrom row27121Orientation.signs (fun _ => false) box27121_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box27121_6_gram12_run box27121_6_gram12_left_eq box27121_6_gram12_right_eq box27121_6_gram13_checked box27121_6_gram14_checked

def box27121_6_gram8 : Tree 12 := .split 0 0x0 4 7 (-163817196079128) box27121_6_gram9 box27121_6_gram12
private theorem box27121_6_gram8_checked : box27121_6_gram8.checkToFrom row27121Orientation.signs (fun _ => false) box27121_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box27121_6_gram8_run box27121_6_gram8_left_eq box27121_6_gram8_right_eq box27121_6_gram9_checked box27121_6_gram12_checked

private def box27121_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_6_gram7_right.bind (run row27121Orientation.signs 10 0x732032a7a2733270732073a832a7a87373407320))).map Grid.toRows)
private def box27121_6_gram15_run0 : Option (Grid 12) := box27121_6_gram15_run0Rows.map Grid.ofRows
private theorem box27121_6_gram15_run0_eq : (box27121_6_gram7_right.bind (run row27121Orientation.signs 10 0x732032a7a2733270732073a832a7a87373407320)) = box27121_6_gram15_run0 := by decide +kernel

private theorem box27121_6_gram15_run : box27121_6_gram7_right.bind (run row27121Orientation.signs 10 0x732032a7a2733270732073a832a7a87373407320) = box27121_6_gram15_run0 :=
  box27121_6_gram15_run0_eq

def box27121_6_gram15 : Tree 12 := .close 10 0x732032a7a2733270732073a832a7a87373407320
private theorem box27121_6_gram15_checked : box27121_6_gram15.checkToFrom row27121Orientation.signs (fun _ => false) box27121_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box27121_6_gram15_run (by decide +kernel)

def box27121_6_gram7 : Tree 12 := .split 3 0x8591857171a4 0 7 (159796477886776) box27121_6_gram8 box27121_6_gram15
private theorem box27121_6_gram7_checked : box27121_6_gram7.checkToFrom row27121Orientation.signs (fun _ => false) box27121_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box27121_6_gram7_run box27121_6_gram7_left_eq box27121_6_gram7_right_eq box27121_6_gram8_checked box27121_6_gram15_checked

private def box27121_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_6_gram6_right.bind (run row27121Orientation.signs 21 0x403232414231213032102187829682733240214086b973a892a742a7a897a29792b6b9a57195a9747140))).map Grid.toRows)
private def box27121_6_gram16_run0 : Option (Grid 12) := box27121_6_gram16_run0Rows.map Grid.ofRows
private theorem box27121_6_gram16_run0_eq : (box27121_6_gram6_right.bind (run row27121Orientation.signs 21 0x403232414231213032102187829682733240214086b973a892a742a7a897a29792b6b9a57195a9747140)) = box27121_6_gram16_run0 := by decide +kernel

private theorem box27121_6_gram16_run : box27121_6_gram6_right.bind (run row27121Orientation.signs 21 0x403232414231213032102187829682733240214086b973a892a742a7a897a29792b6b9a57195a9747140) = box27121_6_gram16_run0 :=
  box27121_6_gram16_run0_eq

def box27121_6_gram16 : Tree 12 := .close 21 0x403232414231213032102187829682733240214086b973a892a742a7a897a29792b6b9a57195a9747140
private theorem box27121_6_gram16_checked : box27121_6_gram16.checkToFrom row27121Orientation.signs (fun _ => false) box27121_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box27121_6_gram16_run (by decide +kernel)

def box27121_6_gram6 : Tree 12 := .split 1 0x7320 4 7 (-121260457671213) box27121_6_gram7 box27121_6_gram16
private theorem box27121_6_gram6_checked : box27121_6_gram6.checkToFrom row27121Orientation.signs (fun _ => false) box27121_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27121_6_gram6_run box27121_6_gram6_left_eq box27121_6_gram6_right_eq box27121_6_gram7_checked box27121_6_gram16_checked

def box27121_6_gram0 : Tree 12 := .split 17 0x21303210a2b742b674957195927554a350a3a153b043a04384919041853121303210 0 7 (113219021286510) box27121_6_gram1 box27121_6_gram6
private theorem box27121_6_gram0_checked : box27121_6_gram0.checkToFrom row27121Orientation.signs (fun _ => false) box27121_6_start = true :=
  Tree.checkToFrom_split_eq box27121_6_gram0_run box27121_6_gram0_left_eq box27121_6_gram0_right_eq box27121_6_gram1_checked box27121_6_gram6_checked

def box27121_6 : CoherenceTree 12 := .box box27121_6_gram0

theorem box27121_6_checked : box27121_6.withAngles row27121Pattern row27121Orientation.signs row27121Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27121Pattern) (s := row27121Orientation.signs) (cuts := row27121Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27121_6_gram0)
    box27121_6_start_eq box27121_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
