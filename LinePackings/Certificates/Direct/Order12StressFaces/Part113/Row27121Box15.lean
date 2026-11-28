module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27121 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27121_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27121Pattern row27121Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27121_15_start : Option (Grid 12) := box27121_15_startRows.map Grid.ofRows
private theorem box27121_15_start_eq : (some (angleStart row27121Pattern row27121Cuts (209329421742506, 209698857649439))) = box27121_15_start := by decide +kernel

private def box27121_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_start.bind (run row27121Orientation.signs 12 0xb7a2a2b774959275a9b4b164a06454a3b043a04384919041))).map Grid.toRows)
private def box27121_15_gram0_run0 : Option (Grid 12) := box27121_15_gram0_run0Rows.map Grid.ofRows
private theorem box27121_15_gram0_run0_eq : (box27121_15_start.bind (run row27121Orientation.signs 12 0xb7a2a2b774959275a9b4b164a06454a3b043a04384919041)) = box27121_15_gram0_run0 := by decide +kernel

private theorem box27121_15_gram0_run : box27121_15_start.bind (run row27121Orientation.signs 12 0xb7a2a2b774959275a9b4b164a06454a3b043a04384919041) = box27121_15_gram0_run0 :=
  box27121_15_gram0_run0_eq

private def box27121_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram0_run0 0 0 0 7 (119787614801520) false).map Grid.toRows)
private def box27121_15_gram0_left : Option (Grid 12) := box27121_15_gram0_leftRows.map Grid.ofRows
private theorem box27121_15_gram0_left_eq : splitChild? row27121Orientation.signs box27121_15_gram0_run0 0 0 0 7 (119787614801520) false = box27121_15_gram0_left := by decide +kernel

private def box27121_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram0_run0 0 0 0 7 (119787614801520) true).map Grid.toRows)
private def box27121_15_gram0_right : Option (Grid 12) := box27121_15_gram0_rightRows.map Grid.ofRows
private theorem box27121_15_gram0_right_eq : splitChild? row27121Orientation.signs box27121_15_gram0_run0 0 0 0 7 (119787614801520) true = box27121_15_gram0_right := by decide +kernel

private def box27121_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram0_left.bind (run row27121Orientation.signs 1 0xb072))).map Grid.toRows)
private def box27121_15_gram1_run0 : Option (Grid 12) := box27121_15_gram1_run0Rows.map Grid.ofRows
private theorem box27121_15_gram1_run0_eq : (box27121_15_gram0_left.bind (run row27121Orientation.signs 1 0xb072)) = box27121_15_gram1_run0 := by decide +kernel

private theorem box27121_15_gram1_run : box27121_15_gram0_left.bind (run row27121Orientation.signs 1 0xb072) = box27121_15_gram1_run0 :=
  box27121_15_gram1_run0_eq

private def box27121_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram1_run0 0 0 4 7 (-134216810307455) false).map Grid.toRows)
private def box27121_15_gram1_left : Option (Grid 12) := box27121_15_gram1_leftRows.map Grid.ofRows
private theorem box27121_15_gram1_left_eq : splitChild? row27121Orientation.signs box27121_15_gram1_run0 0 0 4 7 (-134216810307455) false = box27121_15_gram1_left := by decide +kernel

private def box27121_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram1_run0 0 0 4 7 (-134216810307455) true).map Grid.toRows)
private def box27121_15_gram1_right : Option (Grid 12) := box27121_15_gram1_rightRows.map Grid.ofRows
private theorem box27121_15_gram1_right_eq : splitChild? row27121Orientation.signs box27121_15_gram1_run0 0 0 4 7 (-134216810307455) true = box27121_15_gram1_right := by decide +kernel

private theorem box27121_15_gram2_run : box27121_15_gram1_left.bind (run row27121Orientation.signs 0 0x0) = box27121_15_gram1_left :=
  run_from_zero row27121Orientation.signs 0 box27121_15_gram1_left

private def box27121_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram1_left 0 0 0 7 (74831993377561) false).map Grid.toRows)
private def box27121_15_gram2_left : Option (Grid 12) := box27121_15_gram2_leftRows.map Grid.ofRows
private theorem box27121_15_gram2_left_eq : splitChild? row27121Orientation.signs box27121_15_gram1_left 0 0 0 7 (74831993377561) false = box27121_15_gram2_left := by decide +kernel

private def box27121_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram1_left 0 0 0 7 (74831993377561) true).map Grid.toRows)
private def box27121_15_gram2_right : Option (Grid 12) := box27121_15_gram2_rightRows.map Grid.ofRows
private theorem box27121_15_gram2_right_eq : splitChild? row27121Orientation.signs box27121_15_gram1_left 0 0 0 7 (74831993377561) true = box27121_15_gram2_right := by decide +kernel

private def box27121_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram2_left.bind (run row27121Orientation.signs 4 0xb0a7b072b740b072))).map Grid.toRows)
private def box27121_15_gram3_run0 : Option (Grid 12) := box27121_15_gram3_run0Rows.map Grid.ofRows
private theorem box27121_15_gram3_run0_eq : (box27121_15_gram2_left.bind (run row27121Orientation.signs 4 0xb0a7b072b740b072)) = box27121_15_gram3_run0 := by decide +kernel

private theorem box27121_15_gram3_run : box27121_15_gram2_left.bind (run row27121Orientation.signs 4 0xb0a7b072b740b072) = box27121_15_gram3_run0 :=
  box27121_15_gram3_run0_eq

def box27121_15_gram3 : Tree 12 := .close 4 0xb0a7b072b740b072
private theorem box27121_15_gram3_checked : box27121_15_gram3.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box27121_15_gram3_run (by decide +kernel)

private theorem box27121_15_gram4_run : box27121_15_gram2_right.bind (run row27121Orientation.signs 0 0x0) = box27121_15_gram2_right :=
  run_from_zero row27121Orientation.signs 0 box27121_15_gram2_right

private def box27121_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram2_right 0 0 4 7 (-171957833978447) false).map Grid.toRows)
private def box27121_15_gram4_left : Option (Grid 12) := box27121_15_gram4_leftRows.map Grid.ofRows
private theorem box27121_15_gram4_left_eq : splitChild? row27121Orientation.signs box27121_15_gram2_right 0 0 4 7 (-171957833978447) false = box27121_15_gram4_left := by decide +kernel

private def box27121_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram2_right 0 0 4 7 (-171957833978447) true).map Grid.toRows)
private def box27121_15_gram4_right : Option (Grid 12) := box27121_15_gram4_rightRows.map Grid.ofRows
private theorem box27121_15_gram4_right_eq : splitChild? row27121Orientation.signs box27121_15_gram2_right 0 0 4 7 (-171957833978447) true = box27121_15_gram4_right := by decide +kernel

private theorem box27121_15_gram5_run : box27121_15_gram4_left.bind (run row27121Orientation.signs 0 0x0) = box27121_15_gram4_left :=
  run_from_zero row27121Orientation.signs 0 box27121_15_gram4_left

private def box27121_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram4_left 0 0 0 7 (97309804089540) false).map Grid.toRows)
private def box27121_15_gram5_left : Option (Grid 12) := box27121_15_gram5_leftRows.map Grid.ofRows
private theorem box27121_15_gram5_left_eq : splitChild? row27121Orientation.signs box27121_15_gram4_left 0 0 0 7 (97309804089540) false = box27121_15_gram5_left := by decide +kernel

private def box27121_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram4_left 0 0 0 7 (97309804089540) true).map Grid.toRows)
private def box27121_15_gram5_right : Option (Grid 12) := box27121_15_gram5_rightRows.map Grid.ofRows
private theorem box27121_15_gram5_right_eq : splitChild? row27121Orientation.signs box27121_15_gram4_left 0 0 0 7 (97309804089540) true = box27121_15_gram5_right := by decide +kernel

private def box27121_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram5_left.bind (run row27121Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27121_15_gram6_run0 : Option (Grid 12) := box27121_15_gram6_run0Rows.map Grid.ofRows
private theorem box27121_15_gram6_run0_eq : (box27121_15_gram5_left.bind (run row27121Orientation.signs 1 0x9072)) = box27121_15_gram6_run0 := by decide +kernel

private theorem box27121_15_gram6_run : box27121_15_gram5_left.bind (run row27121Orientation.signs 1 0x9072) = box27121_15_gram6_run0 :=
  box27121_15_gram6_run0_eq

private def box27121_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram6_run0 0 0 4 7 (-190828345813943) false).map Grid.toRows)
private def box27121_15_gram6_left : Option (Grid 12) := box27121_15_gram6_leftRows.map Grid.ofRows
private theorem box27121_15_gram6_left_eq : splitChild? row27121Orientation.signs box27121_15_gram6_run0 0 0 4 7 (-190828345813943) false = box27121_15_gram6_left := by decide +kernel

private def box27121_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram6_run0 0 0 4 7 (-190828345813943) true).map Grid.toRows)
private def box27121_15_gram6_right : Option (Grid 12) := box27121_15_gram6_rightRows.map Grid.ofRows
private theorem box27121_15_gram6_right_eq : splitChild? row27121Orientation.signs box27121_15_gram6_run0 0 0 4 7 (-190828345813943) true = box27121_15_gram6_right := by decide +kernel

private def box27121_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram6_left.bind (run row27121Orientation.signs 4 0xa094a974a0749074))).map Grid.toRows)
private def box27121_15_gram7_run0 : Option (Grid 12) := box27121_15_gram7_run0Rows.map Grid.ofRows
private theorem box27121_15_gram7_run0_eq : (box27121_15_gram6_left.bind (run row27121Orientation.signs 4 0xa094a974a0749074)) = box27121_15_gram7_run0 := by decide +kernel

private theorem box27121_15_gram7_run : box27121_15_gram6_left.bind (run row27121Orientation.signs 4 0xa094a974a0749074) = box27121_15_gram7_run0 :=
  box27121_15_gram7_run0_eq

def box27121_15_gram7 : Tree 12 := .close 4 0xa094a974a0749074
private theorem box27121_15_gram7_checked : box27121_15_gram7.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box27121_15_gram7_run (by decide +kernel)

private def box27121_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram6_right.bind (run row27121Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box27121_15_gram8_run0 : Option (Grid 12) := box27121_15_gram8_run0Rows.map Grid.ofRows
private theorem box27121_15_gram8_run0_eq : (box27121_15_gram6_right.bind (run row27121Orientation.signs 2 0x70949074)) = box27121_15_gram8_run0 := by decide +kernel

private theorem box27121_15_gram8_run : box27121_15_gram6_right.bind (run row27121Orientation.signs 2 0x70949074) = box27121_15_gram8_run0 :=
  box27121_15_gram8_run0_eq

def box27121_15_gram8 : Tree 12 := .close 2 0x70949074
private theorem box27121_15_gram8_checked : box27121_15_gram8.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box27121_15_gram8_run (by decide +kernel)

def box27121_15_gram6 : Tree 12 := .split 1 0x9072 4 7 (-190828345813943) box27121_15_gram7 box27121_15_gram8
private theorem box27121_15_gram6_checked : box27121_15_gram6.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box27121_15_gram6_run box27121_15_gram6_left_eq box27121_15_gram6_right_eq box27121_15_gram7_checked box27121_15_gram8_checked

private def box27121_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram5_right.bind (run row27121Orientation.signs 2 0x73407320))).map Grid.toRows)
private def box27121_15_gram9_run0 : Option (Grid 12) := box27121_15_gram9_run0Rows.map Grid.ofRows
private theorem box27121_15_gram9_run0_eq : (box27121_15_gram5_right.bind (run row27121Orientation.signs 2 0x73407320)) = box27121_15_gram9_run0 := by decide +kernel

private theorem box27121_15_gram9_run : box27121_15_gram5_right.bind (run row27121Orientation.signs 2 0x73407320) = box27121_15_gram9_run0 :=
  box27121_15_gram9_run0_eq

private def box27121_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram9_run0 0 0 4 7 (-190828345813943) false).map Grid.toRows)
private def box27121_15_gram9_left : Option (Grid 12) := box27121_15_gram9_leftRows.map Grid.ofRows
private theorem box27121_15_gram9_left_eq : splitChild? row27121Orientation.signs box27121_15_gram9_run0 0 0 4 7 (-190828345813943) false = box27121_15_gram9_left := by decide +kernel

private def box27121_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram9_run0 0 0 4 7 (-190828345813943) true).map Grid.toRows)
private def box27121_15_gram9_right : Option (Grid 12) := box27121_15_gram9_rightRows.map Grid.ofRows
private theorem box27121_15_gram9_right_eq : splitChild? row27121Orientation.signs box27121_15_gram9_run0 0 0 4 7 (-190828345813943) true = box27121_15_gram9_right := by decide +kernel

private def box27121_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram9_left.bind (run row27121Orientation.signs 8 0xb3a871a4a194a97452a3a87332707340))).map Grid.toRows)
private def box27121_15_gram10_run0 : Option (Grid 12) := box27121_15_gram10_run0Rows.map Grid.ofRows
private theorem box27121_15_gram10_run0_eq : (box27121_15_gram9_left.bind (run row27121Orientation.signs 8 0xb3a871a4a194a97452a3a87332707340)) = box27121_15_gram10_run0 := by decide +kernel

private theorem box27121_15_gram10_run : box27121_15_gram9_left.bind (run row27121Orientation.signs 8 0xb3a871a4a194a97452a3a87332707340) = box27121_15_gram10_run0 :=
  box27121_15_gram10_run0_eq

private def box27121_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram10_run0 0 0 0 7 (108548709445530) false).map Grid.toRows)
private def box27121_15_gram10_left : Option (Grid 12) := box27121_15_gram10_leftRows.map Grid.ofRows
private theorem box27121_15_gram10_left_eq : splitChild? row27121Orientation.signs box27121_15_gram10_run0 0 0 0 7 (108548709445530) false = box27121_15_gram10_left := by decide +kernel

private def box27121_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram10_run0 0 0 0 7 (108548709445530) true).map Grid.toRows)
private def box27121_15_gram10_right : Option (Grid 12) := box27121_15_gram10_rightRows.map Grid.ofRows
private theorem box27121_15_gram10_right_eq : splitChild? row27121Orientation.signs box27121_15_gram10_run0 0 0 0 7 (108548709445530) true = box27121_15_gram10_right := by decide +kernel

private def box27121_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram10_left.bind (run row27121Orientation.signs 4 0x70a4a074a0737340))).map Grid.toRows)
private def box27121_15_gram11_run0 : Option (Grid 12) := box27121_15_gram11_run0Rows.map Grid.ofRows
private theorem box27121_15_gram11_run0_eq : (box27121_15_gram10_left.bind (run row27121Orientation.signs 4 0x70a4a074a0737340)) = box27121_15_gram11_run0 := by decide +kernel

private theorem box27121_15_gram11_run : box27121_15_gram10_left.bind (run row27121Orientation.signs 4 0x70a4a074a0737340) = box27121_15_gram11_run0 :=
  box27121_15_gram11_run0_eq

def box27121_15_gram11 : Tree 12 := .close 4 0x70a4a074a0737340
private theorem box27121_15_gram11_checked : box27121_15_gram11.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box27121_15_gram11_run (by decide +kernel)

private def box27121_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram10_right.bind (run row27121Orientation.signs 32 0x706575a3508350735063804360436342604276325371504142318490324021406320421063b8549742972197538785b6b3a5869575a3b573857380735073b7a290728791537192a071302130b3a885b686b471a475a3a8738473a273a173a07390726072b53253713270734071307320))).map Grid.toRows)
private def box27121_15_gram12_run0 : Option (Grid 12) := box27121_15_gram12_run0Rows.map Grid.ofRows
private theorem box27121_15_gram12_run0_eq : (box27121_15_gram10_right.bind (run row27121Orientation.signs 32 0x706575a3508350735063804360436342604276325371504142318490324021406320421063b8549742972197538785b6b3a5869575a3b573857380735073b7a290728791537192a071302130b3a885b686b471a475a3a8738473a273a173a07390726072b53253713270734071307320)) = box27121_15_gram12_run0 := by decide +kernel

private def box27121_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram12_run0.bind (run row27121Orientation.signs 24 0x706575a3508350735063804360436342604276325371504142318490324021406320421063b8549742972197538785b6))).map Grid.toRows)
private def box27121_15_gram12_run32 : Option (Grid 12) := box27121_15_gram12_run32Rows.map Grid.ofRows
private theorem box27121_15_gram12_run32_eq : (box27121_15_gram12_run0.bind (run row27121Orientation.signs 24 0x706575a3508350735063804360436342604276325371504142318490324021406320421063b8549742972197538785b6)) = box27121_15_gram12_run32 := by decide +kernel

private theorem box27121_15_gram12_run : box27121_15_gram10_right.bind (run row27121Orientation.signs 56 0x706575a3508350735063804360436342604276325371504142318490324021406320421063b8549742972197538785b6b3a5869575a3b573857380735073b7a290728791537192a071302130b3a885b686b471a475a3a8738473a273a173a07390726072b53253713270734071307320) = box27121_15_gram12_run32 :=
  run_from_eq row27121Orientation.signs 32 24 0x706575a3508350735063804360436342604276325371504142318490324021406320421063b8549742972197538785b6b3a5869575a3b573857380735073b7a290728791537192a071302130b3a885b686b471a475a3a8738473a273a173a07390726072b53253713270734071307320 box27121_15_gram12_run0_eq (box27121_15_gram12_run32_eq)

def box27121_15_gram12 : Tree 12 := .close 56 0x706575a3508350735063804360436342604276325371504142318490324021406320421063b8549742972197538785b6b3a5869575a3b573857380735073b7a290728791537192a071302130b3a885b686b471a475a3a8738473a273a173a07390726072b53253713270734071307320
private theorem box27121_15_gram12_checked : box27121_15_gram12.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box27121_15_gram12_run (by decide +kernel)

def box27121_15_gram10 : Tree 12 := .split 8 0xb3a871a4a194a97452a3a87332707340 0 7 (108548709445530) box27121_15_gram11 box27121_15_gram12
private theorem box27121_15_gram10_checked : box27121_15_gram10.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box27121_15_gram10_run box27121_15_gram10_left_eq box27121_15_gram10_right_eq box27121_15_gram11_checked box27121_15_gram12_checked

private def box27121_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram9_right.bind (run row27121Orientation.signs 3 0x71a4a194a974))).map Grid.toRows)
private def box27121_15_gram13_run0 : Option (Grid 12) := box27121_15_gram13_run0Rows.map Grid.ofRows
private theorem box27121_15_gram13_run0_eq : (box27121_15_gram9_right.bind (run row27121Orientation.signs 3 0x71a4a194a974)) = box27121_15_gram13_run0 := by decide +kernel

private theorem box27121_15_gram13_run : box27121_15_gram9_right.bind (run row27121Orientation.signs 3 0x71a4a194a974) = box27121_15_gram13_run0 :=
  box27121_15_gram13_run0_eq

private def box27121_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram13_run0 0 0 0 7 (108548709445530) false).map Grid.toRows)
private def box27121_15_gram13_left : Option (Grid 12) := box27121_15_gram13_leftRows.map Grid.ofRows
private theorem box27121_15_gram13_left_eq : splitChild? row27121Orientation.signs box27121_15_gram13_run0 0 0 0 7 (108548709445530) false = box27121_15_gram13_left := by decide +kernel

private def box27121_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram13_run0 0 0 0 7 (108548709445530) true).map Grid.toRows)
private def box27121_15_gram13_right : Option (Grid 12) := box27121_15_gram13_rightRows.map Grid.ofRows
private theorem box27121_15_gram13_right_eq : splitChild? row27121Orientation.signs box27121_15_gram13_run0 0 0 0 7 (108548709445530) true = box27121_15_gram13_right := by decide +kernel

private def box27121_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram13_left.bind (run row27121Orientation.signs 4 0x3170734071407130))).map Grid.toRows)
private def box27121_15_gram14_run0 : Option (Grid 12) := box27121_15_gram14_run0Rows.map Grid.ofRows
private theorem box27121_15_gram14_run0_eq : (box27121_15_gram13_left.bind (run row27121Orientation.signs 4 0x3170734071407130)) = box27121_15_gram14_run0 := by decide +kernel

private theorem box27121_15_gram14_run : box27121_15_gram13_left.bind (run row27121Orientation.signs 4 0x3170734071407130) = box27121_15_gram14_run0 :=
  box27121_15_gram14_run0_eq

def box27121_15_gram14 : Tree 12 := .close 4 0x3170734071407130
private theorem box27121_15_gram14_checked : box27121_15_gram14.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box27121_15_gram14_run (by decide +kernel)

private def box27121_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram13_right.bind (run row27121Orientation.signs 6 0xa074a073a043a37073407320))).map Grid.toRows)
private def box27121_15_gram15_run0 : Option (Grid 12) := box27121_15_gram15_run0Rows.map Grid.ofRows
private theorem box27121_15_gram15_run0_eq : (box27121_15_gram13_right.bind (run row27121Orientation.signs 6 0xa074a073a043a37073407320)) = box27121_15_gram15_run0 := by decide +kernel

private theorem box27121_15_gram15_run : box27121_15_gram13_right.bind (run row27121Orientation.signs 6 0xa074a073a043a37073407320) = box27121_15_gram15_run0 :=
  box27121_15_gram15_run0_eq

def box27121_15_gram15 : Tree 12 := .close 6 0xa074a073a043a37073407320
private theorem box27121_15_gram15_checked : box27121_15_gram15.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box27121_15_gram15_run (by decide +kernel)

def box27121_15_gram13 : Tree 12 := .split 3 0x71a4a194a974 0 7 (108548709445530) box27121_15_gram14 box27121_15_gram15
private theorem box27121_15_gram13_checked : box27121_15_gram13.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box27121_15_gram13_run box27121_15_gram13_left_eq box27121_15_gram13_right_eq box27121_15_gram14_checked box27121_15_gram15_checked

def box27121_15_gram9 : Tree 12 := .split 2 0x73407320 4 7 (-190828345813943) box27121_15_gram10 box27121_15_gram13
private theorem box27121_15_gram9_checked : box27121_15_gram9.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box27121_15_gram9_run box27121_15_gram9_left_eq box27121_15_gram9_right_eq box27121_15_gram10_checked box27121_15_gram13_checked

def box27121_15_gram5 : Tree 12 := .split 0 0x0 0 7 (97309804089540) box27121_15_gram6 box27121_15_gram9
private theorem box27121_15_gram5_checked : box27121_15_gram5.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box27121_15_gram5_run box27121_15_gram5_left_eq box27121_15_gram5_right_eq box27121_15_gram6_checked box27121_15_gram9_checked

private def box27121_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram4_right.bind (run row27121Orientation.signs 5 0x73a0a09784a790a7a974))).map Grid.toRows)
private def box27121_15_gram16_run0 : Option (Grid 12) := box27121_15_gram16_run0Rows.map Grid.ofRows
private theorem box27121_15_gram16_run0_eq : (box27121_15_gram4_right.bind (run row27121Orientation.signs 5 0x73a0a09784a790a7a974)) = box27121_15_gram16_run0 := by decide +kernel

private theorem box27121_15_gram16_run : box27121_15_gram4_right.bind (run row27121Orientation.signs 5 0x73a0a09784a790a7a974) = box27121_15_gram16_run0 :=
  box27121_15_gram16_run0_eq

private def box27121_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram16_run0 0 0 0 7 (97354676308816) false).map Grid.toRows)
private def box27121_15_gram16_left : Option (Grid 12) := box27121_15_gram16_leftRows.map Grid.ofRows
private theorem box27121_15_gram16_left_eq : splitChild? row27121Orientation.signs box27121_15_gram16_run0 0 0 0 7 (97354676308816) false = box27121_15_gram16_left := by decide +kernel

private def box27121_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram16_run0 0 0 0 7 (97354676308816) true).map Grid.toRows)
private def box27121_15_gram16_right : Option (Grid 12) := box27121_15_gram16_rightRows.map Grid.ofRows
private theorem box27121_15_gram16_right_eq : splitChild? row27121Orientation.signs box27121_15_gram16_run0 0 0 0 7 (97354676308816) true = box27121_15_gram16_right := by decide +kernel

private def box27121_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram16_left.bind (run row27121Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box27121_15_gram17_run0 : Option (Grid 12) := box27121_15_gram17_run0Rows.map Grid.ofRows
private theorem box27121_15_gram17_run0_eq : (box27121_15_gram16_left.bind (run row27121Orientation.signs 2 0x70949074)) = box27121_15_gram17_run0 := by decide +kernel

private theorem box27121_15_gram17_run : box27121_15_gram16_left.bind (run row27121Orientation.signs 2 0x70949074) = box27121_15_gram17_run0 :=
  box27121_15_gram17_run0_eq

def box27121_15_gram17 : Tree 12 := .close 2 0x70949074
private theorem box27121_15_gram17_checked : box27121_15_gram17.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box27121_15_gram17_run (by decide +kernel)

private def box27121_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram16_right.bind (run row27121Orientation.signs 9 0x409770949084807480438470807390727320))).map Grid.toRows)
private def box27121_15_gram18_run0 : Option (Grid 12) := box27121_15_gram18_run0Rows.map Grid.ofRows
private theorem box27121_15_gram18_run0_eq : (box27121_15_gram16_right.bind (run row27121Orientation.signs 9 0x409770949084807480438470807390727320)) = box27121_15_gram18_run0 := by decide +kernel

private theorem box27121_15_gram18_run : box27121_15_gram16_right.bind (run row27121Orientation.signs 9 0x409770949084807480438470807390727320) = box27121_15_gram18_run0 :=
  box27121_15_gram18_run0_eq

def box27121_15_gram18 : Tree 12 := .close 9 0x409770949084807480438470807390727320
private theorem box27121_15_gram18_checked : box27121_15_gram18.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box27121_15_gram18_run (by decide +kernel)

def box27121_15_gram16 : Tree 12 := .split 5 0x73a0a09784a790a7a974 0 7 (97354676308816) box27121_15_gram17 box27121_15_gram18
private theorem box27121_15_gram16_checked : box27121_15_gram16.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box27121_15_gram16_run box27121_15_gram16_left_eq box27121_15_gram16_right_eq box27121_15_gram17_checked box27121_15_gram18_checked

def box27121_15_gram4 : Tree 12 := .split 0 0x0 4 7 (-171957833978447) box27121_15_gram5 box27121_15_gram16
private theorem box27121_15_gram4_checked : box27121_15_gram4.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27121_15_gram4_run box27121_15_gram4_left_eq box27121_15_gram4_right_eq box27121_15_gram5_checked box27121_15_gram16_checked

def box27121_15_gram2 : Tree 12 := .split 0 0x0 0 7 (74831993377561) box27121_15_gram3 box27121_15_gram4
private theorem box27121_15_gram2_checked : box27121_15_gram2.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27121_15_gram2_run box27121_15_gram2_left_eq box27121_15_gram2_right_eq box27121_15_gram3_checked box27121_15_gram4_checked

private def box27121_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram1_right.bind (run row27121Orientation.signs 6 0xb0a770b4b794b074b072b740))).map Grid.toRows)
private def box27121_15_gram19_run0 : Option (Grid 12) := box27121_15_gram19_run0Rows.map Grid.ofRows
private theorem box27121_15_gram19_run0_eq : (box27121_15_gram1_right.bind (run row27121Orientation.signs 6 0xb0a770b4b794b074b072b740)) = box27121_15_gram19_run0 := by decide +kernel

private theorem box27121_15_gram19_run : box27121_15_gram1_right.bind (run row27121Orientation.signs 6 0xb0a770b4b794b074b072b740) = box27121_15_gram19_run0 :=
  box27121_15_gram19_run0_eq

def box27121_15_gram19 : Tree 12 := .close 6 0xb0a770b4b794b074b072b740
private theorem box27121_15_gram19_checked : box27121_15_gram19.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box27121_15_gram19_run (by decide +kernel)

def box27121_15_gram1 : Tree 12 := .split 1 0xb072 4 7 (-134216810307455) box27121_15_gram2 box27121_15_gram19
private theorem box27121_15_gram1_checked : box27121_15_gram1.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27121_15_gram1_run box27121_15_gram1_left_eq box27121_15_gram1_right_eq box27121_15_gram2_checked box27121_15_gram19_checked

private def box27121_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram0_right.bind (run row27121Orientation.signs 12 0x2130b5733270b7a8b3a873a8a87373a8a87373a8a0727320))).map Grid.toRows)
private def box27121_15_gram20_run0 : Option (Grid 12) := box27121_15_gram20_run0Rows.map Grid.ofRows
private theorem box27121_15_gram20_run0_eq : (box27121_15_gram0_right.bind (run row27121Orientation.signs 12 0x2130b5733270b7a8b3a873a8a87373a8a87373a8a0727320)) = box27121_15_gram20_run0 := by decide +kernel

private theorem box27121_15_gram20_run : box27121_15_gram0_right.bind (run row27121Orientation.signs 12 0x2130b5733270b7a8b3a873a8a87373a8a87373a8a0727320) = box27121_15_gram20_run0 :=
  box27121_15_gram20_run0_eq

private def box27121_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram20_run0 0 0 4 7 (-134216810307455) false).map Grid.toRows)
private def box27121_15_gram20_left : Option (Grid 12) := box27121_15_gram20_leftRows.map Grid.ofRows
private theorem box27121_15_gram20_left_eq : splitChild? row27121Orientation.signs box27121_15_gram20_run0 0 0 4 7 (-134216810307455) false = box27121_15_gram20_left := by decide +kernel

private def box27121_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram20_run0 0 0 4 7 (-134216810307455) true).map Grid.toRows)
private def box27121_15_gram20_right : Option (Grid 12) := box27121_15_gram20_rightRows.map Grid.ofRows
private theorem box27121_15_gram20_right_eq : splitChild? row27121Orientation.signs box27121_15_gram20_run0 0 0 4 7 (-134216810307455) true = box27121_15_gram20_right := by decide +kernel

private theorem box27121_15_gram21_run : box27121_15_gram20_left.bind (run row27121Orientation.signs 0 0x0) = box27121_15_gram20_left :=
  run_from_zero row27121Orientation.signs 0 box27121_15_gram20_left

private def box27121_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram20_left 0 0 0 7 (158263333359131) false).map Grid.toRows)
private def box27121_15_gram21_left : Option (Grid 12) := box27121_15_gram21_leftRows.map Grid.ofRows
private theorem box27121_15_gram21_left_eq : splitChild? row27121Orientation.signs box27121_15_gram20_left 0 0 0 7 (158263333359131) false = box27121_15_gram21_left := by decide +kernel

private def box27121_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram20_left 0 0 0 7 (158263333359131) true).map Grid.toRows)
private def box27121_15_gram21_right : Option (Grid 12) := box27121_15_gram21_rightRows.map Grid.ofRows
private theorem box27121_15_gram21_right_eq : splitChild? row27121Orientation.signs box27121_15_gram20_left 0 0 0 7 (158263333359131) true = box27121_15_gram21_right := by decide +kernel

private def box27121_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram21_left.bind (run row27121Orientation.signs 1 0x6072))).map Grid.toRows)
private def box27121_15_gram22_run0 : Option (Grid 12) := box27121_15_gram22_run0Rows.map Grid.ofRows
private theorem box27121_15_gram22_run0_eq : (box27121_15_gram21_left.bind (run row27121Orientation.signs 1 0x6072)) = box27121_15_gram22_run0 := by decide +kernel

private theorem box27121_15_gram22_run : box27121_15_gram21_left.bind (run row27121Orientation.signs 1 0x6072) = box27121_15_gram22_run0 :=
  box27121_15_gram22_run0_eq

private def box27121_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram22_run0 0 0 4 7 (-171957833978447) false).map Grid.toRows)
private def box27121_15_gram22_left : Option (Grid 12) := box27121_15_gram22_leftRows.map Grid.ofRows
private theorem box27121_15_gram22_left_eq : splitChild? row27121Orientation.signs box27121_15_gram22_run0 0 0 4 7 (-171957833978447) false = box27121_15_gram22_left := by decide +kernel

private def box27121_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram22_run0 0 0 4 7 (-171957833978447) true).map Grid.toRows)
private def box27121_15_gram22_right : Option (Grid 12) := box27121_15_gram22_rightRows.map Grid.ofRows
private theorem box27121_15_gram22_right_eq : splitChild? row27121Orientation.signs box27121_15_gram22_run0 0 0 4 7 (-171957833978447) true = box27121_15_gram22_right := by decide +kernel

private theorem box27121_15_gram23_run : box27121_15_gram22_left.bind (run row27121Orientation.signs 0 0x0) = box27121_15_gram22_left :=
  run_from_zero row27121Orientation.signs 0 box27121_15_gram22_left

private def box27121_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram22_left 0 0 0 7 (139025474080325) false).map Grid.toRows)
private def box27121_15_gram23_left : Option (Grid 12) := box27121_15_gram23_leftRows.map Grid.ofRows
private theorem box27121_15_gram23_left_eq : splitChild? row27121Orientation.signs box27121_15_gram22_left 0 0 0 7 (139025474080325) false = box27121_15_gram23_left := by decide +kernel

private def box27121_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram22_left 0 0 0 7 (139025474080325) true).map Grid.toRows)
private def box27121_15_gram23_right : Option (Grid 12) := box27121_15_gram23_rightRows.map Grid.ofRows
private theorem box27121_15_gram23_right_eq : splitChild? row27121Orientation.signs box27121_15_gram22_left 0 0 0 7 (139025474080325) true = box27121_15_gram23_right := by decide +kernel

private def box27121_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram23_left.bind (run row27121Orientation.signs 32 0x53105398509893a785b690725091857186909270a9408640934093108143804390726042423192a08490a940429771a49072928190818270a1307130213085b68296927586b48473a27382735273a073807332707340))).map Grid.toRows)
private def box27121_15_gram24_run0 : Option (Grid 12) := box27121_15_gram24_run0Rows.map Grid.ofRows
private theorem box27121_15_gram24_run0_eq : (box27121_15_gram23_left.bind (run row27121Orientation.signs 32 0x53105398509893a785b690725091857186909270a9408640934093108143804390726042423192a08490a940429771a49072928190818270a1307130213085b68296927586b48473a27382735273a073807332707340)) = box27121_15_gram24_run0 := by decide +kernel

private def box27121_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram24_run0.bind (run row27121Orientation.signs 11 0x53105398509893a785b690725091857186909270a940))).map Grid.toRows)
private def box27121_15_gram24_run32 : Option (Grid 12) := box27121_15_gram24_run32Rows.map Grid.ofRows
private theorem box27121_15_gram24_run32_eq : (box27121_15_gram24_run0.bind (run row27121Orientation.signs 11 0x53105398509893a785b690725091857186909270a940)) = box27121_15_gram24_run32 := by decide +kernel

private theorem box27121_15_gram24_run : box27121_15_gram23_left.bind (run row27121Orientation.signs 43 0x53105398509893a785b690725091857186909270a9408640934093108143804390726042423192a08490a940429771a49072928190818270a1307130213085b68296927586b48473a27382735273a073807332707340) = box27121_15_gram24_run32 :=
  run_from_eq row27121Orientation.signs 32 11 0x53105398509893a785b690725091857186909270a9408640934093108143804390726042423192a08490a940429771a49072928190818270a1307130213085b68296927586b48473a27382735273a073807332707340 box27121_15_gram24_run0_eq (box27121_15_gram24_run32_eq)

def box27121_15_gram24 : Tree 12 := .close 43 0x53105398509893a785b690725091857186909270a9408640934093108143804390726042423192a08490a940429771a49072928190818270a1307130213085b68296927586b48473a27382735273a073807332707340
private theorem box27121_15_gram24_checked : box27121_15_gram24.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box27121_15_gram24_run (by decide +kernel)

private def box27121_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram23_right.bind (run row27121Orientation.signs 25 0x8490841081a58094a873804390729281857184a0a140a1307130213085b6829686b484738273a0738073a072327073407320))).map Grid.toRows)
private def box27121_15_gram25_run0 : Option (Grid 12) := box27121_15_gram25_run0Rows.map Grid.ofRows
private theorem box27121_15_gram25_run0_eq : (box27121_15_gram23_right.bind (run row27121Orientation.signs 25 0x8490841081a58094a873804390729281857184a0a140a1307130213085b6829686b484738273a0738073a072327073407320)) = box27121_15_gram25_run0 := by decide +kernel

private theorem box27121_15_gram25_run : box27121_15_gram23_right.bind (run row27121Orientation.signs 25 0x8490841081a58094a873804390729281857184a0a140a1307130213085b6829686b484738273a0738073a072327073407320) = box27121_15_gram25_run0 :=
  box27121_15_gram25_run0_eq

def box27121_15_gram25 : Tree 12 := .close 25 0x8490841081a58094a873804390729281857184a0a140a1307130213085b6829686b484738273a0738073a072327073407320
private theorem box27121_15_gram25_checked : box27121_15_gram25.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box27121_15_gram25_run (by decide +kernel)

def box27121_15_gram23 : Tree 12 := .split 0 0x0 0 7 (139025474080325) box27121_15_gram24 box27121_15_gram25
private theorem box27121_15_gram23_checked : box27121_15_gram23.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box27121_15_gram23_run box27121_15_gram23_left_eq box27121_15_gram23_right_eq box27121_15_gram24_checked box27121_15_gram25_checked

private def box27121_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram22_right.bind (run row27121Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27121_15_gram26_run0 : Option (Grid 12) := box27121_15_gram26_run0Rows.map Grid.ofRows
private theorem box27121_15_gram26_run0_eq : (box27121_15_gram22_right.bind (run row27121Orientation.signs 1 0xa974)) = box27121_15_gram26_run0 := by decide +kernel

private theorem box27121_15_gram26_run : box27121_15_gram22_right.bind (run row27121Orientation.signs 1 0xa974) = box27121_15_gram26_run0 :=
  box27121_15_gram26_run0_eq

private def box27121_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram26_run0 0 0 0 7 (139025474080325) false).map Grid.toRows)
private def box27121_15_gram26_left : Option (Grid 12) := box27121_15_gram26_leftRows.map Grid.ofRows
private theorem box27121_15_gram26_left_eq : splitChild? row27121Orientation.signs box27121_15_gram26_run0 0 0 0 7 (139025474080325) false = box27121_15_gram26_left := by decide +kernel

private def box27121_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram26_run0 0 0 0 7 (139025474080325) true).map Grid.toRows)
private def box27121_15_gram26_right : Option (Grid 12) := box27121_15_gram26_rightRows.map Grid.ofRows
private theorem box27121_15_gram26_right_eq : splitChild? row27121Orientation.signs box27121_15_gram26_run0 0 0 0 7 (139025474080325) true = box27121_15_gram26_right := by decide +kernel

private def box27121_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram26_left.bind (run row27121Orientation.signs 4 0x4231213042973270))).map Grid.toRows)
private def box27121_15_gram27_run0 : Option (Grid 12) := box27121_15_gram27_run0Rows.map Grid.ofRows
private theorem box27121_15_gram27_run0_eq : (box27121_15_gram26_left.bind (run row27121Orientation.signs 4 0x4231213042973270)) = box27121_15_gram27_run0 := by decide +kernel

private theorem box27121_15_gram27_run : box27121_15_gram26_left.bind (run row27121Orientation.signs 4 0x4231213042973270) = box27121_15_gram27_run0 :=
  box27121_15_gram27_run0_eq

private def box27121_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram27_run0 0 0 4 7 (-153087322142951) false).map Grid.toRows)
private def box27121_15_gram27_left : Option (Grid 12) := box27121_15_gram27_leftRows.map Grid.ofRows
private theorem box27121_15_gram27_left_eq : splitChild? row27121Orientation.signs box27121_15_gram27_run0 0 0 4 7 (-153087322142951) false = box27121_15_gram27_left := by decide +kernel

private def box27121_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_15_gram27_run0 0 0 4 7 (-153087322142951) true).map Grid.toRows)
private def box27121_15_gram27_right : Option (Grid 12) := box27121_15_gram27_rightRows.map Grid.ofRows
private theorem box27121_15_gram27_right_eq : splitChild? row27121Orientation.signs box27121_15_gram27_run0 0 0 4 7 (-153087322142951) true = box27121_15_gram27_right := by decide +kernel

private def box27121_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram27_left.bind (run row27121Orientation.signs 4 0x70a4a074a0737340))).map Grid.toRows)
private def box27121_15_gram28_run0 : Option (Grid 12) := box27121_15_gram28_run0Rows.map Grid.ofRows
private theorem box27121_15_gram28_run0_eq : (box27121_15_gram27_left.bind (run row27121Orientation.signs 4 0x70a4a074a0737340)) = box27121_15_gram28_run0 := by decide +kernel

private theorem box27121_15_gram28_run : box27121_15_gram27_left.bind (run row27121Orientation.signs 4 0x70a4a074a0737340) = box27121_15_gram28_run0 :=
  box27121_15_gram28_run0_eq

def box27121_15_gram28 : Tree 12 := .close 4 0x70a4a074a0737340
private theorem box27121_15_gram28_checked : box27121_15_gram28.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box27121_15_gram28_run (by decide +kernel)

private def box27121_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram27_right.bind (run row27121Orientation.signs 2 0x70424270))).map Grid.toRows)
private def box27121_15_gram29_run0 : Option (Grid 12) := box27121_15_gram29_run0Rows.map Grid.ofRows
private theorem box27121_15_gram29_run0_eq : (box27121_15_gram27_right.bind (run row27121Orientation.signs 2 0x70424270)) = box27121_15_gram29_run0 := by decide +kernel

private theorem box27121_15_gram29_run : box27121_15_gram27_right.bind (run row27121Orientation.signs 2 0x70424270) = box27121_15_gram29_run0 :=
  box27121_15_gram29_run0_eq

def box27121_15_gram29 : Tree 12 := .close 2 0x70424270
private theorem box27121_15_gram29_checked : box27121_15_gram29.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box27121_15_gram29_run (by decide +kernel)

def box27121_15_gram27 : Tree 12 := .split 4 0x4231213042973270 4 7 (-153087322142951) box27121_15_gram28 box27121_15_gram29
private theorem box27121_15_gram27_checked : box27121_15_gram27.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box27121_15_gram27_run box27121_15_gram27_left_eq box27121_15_gram27_right_eq box27121_15_gram28_checked box27121_15_gram29_checked

private def box27121_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram26_right.bind (run row27121Orientation.signs 26 0x21402130421032104297219792a471a4a273a13242313270a1407130213073a842979275a873a2735273a073a072327073407320))).map Grid.toRows)
private def box27121_15_gram30_run0 : Option (Grid 12) := box27121_15_gram30_run0Rows.map Grid.ofRows
private theorem box27121_15_gram30_run0_eq : (box27121_15_gram26_right.bind (run row27121Orientation.signs 26 0x21402130421032104297219792a471a4a273a13242313270a1407130213073a842979275a873a2735273a073a072327073407320)) = box27121_15_gram30_run0 := by decide +kernel

private theorem box27121_15_gram30_run : box27121_15_gram26_right.bind (run row27121Orientation.signs 26 0x21402130421032104297219792a471a4a273a13242313270a1407130213073a842979275a873a2735273a073a072327073407320) = box27121_15_gram30_run0 :=
  box27121_15_gram30_run0_eq

def box27121_15_gram30 : Tree 12 := .close 26 0x21402130421032104297219792a471a4a273a13242313270a1407130213073a842979275a873a2735273a073a072327073407320
private theorem box27121_15_gram30_checked : box27121_15_gram30.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box27121_15_gram30_run (by decide +kernel)

def box27121_15_gram26 : Tree 12 := .split 1 0xa974 0 7 (139025474080325) box27121_15_gram27 box27121_15_gram30
private theorem box27121_15_gram26_checked : box27121_15_gram26.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box27121_15_gram26_run box27121_15_gram26_left_eq box27121_15_gram26_right_eq box27121_15_gram27_checked box27121_15_gram30_checked

def box27121_15_gram22 : Tree 12 := .split 1 0x6072 4 7 (-171957833978447) box27121_15_gram23 box27121_15_gram26
private theorem box27121_15_gram22_checked : box27121_15_gram22.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box27121_15_gram22_run box27121_15_gram22_left_eq box27121_15_gram22_right_eq box27121_15_gram23_checked box27121_15_gram26_checked

private def box27121_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram21_right.bind (run row27121Orientation.signs 6 0x732073a832a7a873a2737320))).map Grid.toRows)
private def box27121_15_gram31_run0 : Option (Grid 12) := box27121_15_gram31_run0Rows.map Grid.ofRows
private theorem box27121_15_gram31_run0_eq : (box27121_15_gram21_right.bind (run row27121Orientation.signs 6 0x732073a832a7a873a2737320)) = box27121_15_gram31_run0 := by decide +kernel

private theorem box27121_15_gram31_run : box27121_15_gram21_right.bind (run row27121Orientation.signs 6 0x732073a832a7a873a2737320) = box27121_15_gram31_run0 :=
  box27121_15_gram31_run0_eq

def box27121_15_gram31 : Tree 12 := .close 6 0x732073a832a7a873a2737320
private theorem box27121_15_gram31_checked : box27121_15_gram31.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box27121_15_gram31_run (by decide +kernel)

def box27121_15_gram21 : Tree 12 := .split 0 0x0 0 7 (158263333359131) box27121_15_gram22 box27121_15_gram31
private theorem box27121_15_gram21_checked : box27121_15_gram21.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box27121_15_gram21_run box27121_15_gram21_left_eq box27121_15_gram21_right_eq box27121_15_gram22_checked box27121_15_gram31_checked

private def box27121_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_15_gram20_right.bind (run row27121Orientation.signs 18 0x4231214042302130321042a7a29792a621b4a64242a7a29792a642a6b1a5a695a195a974))).map Grid.toRows)
private def box27121_15_gram32_run0 : Option (Grid 12) := box27121_15_gram32_run0Rows.map Grid.ofRows
private theorem box27121_15_gram32_run0_eq : (box27121_15_gram20_right.bind (run row27121Orientation.signs 18 0x4231214042302130321042a7a29792a621b4a64242a7a29792a642a6b1a5a695a195a974)) = box27121_15_gram32_run0 := by decide +kernel

private theorem box27121_15_gram32_run : box27121_15_gram20_right.bind (run row27121Orientation.signs 18 0x4231214042302130321042a7a29792a621b4a64242a7a29792a642a6b1a5a695a195a974) = box27121_15_gram32_run0 :=
  box27121_15_gram32_run0_eq

def box27121_15_gram32 : Tree 12 := .close 18 0x4231214042302130321042a7a29792a621b4a64242a7a29792a642a6b1a5a695a195a974
private theorem box27121_15_gram32_checked : box27121_15_gram32.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box27121_15_gram32_run (by decide +kernel)

def box27121_15_gram20 : Tree 12 := .split 12 0x2130b5733270b7a8b3a873a8a87373a8a87373a8a0727320 4 7 (-134216810307455) box27121_15_gram21 box27121_15_gram32
private theorem box27121_15_gram20_checked : box27121_15_gram20.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27121_15_gram20_run box27121_15_gram20_left_eq box27121_15_gram20_right_eq box27121_15_gram21_checked box27121_15_gram32_checked

def box27121_15_gram0 : Tree 12 := .split 12 0xb7a2a2b774959275a9b4b164a06454a3b043a04384919041 0 7 (119787614801520) box27121_15_gram1 box27121_15_gram20
private theorem box27121_15_gram0_checked : box27121_15_gram0.checkToFrom row27121Orientation.signs (fun _ => false) box27121_15_start = true :=
  Tree.checkToFrom_split_eq box27121_15_gram0_run box27121_15_gram0_left_eq box27121_15_gram0_right_eq box27121_15_gram1_checked box27121_15_gram20_checked

def box27121_15 : CoherenceTree 12 := .box box27121_15_gram0

theorem box27121_15_checked : box27121_15.withAngles row27121Pattern row27121Orientation.signs row27121Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27121Pattern) (s := row27121Orientation.signs) (cuts := row27121Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27121_15_gram0)
    box27121_15_start_eq box27121_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
