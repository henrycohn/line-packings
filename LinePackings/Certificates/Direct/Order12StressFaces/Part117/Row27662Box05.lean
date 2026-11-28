module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27662 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27662_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27662Pattern row27662Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27662_5_start : Option (Grid 12) := box27662_5_startRows.map Grid.ofRows
private theorem box27662_5_start_eq : (some (angleStart row27662Pattern row27662Cuts (205635062673177, 206004498580110))) = box27662_5_start := by decide +kernel

private def box27662_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_5_start.bind (run row27662Orientation.signs 7 0x92b7b27697b4547376b2a1524390))).map Grid.toRows)
private def box27662_5_gram0_run0 : Option (Grid 12) := box27662_5_gram0_run0Rows.map Grid.ofRows
private theorem box27662_5_gram0_run0_eq : (box27662_5_start.bind (run row27662Orientation.signs 7 0x92b7b27697b4547376b2a1524390)) = box27662_5_gram0_run0 := by decide +kernel

private theorem box27662_5_gram0_run : box27662_5_start.bind (run row27662Orientation.signs 7 0x92b7b27697b4547376b2a1524390) = box27662_5_gram0_run0 :=
  box27662_5_gram0_run0_eq

private def box27662_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_5_gram0_run0 0 0 1 7 (-112494026408898) false).map Grid.toRows)
private def box27662_5_gram0_left : Option (Grid 12) := box27662_5_gram0_leftRows.map Grid.ofRows
private theorem box27662_5_gram0_left_eq : splitChild? row27662Orientation.signs box27662_5_gram0_run0 0 0 1 7 (-112494026408898) false = box27662_5_gram0_left := by decide +kernel

private def box27662_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_5_gram0_run0 0 0 1 7 (-112494026408898) true).map Grid.toRows)
private def box27662_5_gram0_right : Option (Grid 12) := box27662_5_gram0_rightRows.map Grid.ofRows
private theorem box27662_5_gram0_right_eq : splitChild? row27662Orientation.signs box27662_5_gram0_run0 0 0 1 7 (-112494026408898) true = box27662_5_gram0_right := by decide +kernel

private def box27662_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_5_gram0_left.bind (run row27662Orientation.signs 32 0xb1939143b1a2b35243a1a481a281a471a751a23121303210b5a832a8b2a671a585a2ba82a152a451a23121303210a17521a3a28332a1321021b7a287b18771a5a1759174a7818271))).map Grid.toRows)
private def box27662_5_gram1_run0 : Option (Grid 12) := box27662_5_gram1_run0Rows.map Grid.ofRows
private theorem box27662_5_gram1_run0_eq : (box27662_5_gram0_left.bind (run row27662Orientation.signs 32 0xb1939143b1a2b35243a1a481a281a471a751a23121303210b5a832a8b2a671a585a2ba82a152a451a23121303210a17521a3a28332a1321021b7a287b18771a5a1759174a7818271)) = box27662_5_gram1_run0 := by decide +kernel

private def box27662_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_5_gram1_run0.bind (run row27662Orientation.signs 4 0xb1939143b1a2b352))).map Grid.toRows)
private def box27662_5_gram1_run32 : Option (Grid 12) := box27662_5_gram1_run32Rows.map Grid.ofRows
private theorem box27662_5_gram1_run32_eq : (box27662_5_gram1_run0.bind (run row27662Orientation.signs 4 0xb1939143b1a2b352)) = box27662_5_gram1_run32 := by decide +kernel

private theorem box27662_5_gram1_run : box27662_5_gram0_left.bind (run row27662Orientation.signs 36 0xb1939143b1a2b35243a1a481a281a471a751a23121303210b5a832a8b2a671a585a2ba82a152a451a23121303210a17521a3a28332a1321021b7a287b18771a5a1759174a7818271) = box27662_5_gram1_run32 :=
  run_from_eq row27662Orientation.signs 32 4 0xb1939143b1a2b35243a1a481a281a471a751a23121303210b5a832a8b2a671a585a2ba82a152a451a23121303210a17521a3a28332a1321021b7a287b18771a5a1759174a7818271 box27662_5_gram1_run0_eq (box27662_5_gram1_run32_eq)

def box27662_5_gram1 : Tree 12 := .close 36 0xb1939143b1a2b35243a1a481a281a471a751a23121303210b5a832a8b2a671a585a2ba82a152a451a23121303210a17521a3a28332a1321021b7a287b18771a5a1759174a7818271
private theorem box27662_5_gram1_checked : box27662_5_gram1.checkToFrom row27662Orientation.signs (fun _ => false) box27662_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box27662_5_gram1_run (by decide +kernel)

private def box27662_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_5_gram0_right.bind (run row27662Orientation.signs 1 0x9574))).map Grid.toRows)
private def box27662_5_gram2_run0 : Option (Grid 12) := box27662_5_gram2_run0Rows.map Grid.ofRows
private theorem box27662_5_gram2_run0_eq : (box27662_5_gram0_right.bind (run row27662Orientation.signs 1 0x9574)) = box27662_5_gram2_run0 := by decide +kernel

private theorem box27662_5_gram2_run : box27662_5_gram0_right.bind (run row27662Orientation.signs 1 0x9574) = box27662_5_gram2_run0 :=
  box27662_5_gram2_run0_eq

private def box27662_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_5_gram2_run0 0 0 3 7 (114756288986714) false).map Grid.toRows)
private def box27662_5_gram2_left : Option (Grid 12) := box27662_5_gram2_leftRows.map Grid.ofRows
private theorem box27662_5_gram2_left_eq : splitChild? row27662Orientation.signs box27662_5_gram2_run0 0 0 3 7 (114756288986714) false = box27662_5_gram2_left := by decide +kernel

private def box27662_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_5_gram2_run0 0 0 3 7 (114756288986714) true).map Grid.toRows)
private def box27662_5_gram2_right : Option (Grid 12) := box27662_5_gram2_rightRows.map Grid.ofRows
private theorem box27662_5_gram2_right_eq : splitChild? row27662Orientation.signs box27662_5_gram2_run0 0 0 3 7 (114756288986714) true = box27662_5_gram2_right := by decide +kernel

private theorem box27662_5_gram3_run : box27662_5_gram2_left.bind (run row27662Orientation.signs 0 0x0) = box27662_5_gram2_left :=
  run_from_zero row27662Orientation.signs 0 box27662_5_gram2_left

private def box27662_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_5_gram2_left 0 0 1 7 (-65738790323292) false).map Grid.toRows)
private def box27662_5_gram3_left : Option (Grid 12) := box27662_5_gram3_leftRows.map Grid.ofRows
private theorem box27662_5_gram3_left_eq : splitChild? row27662Orientation.signs box27662_5_gram2_left 0 0 1 7 (-65738790323292) false = box27662_5_gram3_left := by decide +kernel

private def box27662_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_5_gram2_left 0 0 1 7 (-65738790323292) true).map Grid.toRows)
private def box27662_5_gram3_right : Option (Grid 12) := box27662_5_gram3_rightRows.map Grid.ofRows
private theorem box27662_5_gram3_right_eq : splitChild? row27662Orientation.signs box27662_5_gram2_left 0 0 1 7 (-65738790323292) true = box27662_5_gram3_right := by decide +kernel

private theorem box27662_5_gram4_run : box27662_5_gram3_left.bind (run row27662Orientation.signs 0 0x0) = box27662_5_gram3_left :=
  run_from_zero row27662Orientation.signs 0 box27662_5_gram3_left

private def box27662_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_5_gram3_left 0 0 3 7 (69132184190016) false).map Grid.toRows)
private def box27662_5_gram4_left : Option (Grid 12) := box27662_5_gram4_leftRows.map Grid.ofRows
private theorem box27662_5_gram4_left_eq : splitChild? row27662Orientation.signs box27662_5_gram3_left 0 0 3 7 (69132184190016) false = box27662_5_gram4_left := by decide +kernel

private def box27662_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_5_gram3_left 0 0 3 7 (69132184190016) true).map Grid.toRows)
private def box27662_5_gram4_right : Option (Grid 12) := box27662_5_gram4_rightRows.map Grid.ofRows
private theorem box27662_5_gram4_right_eq : splitChild? row27662Orientation.signs box27662_5_gram3_left 0 0 3 7 (69132184190016) true = box27662_5_gram4_right := by decide +kernel

private def box27662_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_5_gram4_left.bind (run row27662Orientation.signs 5 0xa73173a8a175a783a753))).map Grid.toRows)
private def box27662_5_gram5_run0 : Option (Grid 12) := box27662_5_gram5_run0Rows.map Grid.ofRows
private theorem box27662_5_gram5_run0_eq : (box27662_5_gram4_left.bind (run row27662Orientation.signs 5 0xa73173a8a175a783a753)) = box27662_5_gram5_run0 := by decide +kernel

private theorem box27662_5_gram5_run : box27662_5_gram4_left.bind (run row27662Orientation.signs 5 0xa73173a8a175a783a753) = box27662_5_gram5_run0 :=
  box27662_5_gram5_run0_eq

def box27662_5_gram5 : Tree 12 := .close 5 0xa73173a8a175a783a753
private theorem box27662_5_gram5_checked : box27662_5_gram5.checkToFrom row27662Orientation.signs (fun _ => false) box27662_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box27662_5_gram5_run (by decide +kernel)

private def box27662_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_5_gram4_right.bind (run row27662Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27662_5_gram6_run0 : Option (Grid 12) := box27662_5_gram6_run0Rows.map Grid.ofRows
private theorem box27662_5_gram6_run0_eq : (box27662_5_gram4_right.bind (run row27662Orientation.signs 1 0xb387)) = box27662_5_gram6_run0 := by decide +kernel

private theorem box27662_5_gram6_run : box27662_5_gram4_right.bind (run row27662Orientation.signs 1 0xb387) = box27662_5_gram6_run0 :=
  box27662_5_gram6_run0_eq

private def box27662_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_5_gram6_run0 0 0 1 7 (-89116408366095) false).map Grid.toRows)
private def box27662_5_gram6_left : Option (Grid 12) := box27662_5_gram6_leftRows.map Grid.ofRows
private theorem box27662_5_gram6_left_eq : splitChild? row27662Orientation.signs box27662_5_gram6_run0 0 0 1 7 (-89116408366095) false = box27662_5_gram6_left := by decide +kernel

private def box27662_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_5_gram6_run0 0 0 1 7 (-89116408366095) true).map Grid.toRows)
private def box27662_5_gram6_right : Option (Grid 12) := box27662_5_gram6_rightRows.map Grid.ofRows
private theorem box27662_5_gram6_right_eq : splitChild? row27662Orientation.signs box27662_5_gram6_run0 0 0 1 7 (-89116408366095) true = box27662_5_gram6_right := by decide +kernel

private def box27662_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_5_gram6_left.bind (run row27662Orientation.signs 16 0x50219540213032105021213032102130b187b193b08391738073547132717031))).map Grid.toRows)
private def box27662_5_gram7_run0 : Option (Grid 12) := box27662_5_gram7_run0Rows.map Grid.ofRows
private theorem box27662_5_gram7_run0_eq : (box27662_5_gram6_left.bind (run row27662Orientation.signs 16 0x50219540213032105021213032102130b187b193b08391738073547132717031)) = box27662_5_gram7_run0 := by decide +kernel

private theorem box27662_5_gram7_run : box27662_5_gram6_left.bind (run row27662Orientation.signs 16 0x50219540213032105021213032102130b187b193b08391738073547132717031) = box27662_5_gram7_run0 :=
  box27662_5_gram7_run0_eq

private def box27662_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_5_gram7_run0 0 0 3 7 (91944236588365) false).map Grid.toRows)
private def box27662_5_gram7_left : Option (Grid 12) := box27662_5_gram7_leftRows.map Grid.ofRows
private theorem box27662_5_gram7_left_eq : splitChild? row27662Orientation.signs box27662_5_gram7_run0 0 0 3 7 (91944236588365) false = box27662_5_gram7_left := by decide +kernel

private def box27662_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_5_gram7_run0 0 0 3 7 (91944236588365) true).map Grid.toRows)
private def box27662_5_gram7_right : Option (Grid 12) := box27662_5_gram7_rightRows.map Grid.ofRows
private theorem box27662_5_gram7_right_eq : splitChild? row27662Orientation.signs box27662_5_gram7_run0 0 0 3 7 (91944236588365) true = box27662_5_gram7_right := by decide +kernel

private def box27662_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_5_gram7_left.bind (run row27662Orientation.signs 32 0xb741b490b7a8ba75b094b593b193b081b471b541b03140314350954043b9b5a8b4a8b1a885a7b3a7b1a7b497a475a175a783ba73957380735073a75397537031))).map Grid.toRows)
private def box27662_5_gram8_run0 : Option (Grid 12) := box27662_5_gram8_run0Rows.map Grid.ofRows
private theorem box27662_5_gram8_run0_eq : (box27662_5_gram7_left.bind (run row27662Orientation.signs 32 0xb741b490b7a8ba75b094b593b193b081b471b541b03140314350954043b9b5a8b4a8b1a885a7b3a7b1a7b497a475a175a783ba73957380735073a75397537031)) = box27662_5_gram8_run0 := by decide +kernel

private theorem box27662_5_gram8_run : box27662_5_gram7_left.bind (run row27662Orientation.signs 32 0xb741b490b7a8ba75b094b593b193b081b471b541b03140314350954043b9b5a8b4a8b1a885a7b3a7b1a7b497a475a175a783ba73957380735073a75397537031) = box27662_5_gram8_run0 :=
  box27662_5_gram8_run0_eq

def box27662_5_gram8 : Tree 12 := .close 32 0xb741b490b7a8ba75b094b593b193b081b471b541b03140314350954043b9b5a8b4a8b1a885a7b3a7b1a7b497a475a175a783ba73957380735073a75397537031
private theorem box27662_5_gram8_checked : box27662_5_gram8.checkToFrom row27662Orientation.signs (fun _ => false) box27662_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box27662_5_gram8_run (by decide +kernel)

private def box27662_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_5_gram7_right.bind (run row27662Orientation.signs 16 0x52b9b5a8b2a6ba73a753a2539253853252715321213032109573827321733271))).map Grid.toRows)
private def box27662_5_gram9_run0 : Option (Grid 12) := box27662_5_gram9_run0Rows.map Grid.ofRows
private theorem box27662_5_gram9_run0_eq : (box27662_5_gram7_right.bind (run row27662Orientation.signs 16 0x52b9b5a8b2a6ba73a753a2539253853252715321213032109573827321733271)) = box27662_5_gram9_run0 := by decide +kernel

private theorem box27662_5_gram9_run : box27662_5_gram7_right.bind (run row27662Orientation.signs 16 0x52b9b5a8b2a6ba73a753a2539253853252715321213032109573827321733271) = box27662_5_gram9_run0 :=
  box27662_5_gram9_run0_eq

def box27662_5_gram9 : Tree 12 := .close 16 0x52b9b5a8b2a6ba73a753a2539253853252715321213032109573827321733271
private theorem box27662_5_gram9_checked : box27662_5_gram9.checkToFrom row27662Orientation.signs (fun _ => false) box27662_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box27662_5_gram9_run (by decide +kernel)

def box27662_5_gram7 : Tree 12 := .split 16 0x50219540213032105021213032102130b187b193b08391738073547132717031 3 7 (91944236588365) box27662_5_gram8 box27662_5_gram9
private theorem box27662_5_gram7_checked : box27662_5_gram7.checkToFrom row27662Orientation.signs (fun _ => false) box27662_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box27662_5_gram7_run box27662_5_gram7_left_eq box27662_5_gram7_right_eq box27662_5_gram8_checked box27662_5_gram9_checked

private def box27662_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_5_gram6_right.bind (run row27662Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27662_5_gram10_run0 : Option (Grid 12) := box27662_5_gram10_run0Rows.map Grid.ofRows
private theorem box27662_5_gram10_run0_eq : (box27662_5_gram6_right.bind (run row27662Orientation.signs 2 0x85415471)) = box27662_5_gram10_run0 := by decide +kernel

private theorem box27662_5_gram10_run : box27662_5_gram6_right.bind (run row27662Orientation.signs 2 0x85415471) = box27662_5_gram10_run0 :=
  box27662_5_gram10_run0_eq

private def box27662_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_5_gram10_run0 0 0 3 7 (91944236588365) false).map Grid.toRows)
private def box27662_5_gram10_left : Option (Grid 12) := box27662_5_gram10_leftRows.map Grid.ofRows
private theorem box27662_5_gram10_left_eq : splitChild? row27662Orientation.signs box27662_5_gram10_run0 0 0 3 7 (91944236588365) false = box27662_5_gram10_left := by decide +kernel

private def box27662_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_5_gram10_run0 0 0 3 7 (91944236588365) true).map Grid.toRows)
private def box27662_5_gram10_right : Option (Grid 12) := box27662_5_gram10_rightRows.map Grid.ofRows
private theorem box27662_5_gram10_right_eq : splitChild? row27662Orientation.signs box27662_5_gram10_run0 0 0 3 7 (91944236588365) true = box27662_5_gram10_right := by decide +kernel

private def box27662_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_5_gram10_left.bind (run row27662Orientation.signs 13 0x80434371403143b9b4a8b3a7a475a783ba738073a75353717031))).map Grid.toRows)
private def box27662_5_gram11_run0 : Option (Grid 12) := box27662_5_gram11_run0Rows.map Grid.ofRows
private theorem box27662_5_gram11_run0_eq : (box27662_5_gram10_left.bind (run row27662Orientation.signs 13 0x80434371403143b9b4a8b3a7a475a783ba738073a75353717031)) = box27662_5_gram11_run0 := by decide +kernel

private theorem box27662_5_gram11_run : box27662_5_gram10_left.bind (run row27662Orientation.signs 13 0x80434371403143b9b4a8b3a7a475a783ba738073a75353717031) = box27662_5_gram11_run0 :=
  box27662_5_gram11_run0_eq

def box27662_5_gram11 : Tree 12 := .close 13 0x80434371403143b9b4a8b3a7a475a783ba738073a75353717031
private theorem box27662_5_gram11_checked : box27662_5_gram11.checkToFrom row27662Orientation.signs (fun _ => false) box27662_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box27662_5_gram11_run (by decide +kernel)

private def box27662_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_5_gram10_right.bind (run row27662Orientation.signs 8 0x32105021213032102130321095733271))).map Grid.toRows)
private def box27662_5_gram12_run0 : Option (Grid 12) := box27662_5_gram12_run0Rows.map Grid.ofRows
private theorem box27662_5_gram12_run0_eq : (box27662_5_gram10_right.bind (run row27662Orientation.signs 8 0x32105021213032102130321095733271)) = box27662_5_gram12_run0 := by decide +kernel

private theorem box27662_5_gram12_run : box27662_5_gram10_right.bind (run row27662Orientation.signs 8 0x32105021213032102130321095733271) = box27662_5_gram12_run0 :=
  box27662_5_gram12_run0_eq

private def box27662_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_5_gram12_run0 0 0 1 7 (-77427599344694) false).map Grid.toRows)
private def box27662_5_gram12_left : Option (Grid 12) := box27662_5_gram12_leftRows.map Grid.ofRows
private theorem box27662_5_gram12_left_eq : splitChild? row27662Orientation.signs box27662_5_gram12_run0 0 0 1 7 (-77427599344694) false = box27662_5_gram12_left := by decide +kernel

private def box27662_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_5_gram12_run0 0 0 1 7 (-77427599344694) true).map Grid.toRows)
private def box27662_5_gram12_right : Option (Grid 12) := box27662_5_gram12_rightRows.map Grid.ofRows
private theorem box27662_5_gram12_right_eq : splitChild? row27662Orientation.signs box27662_5_gram12_run0 0 0 1 7 (-77427599344694) true = box27662_5_gram12_right := by decide +kernel

private def box27662_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_5_gram12_left.bind (run row27662Orientation.signs 32 0xb39595a3b593a953b352a9715321954021303210a9b8b5a8a175a984ba73a753a4535271405197415321502198402130a47591738073504385715471437132717031))).map Grid.toRows)
private def box27662_5_gram13_run0 : Option (Grid 12) := box27662_5_gram13_run0Rows.map Grid.ofRows
private theorem box27662_5_gram13_run0_eq : (box27662_5_gram12_left.bind (run row27662Orientation.signs 32 0xb39595a3b593a953b352a9715321954021303210a9b8b5a8a175a984ba73a753a4535271405197415321502198402130a47591738073504385715471437132717031)) = box27662_5_gram13_run0 := by decide +kernel

private def box27662_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_5_gram13_run0.bind (run row27662Orientation.signs 1 0xb395))).map Grid.toRows)
private def box27662_5_gram13_run32 : Option (Grid 12) := box27662_5_gram13_run32Rows.map Grid.ofRows
private theorem box27662_5_gram13_run32_eq : (box27662_5_gram13_run0.bind (run row27662Orientation.signs 1 0xb395)) = box27662_5_gram13_run32 := by decide +kernel

private theorem box27662_5_gram13_run : box27662_5_gram12_left.bind (run row27662Orientation.signs 33 0xb39595a3b593a953b352a9715321954021303210a9b8b5a8a175a984ba73a753a4535271405197415321502198402130a47591738073504385715471437132717031) = box27662_5_gram13_run32 :=
  run_from_eq row27662Orientation.signs 32 1 0xb39595a3b593a953b352a9715321954021303210a9b8b5a8a175a984ba73a753a4535271405197415321502198402130a47591738073504385715471437132717031 box27662_5_gram13_run0_eq (box27662_5_gram13_run32_eq)

def box27662_5_gram13 : Tree 12 := .close 33 0xb39595a3b593a953b352a9715321954021303210a9b8b5a8a175a984ba73a753a4535271405197415321502198402130a47591738073504385715471437132717031
private theorem box27662_5_gram13_checked : box27662_5_gram13.checkToFrom row27662Orientation.signs (fun _ => false) box27662_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box27662_5_gram13_run (by decide +kernel)

private def box27662_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_5_gram12_right.bind (run row27662Orientation.signs 25 0xb395b394b493b371954143b9b5a8b475b175b593b19391438571954043b9b5a8b4a8b3a7a475ba738173a753857154715371))).map Grid.toRows)
private def box27662_5_gram14_run0 : Option (Grid 12) := box27662_5_gram14_run0Rows.map Grid.ofRows
private theorem box27662_5_gram14_run0_eq : (box27662_5_gram12_right.bind (run row27662Orientation.signs 25 0xb395b394b493b371954143b9b5a8b475b175b593b19391438571954043b9b5a8b4a8b3a7a475ba738173a753857154715371)) = box27662_5_gram14_run0 := by decide +kernel

private theorem box27662_5_gram14_run : box27662_5_gram12_right.bind (run row27662Orientation.signs 25 0xb395b394b493b371954143b9b5a8b475b175b593b19391438571954043b9b5a8b4a8b3a7a475ba738173a753857154715371) = box27662_5_gram14_run0 :=
  box27662_5_gram14_run0_eq

def box27662_5_gram14 : Tree 12 := .close 25 0xb395b394b493b371954143b9b5a8b475b175b593b19391438571954043b9b5a8b4a8b3a7a475ba738173a753857154715371
private theorem box27662_5_gram14_checked : box27662_5_gram14.checkToFrom row27662Orientation.signs (fun _ => false) box27662_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box27662_5_gram14_run (by decide +kernel)

def box27662_5_gram12 : Tree 12 := .split 8 0x32105021213032102130321095733271 1 7 (-77427599344694) box27662_5_gram13 box27662_5_gram14
private theorem box27662_5_gram12_checked : box27662_5_gram12.checkToFrom row27662Orientation.signs (fun _ => false) box27662_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box27662_5_gram12_run box27662_5_gram12_left_eq box27662_5_gram12_right_eq box27662_5_gram13_checked box27662_5_gram14_checked

def box27662_5_gram10 : Tree 12 := .split 2 0x85415471 3 7 (91944236588365) box27662_5_gram11 box27662_5_gram12
private theorem box27662_5_gram10_checked : box27662_5_gram10.checkToFrom row27662Orientation.signs (fun _ => false) box27662_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box27662_5_gram10_run box27662_5_gram10_left_eq box27662_5_gram10_right_eq box27662_5_gram11_checked box27662_5_gram12_checked

def box27662_5_gram6 : Tree 12 := .split 1 0xb387 1 7 (-89116408366095) box27662_5_gram7 box27662_5_gram10
private theorem box27662_5_gram6_checked : box27662_5_gram6.checkToFrom row27662Orientation.signs (fun _ => false) box27662_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box27662_5_gram6_run box27662_5_gram6_left_eq box27662_5_gram6_right_eq box27662_5_gram7_checked box27662_5_gram10_checked

def box27662_5_gram4 : Tree 12 := .split 0 0x0 3 7 (69132184190016) box27662_5_gram5 box27662_5_gram6
private theorem box27662_5_gram4_checked : box27662_5_gram4.checkToFrom row27662Orientation.signs (fun _ => false) box27662_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box27662_5_gram4_run box27662_5_gram4_left_eq box27662_5_gram4_right_eq box27662_5_gram5_checked box27662_5_gram6_checked

private def box27662_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_5_gram3_right.bind (run row27662Orientation.signs 10 0x7154547171545471715454717154547171545471))).map Grid.toRows)
private def box27662_5_gram15_run0 : Option (Grid 12) := box27662_5_gram15_run0Rows.map Grid.ofRows
private theorem box27662_5_gram15_run0_eq : (box27662_5_gram3_right.bind (run row27662Orientation.signs 10 0x7154547171545471715454717154547171545471)) = box27662_5_gram15_run0 := by decide +kernel

private theorem box27662_5_gram15_run : box27662_5_gram3_right.bind (run row27662Orientation.signs 10 0x7154547171545471715454717154547171545471) = box27662_5_gram15_run0 :=
  box27662_5_gram15_run0_eq

private def box27662_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_5_gram15_run0 0 0 3 7 (70218138456671) false).map Grid.toRows)
private def box27662_5_gram15_left : Option (Grid 12) := box27662_5_gram15_leftRows.map Grid.ofRows
private theorem box27662_5_gram15_left_eq : splitChild? row27662Orientation.signs box27662_5_gram15_run0 0 0 3 7 (70218138456671) false = box27662_5_gram15_left := by decide +kernel

private def box27662_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_5_gram15_run0 0 0 3 7 (70218138456671) true).map Grid.toRows)
private def box27662_5_gram15_right : Option (Grid 12) := box27662_5_gram15_rightRows.map Grid.ofRows
private theorem box27662_5_gram15_right_eq : splitChild? row27662Orientation.signs box27662_5_gram15_run0 0 0 3 7 (70218138456671) true = box27662_5_gram15_right := by decide +kernel

private def box27662_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_5_gram15_left.bind (run row27662Orientation.signs 5 0xa38773a5a783a7535371))).map Grid.toRows)
private def box27662_5_gram16_run0 : Option (Grid 12) := box27662_5_gram16_run0Rows.map Grid.ofRows
private theorem box27662_5_gram16_run0_eq : (box27662_5_gram15_left.bind (run row27662Orientation.signs 5 0xa38773a5a783a7535371)) = box27662_5_gram16_run0 := by decide +kernel

private theorem box27662_5_gram16_run : box27662_5_gram15_left.bind (run row27662Orientation.signs 5 0xa38773a5a783a7535371) = box27662_5_gram16_run0 :=
  box27662_5_gram16_run0_eq

def box27662_5_gram16 : Tree 12 := .close 5 0xa38773a5a783a7535371
private theorem box27662_5_gram16_checked : box27662_5_gram16.checkToFrom row27662Orientation.signs (fun _ => false) box27662_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box27662_5_gram16_run (by decide +kernel)

private def box27662_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_5_gram15_right.bind (run row27662Orientation.signs 10 0x4371734143b9b4a8b3a7a475a783ba73a7535371))).map Grid.toRows)
private def box27662_5_gram17_run0 : Option (Grid 12) := box27662_5_gram17_run0Rows.map Grid.ofRows
private theorem box27662_5_gram17_run0_eq : (box27662_5_gram15_right.bind (run row27662Orientation.signs 10 0x4371734143b9b4a8b3a7a475a783ba73a7535371)) = box27662_5_gram17_run0 := by decide +kernel

private theorem box27662_5_gram17_run : box27662_5_gram15_right.bind (run row27662Orientation.signs 10 0x4371734143b9b4a8b3a7a475a783ba73a7535371) = box27662_5_gram17_run0 :=
  box27662_5_gram17_run0_eq

def box27662_5_gram17 : Tree 12 := .close 10 0x4371734143b9b4a8b3a7a475a783ba73a7535371
private theorem box27662_5_gram17_checked : box27662_5_gram17.checkToFrom row27662Orientation.signs (fun _ => false) box27662_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box27662_5_gram17_run (by decide +kernel)

def box27662_5_gram15 : Tree 12 := .split 10 0x7154547171545471715454717154547171545471 3 7 (70218138456671) box27662_5_gram16 box27662_5_gram17
private theorem box27662_5_gram15_checked : box27662_5_gram15.checkToFrom row27662Orientation.signs (fun _ => false) box27662_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box27662_5_gram15_run box27662_5_gram15_left_eq box27662_5_gram15_right_eq box27662_5_gram16_checked box27662_5_gram17_checked

def box27662_5_gram3 : Tree 12 := .split 0 0x0 1 7 (-65738790323292) box27662_5_gram4 box27662_5_gram15
private theorem box27662_5_gram3_checked : box27662_5_gram3.checkToFrom row27662Orientation.signs (fun _ => false) box27662_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box27662_5_gram3_run box27662_5_gram3_left_eq box27662_5_gram3_right_eq box27662_5_gram4_checked box27662_5_gram15_checked

private def box27662_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_5_gram2_right.bind (run row27662Orientation.signs 15 0xb5743210b4977395975395402130321050212130b397327595735473a753))).map Grid.toRows)
private def box27662_5_gram18_run0 : Option (Grid 12) := box27662_5_gram18_run0Rows.map Grid.ofRows
private theorem box27662_5_gram18_run0_eq : (box27662_5_gram2_right.bind (run row27662Orientation.signs 15 0xb5743210b4977395975395402130321050212130b397327595735473a753)) = box27662_5_gram18_run0 := by decide +kernel

private theorem box27662_5_gram18_run : box27662_5_gram2_right.bind (run row27662Orientation.signs 15 0xb5743210b4977395975395402130321050212130b397327595735473a753) = box27662_5_gram18_run0 :=
  box27662_5_gram18_run0_eq

private def box27662_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_5_gram18_run0 0 0 1 7 (-65738790323292) false).map Grid.toRows)
private def box27662_5_gram18_left : Option (Grid 12) := box27662_5_gram18_leftRows.map Grid.ofRows
private theorem box27662_5_gram18_left_eq : splitChild? row27662Orientation.signs box27662_5_gram18_run0 0 0 1 7 (-65738790323292) false = box27662_5_gram18_left := by decide +kernel

private def box27662_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_5_gram18_run0 0 0 1 7 (-65738790323292) true).map Grid.toRows)
private def box27662_5_gram18_right : Option (Grid 12) := box27662_5_gram18_rightRows.map Grid.ofRows
private theorem box27662_5_gram18_right_eq : splitChild? row27662Orientation.signs box27662_5_gram18_run0 0 0 1 7 (-65738790323292) true = box27662_5_gram18_right := by decide +kernel

private def box27662_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_5_gram18_left.bind (run row27662Orientation.signs 27 0x21b8b197b2a6ba75b1758273a7539753a2537321532121303210b5a8b597b59397539541ba2185212130a175b19382739173a2533271))).map Grid.toRows)
private def box27662_5_gram19_run0 : Option (Grid 12) := box27662_5_gram19_run0Rows.map Grid.ofRows
private theorem box27662_5_gram19_run0_eq : (box27662_5_gram18_left.bind (run row27662Orientation.signs 27 0x21b8b197b2a6ba75b1758273a7539753a2537321532121303210b5a8b597b59397539541ba2185212130a175b19382739173a2533271)) = box27662_5_gram19_run0 := by decide +kernel

private theorem box27662_5_gram19_run : box27662_5_gram18_left.bind (run row27662Orientation.signs 27 0x21b8b197b2a6ba75b1758273a7539753a2537321532121303210b5a8b597b59397539541ba2185212130a175b19382739173a2533271) = box27662_5_gram19_run0 :=
  box27662_5_gram19_run0_eq

def box27662_5_gram19 : Tree 12 := .close 27 0x21b8b197b2a6ba75b1758273a7539753a2537321532121303210b5a8b597b59397539541ba2185212130a175b19382739173a2533271
private theorem box27662_5_gram19_checked : box27662_5_gram19.checkToFrom row27662Orientation.signs (fun _ => false) box27662_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box27662_5_gram19_run (by decide +kernel)

private def box27662_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_5_gram18_right.bind (run row27662Orientation.signs 32 0xb2a6b295ba75b5939283a2539253b352b27182715271327153219840954021303210b5a8b27671548043504376b2ba718571547143713271405150212130b197b187a1757154b1939173975350435471437132718541954071545471))).map Grid.toRows)
private def box27662_5_gram20_run0 : Option (Grid 12) := box27662_5_gram20_run0Rows.map Grid.ofRows
private theorem box27662_5_gram20_run0_eq : (box27662_5_gram18_right.bind (run row27662Orientation.signs 32 0xb2a6b295ba75b5939283a2539253b352b27182715271327153219840954021303210b5a8b27671548043504376b2ba718571547143713271405150212130b197b187a1757154b1939173975350435471437132718541954071545471)) = box27662_5_gram20_run0 := by decide +kernel

private def box27662_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_5_gram20_run0.bind (run row27662Orientation.signs 14 0xb2a6b295ba75b5939283a2539253b352b27182715271327153219840))).map Grid.toRows)
private def box27662_5_gram20_run32 : Option (Grid 12) := box27662_5_gram20_run32Rows.map Grid.ofRows
private theorem box27662_5_gram20_run32_eq : (box27662_5_gram20_run0.bind (run row27662Orientation.signs 14 0xb2a6b295ba75b5939283a2539253b352b27182715271327153219840)) = box27662_5_gram20_run32 := by decide +kernel

private theorem box27662_5_gram20_run : box27662_5_gram18_right.bind (run row27662Orientation.signs 46 0xb2a6b295ba75b5939283a2539253b352b27182715271327153219840954021303210b5a8b27671548043504376b2ba718571547143713271405150212130b197b187a1757154b1939173975350435471437132718541954071545471) = box27662_5_gram20_run32 :=
  run_from_eq row27662Orientation.signs 32 14 0xb2a6b295ba75b5939283a2539253b352b27182715271327153219840954021303210b5a8b27671548043504376b2ba718571547143713271405150212130b197b187a1757154b1939173975350435471437132718541954071545471 box27662_5_gram20_run0_eq (box27662_5_gram20_run32_eq)

def box27662_5_gram20 : Tree 12 := .close 46 0xb2a6b295ba75b5939283a2539253b352b27182715271327153219840954021303210b5a8b27671548043504376b2ba718571547143713271405150212130b197b187a1757154b1939173975350435471437132718541954071545471
private theorem box27662_5_gram20_checked : box27662_5_gram20.checkToFrom row27662Orientation.signs (fun _ => false) box27662_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box27662_5_gram20_run (by decide +kernel)

def box27662_5_gram18 : Tree 12 := .split 15 0xb5743210b4977395975395402130321050212130b397327595735473a753 1 7 (-65738790323292) box27662_5_gram19 box27662_5_gram20
private theorem box27662_5_gram18_checked : box27662_5_gram18.checkToFrom row27662Orientation.signs (fun _ => false) box27662_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27662_5_gram18_run box27662_5_gram18_left_eq box27662_5_gram18_right_eq box27662_5_gram19_checked box27662_5_gram20_checked

def box27662_5_gram2 : Tree 12 := .split 1 0x9574 3 7 (114756288986714) box27662_5_gram3 box27662_5_gram18
private theorem box27662_5_gram2_checked : box27662_5_gram2.checkToFrom row27662Orientation.signs (fun _ => false) box27662_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27662_5_gram2_run box27662_5_gram2_left_eq box27662_5_gram2_right_eq box27662_5_gram3_checked box27662_5_gram18_checked

def box27662_5_gram0 : Tree 12 := .split 7 0x92b7b27697b4547376b2a1524390 1 7 (-112494026408898) box27662_5_gram1 box27662_5_gram2
private theorem box27662_5_gram0_checked : box27662_5_gram0.checkToFrom row27662Orientation.signs (fun _ => false) box27662_5_start = true :=
  Tree.checkToFrom_split_eq box27662_5_gram0_run box27662_5_gram0_left_eq box27662_5_gram0_right_eq box27662_5_gram1_checked box27662_5_gram2_checked

def box27662_5 : CoherenceTree 12 := .box box27662_5_gram0

theorem box27662_5_checked : box27662_5.withAngles row27662Pattern row27662Orientation.signs row27662Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27662Pattern) (s := row27662Orientation.signs) (cuts := row27662Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27662_5_gram0)
    box27662_5_start_eq box27662_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
