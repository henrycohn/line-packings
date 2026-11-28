module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27662 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27662_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27662Pattern row27662Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27662_6_start : Option (Grid 12) := box27662_6_startRows.map Grid.ofRows
private theorem box27662_6_start_eq : (some (angleStart row27662Pattern row27662Cuts (206004498580110, 206373934487043))) = box27662_6_start := by decide +kernel

private def box27662_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_6_start.bind (run row27662Orientation.signs 7 0x92b7b27697b4a152a05250214390))).map Grid.toRows)
private def box27662_6_gram0_run0 : Option (Grid 12) := box27662_6_gram0_run0Rows.map Grid.ofRows
private theorem box27662_6_gram0_run0_eq : (box27662_6_start.bind (run row27662Orientation.signs 7 0x92b7b27697b4a152a05250214390)) = box27662_6_gram0_run0 := by decide +kernel

private theorem box27662_6_gram0_run : box27662_6_start.bind (run row27662Orientation.signs 7 0x92b7b27697b4a152a05250214390) = box27662_6_gram0_run0 :=
  box27662_6_gram0_run0_eq

private def box27662_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_6_gram0_run0 0 0 1 7 (-113219021286511) false).map Grid.toRows)
private def box27662_6_gram0_left : Option (Grid 12) := box27662_6_gram0_leftRows.map Grid.ofRows
private theorem box27662_6_gram0_left_eq : splitChild? row27662Orientation.signs box27662_6_gram0_run0 0 0 1 7 (-113219021286511) false = box27662_6_gram0_left := by decide +kernel

private def box27662_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_6_gram0_run0 0 0 1 7 (-113219021286511) true).map Grid.toRows)
private def box27662_6_gram0_right : Option (Grid 12) := box27662_6_gram0_rightRows.map Grid.ofRows
private theorem box27662_6_gram0_right_eq : splitChild? row27662Orientation.signs box27662_6_gram0_run0 0 0 1 7 (-113219021286511) true = box27662_6_gram0_right := by decide +kernel

private def box27662_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_6_gram0_left.bind (run row27662Orientation.signs 29 0x21baa1b8b2a6b193a2839173b3a2ba82b281a231a321732121303210b1a8a17521a3a28332a1321021b7a287b18771a5a1759174ba82a7818271))).map Grid.toRows)
private def box27662_6_gram1_run0 : Option (Grid 12) := box27662_6_gram1_run0Rows.map Grid.ofRows
private theorem box27662_6_gram1_run0_eq : (box27662_6_gram0_left.bind (run row27662Orientation.signs 29 0x21baa1b8b2a6b193a2839173b3a2ba82b281a231a321732121303210b1a8a17521a3a28332a1321021b7a287b18771a5a1759174ba82a7818271)) = box27662_6_gram1_run0 := by decide +kernel

private theorem box27662_6_gram1_run : box27662_6_gram0_left.bind (run row27662Orientation.signs 29 0x21baa1b8b2a6b193a2839173b3a2ba82b281a231a321732121303210b1a8a17521a3a28332a1321021b7a287b18771a5a1759174ba82a7818271) = box27662_6_gram1_run0 :=
  box27662_6_gram1_run0_eq

def box27662_6_gram1 : Tree 12 := .close 29 0x21baa1b8b2a6b193a2839173b3a2ba82b281a231a321732121303210b1a8a17521a3a28332a1321021b7a287b18771a5a1759174ba82a7818271
private theorem box27662_6_gram1_checked : box27662_6_gram1.checkToFrom row27662Orientation.signs (fun _ => false) box27662_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box27662_6_gram1_run (by decide +kernel)

private def box27662_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_6_gram0_right.bind (run row27662Orientation.signs 1 0x9574))).map Grid.toRows)
private def box27662_6_gram2_run0 : Option (Grid 12) := box27662_6_gram2_run0Rows.map Grid.ofRows
private theorem box27662_6_gram2_run0_eq : (box27662_6_gram0_right.bind (run row27662Orientation.signs 1 0x9574)) = box27662_6_gram2_run0 := by decide +kernel

private theorem box27662_6_gram2_run : box27662_6_gram0_right.bind (run row27662Orientation.signs 1 0x9574) = box27662_6_gram2_run0 :=
  box27662_6_gram2_run0_eq

private def box27662_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_6_gram2_run0 0 0 3 7 (115447380884958) false).map Grid.toRows)
private def box27662_6_gram2_left : Option (Grid 12) := box27662_6_gram2_leftRows.map Grid.ofRows
private theorem box27662_6_gram2_left_eq : splitChild? row27662Orientation.signs box27662_6_gram2_run0 0 0 3 7 (115447380884958) false = box27662_6_gram2_left := by decide +kernel

private def box27662_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_6_gram2_run0 0 0 3 7 (115447380884958) true).map Grid.toRows)
private def box27662_6_gram2_right : Option (Grid 12) := box27662_6_gram2_rightRows.map Grid.ofRows
private theorem box27662_6_gram2_right_eq : splitChild? row27662Orientation.signs box27662_6_gram2_run0 0 0 3 7 (115447380884958) true = box27662_6_gram2_right := by decide +kernel

private theorem box27662_6_gram3_run : box27662_6_gram2_left.bind (run row27662Orientation.signs 0 0x0) = box27662_6_gram2_left :=
  run_from_zero row27662Orientation.signs 0 box27662_6_gram2_left

private def box27662_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_6_gram2_left 0 0 1 7 (-66641564686245) false).map Grid.toRows)
private def box27662_6_gram3_left : Option (Grid 12) := box27662_6_gram3_leftRows.map Grid.ofRows
private theorem box27662_6_gram3_left_eq : splitChild? row27662Orientation.signs box27662_6_gram2_left 0 0 1 7 (-66641564686245) false = box27662_6_gram3_left := by decide +kernel

private def box27662_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_6_gram2_left 0 0 1 7 (-66641564686245) true).map Grid.toRows)
private def box27662_6_gram3_right : Option (Grid 12) := box27662_6_gram3_rightRows.map Grid.ofRows
private theorem box27662_6_gram3_right_eq : splitChild? row27662Orientation.signs box27662_6_gram2_left 0 0 1 7 (-66641564686245) true = box27662_6_gram3_right := by decide +kernel

private theorem box27662_6_gram4_run : box27662_6_gram3_left.bind (run row27662Orientation.signs 0 0x0) = box27662_6_gram3_left :=
  run_from_zero row27662Orientation.signs 0 box27662_6_gram3_left

private def box27662_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_6_gram3_left 0 0 3 7 (69984104083915) false).map Grid.toRows)
private def box27662_6_gram4_left : Option (Grid 12) := box27662_6_gram4_leftRows.map Grid.ofRows
private theorem box27662_6_gram4_left_eq : splitChild? row27662Orientation.signs box27662_6_gram3_left 0 0 3 7 (69984104083915) false = box27662_6_gram4_left := by decide +kernel

private def box27662_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_6_gram3_left 0 0 3 7 (69984104083915) true).map Grid.toRows)
private def box27662_6_gram4_right : Option (Grid 12) := box27662_6_gram4_rightRows.map Grid.ofRows
private theorem box27662_6_gram4_right_eq : splitChild? row27662Orientation.signs box27662_6_gram3_left 0 0 3 7 (69984104083915) true = box27662_6_gram4_right := by decide +kernel

private def box27662_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_6_gram4_left.bind (run row27662Orientation.signs 5 0xa73173a8a175a783a753))).map Grid.toRows)
private def box27662_6_gram5_run0 : Option (Grid 12) := box27662_6_gram5_run0Rows.map Grid.ofRows
private theorem box27662_6_gram5_run0_eq : (box27662_6_gram4_left.bind (run row27662Orientation.signs 5 0xa73173a8a175a783a753)) = box27662_6_gram5_run0 := by decide +kernel

private theorem box27662_6_gram5_run : box27662_6_gram4_left.bind (run row27662Orientation.signs 5 0xa73173a8a175a783a753) = box27662_6_gram5_run0 :=
  box27662_6_gram5_run0_eq

def box27662_6_gram5 : Tree 12 := .close 5 0xa73173a8a175a783a753
private theorem box27662_6_gram5_checked : box27662_6_gram5.checkToFrom row27662Orientation.signs (fun _ => false) box27662_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box27662_6_gram5_run (by decide +kernel)

private def box27662_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_6_gram4_right.bind (run row27662Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27662_6_gram6_run0 : Option (Grid 12) := box27662_6_gram6_run0Rows.map Grid.ofRows
private theorem box27662_6_gram6_run0_eq : (box27662_6_gram4_right.bind (run row27662Orientation.signs 1 0xb387)) = box27662_6_gram6_run0 := by decide +kernel

private theorem box27662_6_gram6_run : box27662_6_gram4_right.bind (run row27662Orientation.signs 1 0xb387) = box27662_6_gram6_run0 :=
  box27662_6_gram6_run0_eq

private def box27662_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_6_gram6_run0 0 0 1 7 (-89930292986378) false).map Grid.toRows)
private def box27662_6_gram6_left : Option (Grid 12) := box27662_6_gram6_leftRows.map Grid.ofRows
private theorem box27662_6_gram6_left_eq : splitChild? row27662Orientation.signs box27662_6_gram6_run0 0 0 1 7 (-89930292986378) false = box27662_6_gram6_left := by decide +kernel

private def box27662_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_6_gram6_run0 0 0 1 7 (-89930292986378) true).map Grid.toRows)
private def box27662_6_gram6_right : Option (Grid 12) := box27662_6_gram6_rightRows.map Grid.ofRows
private theorem box27662_6_gram6_right_eq : splitChild? row27662Orientation.signs box27662_6_gram6_run0 0 0 1 7 (-89930292986378) true = box27662_6_gram6_right := by decide +kernel

private def box27662_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_6_gram6_left.bind (run row27662Orientation.signs 21 0x8273a7535321502195402130321021303210213032102130b187b193b083917380735471827132717031))).map Grid.toRows)
private def box27662_6_gram7_run0 : Option (Grid 12) := box27662_6_gram7_run0Rows.map Grid.ofRows
private theorem box27662_6_gram7_run0_eq : (box27662_6_gram6_left.bind (run row27662Orientation.signs 21 0x8273a7535321502195402130321021303210213032102130b187b193b083917380735471827132717031)) = box27662_6_gram7_run0 := by decide +kernel

private theorem box27662_6_gram7_run : box27662_6_gram6_left.bind (run row27662Orientation.signs 21 0x8273a7535321502195402130321021303210213032102130b187b193b083917380735471827132717031) = box27662_6_gram7_run0 :=
  box27662_6_gram7_run0_eq

private def box27662_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_6_gram7_run0 0 0 3 7 (92715742484436) false).map Grid.toRows)
private def box27662_6_gram7_left : Option (Grid 12) := box27662_6_gram7_leftRows.map Grid.ofRows
private theorem box27662_6_gram7_left_eq : splitChild? row27662Orientation.signs box27662_6_gram7_run0 0 0 3 7 (92715742484436) false = box27662_6_gram7_left := by decide +kernel

private def box27662_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_6_gram7_run0 0 0 3 7 (92715742484436) true).map Grid.toRows)
private def box27662_6_gram7_right : Option (Grid 12) := box27662_6_gram7_rightRows.map Grid.ofRows
private theorem box27662_6_gram7_right_eq : splitChild? row27662Orientation.signs box27662_6_gram7_run0 0 0 3 7 (92715742484436) true = box27662_6_gram7_right := by decide +kernel

private def box27662_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_6_gram7_left.bind (run row27662Orientation.signs 32 0xb7a1a781ba71a751b741b490a1b8b7a8b497ba75b094b593b193b0739753b081b471b5419540b5a8b1a885a7b3a7b1a7b497a175a783ba73957380735073a75397537031))).map Grid.toRows)
private def box27662_6_gram8_run0 : Option (Grid 12) := box27662_6_gram8_run0Rows.map Grid.ofRows
private theorem box27662_6_gram8_run0_eq : (box27662_6_gram7_left.bind (run row27662Orientation.signs 32 0xb7a1a781ba71a751b741b490a1b8b7a8b497ba75b094b593b193b0739753b081b471b5419540b5a8b1a885a7b3a7b1a7b497a175a783ba73957380735073a75397537031)) = box27662_6_gram8_run0 := by decide +kernel

private def box27662_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_6_gram8_run0.bind (run row27662Orientation.signs 2 0xb7a1a781))).map Grid.toRows)
private def box27662_6_gram8_run32 : Option (Grid 12) := box27662_6_gram8_run32Rows.map Grid.ofRows
private theorem box27662_6_gram8_run32_eq : (box27662_6_gram8_run0.bind (run row27662Orientation.signs 2 0xb7a1a781)) = box27662_6_gram8_run32 := by decide +kernel

private theorem box27662_6_gram8_run : box27662_6_gram7_left.bind (run row27662Orientation.signs 34 0xb7a1a781ba71a751b741b490a1b8b7a8b497ba75b094b593b193b0739753b081b471b5419540b5a8b1a885a7b3a7b1a7b497a175a783ba73957380735073a75397537031) = box27662_6_gram8_run32 :=
  run_from_eq row27662Orientation.signs 32 2 0xb7a1a781ba71a751b741b490a1b8b7a8b497ba75b094b593b193b0739753b081b471b5419540b5a8b1a885a7b3a7b1a7b497a175a783ba73957380735073a75397537031 box27662_6_gram8_run0_eq (box27662_6_gram8_run32_eq)

def box27662_6_gram8 : Tree 12 := .close 34 0xb7a1a781ba71a751b741b490a1b8b7a8b497ba75b094b593b193b0739753b081b471b5419540b5a8b1a885a7b3a7b1a7b497a175a783ba73957380735073a75397537031
private theorem box27662_6_gram8_checked : box27662_6_gram8.checkToFrom row27662Orientation.signs (fun _ => false) box27662_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box27662_6_gram8_run (by decide +kernel)

private def box27662_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_6_gram7_right.bind (run row27662Orientation.signs 30 0x21b8b197b2a6ba75b175b593b193a783b58395738573827391739753a253b3527132527173215321954021303210b5a8ba7321735043853243713271))).map Grid.toRows)
private def box27662_6_gram9_run0 : Option (Grid 12) := box27662_6_gram9_run0Rows.map Grid.ofRows
private theorem box27662_6_gram9_run0_eq : (box27662_6_gram7_right.bind (run row27662Orientation.signs 30 0x21b8b197b2a6ba75b175b593b193a783b58395738573827391739753a253b3527132527173215321954021303210b5a8ba7321735043853243713271)) = box27662_6_gram9_run0 := by decide +kernel

private theorem box27662_6_gram9_run : box27662_6_gram7_right.bind (run row27662Orientation.signs 30 0x21b8b197b2a6ba75b175b593b193a783b58395738573827391739753a253b3527132527173215321954021303210b5a8ba7321735043853243713271) = box27662_6_gram9_run0 :=
  box27662_6_gram9_run0_eq

def box27662_6_gram9 : Tree 12 := .close 30 0x21b8b197b2a6ba75b175b593b193a783b58395738573827391739753a253b3527132527173215321954021303210b5a8ba7321735043853243713271
private theorem box27662_6_gram9_checked : box27662_6_gram9.checkToFrom row27662Orientation.signs (fun _ => false) box27662_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box27662_6_gram9_run (by decide +kernel)

def box27662_6_gram7 : Tree 12 := .split 21 0x8273a7535321502195402130321021303210213032102130b187b193b083917380735471827132717031 3 7 (92715742484436) box27662_6_gram8 box27662_6_gram9
private theorem box27662_6_gram7_checked : box27662_6_gram7.checkToFrom row27662Orientation.signs (fun _ => false) box27662_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box27662_6_gram7_run box27662_6_gram7_left_eq box27662_6_gram7_right_eq box27662_6_gram8_checked box27662_6_gram9_checked

private def box27662_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_6_gram6_right.bind (run row27662Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27662_6_gram10_run0 : Option (Grid 12) := box27662_6_gram10_run0Rows.map Grid.ofRows
private theorem box27662_6_gram10_run0_eq : (box27662_6_gram6_right.bind (run row27662Orientation.signs 2 0x85415471)) = box27662_6_gram10_run0 := by decide +kernel

private theorem box27662_6_gram10_run : box27662_6_gram6_right.bind (run row27662Orientation.signs 2 0x85415471) = box27662_6_gram10_run0 :=
  box27662_6_gram10_run0_eq

private def box27662_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_6_gram10_run0 0 0 3 7 (92715742484436) false).map Grid.toRows)
private def box27662_6_gram10_left : Option (Grid 12) := box27662_6_gram10_leftRows.map Grid.ofRows
private theorem box27662_6_gram10_left_eq : splitChild? row27662Orientation.signs box27662_6_gram10_run0 0 0 3 7 (92715742484436) false = box27662_6_gram10_left := by decide +kernel

private def box27662_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_6_gram10_run0 0 0 3 7 (92715742484436) true).map Grid.toRows)
private def box27662_6_gram10_right : Option (Grid 12) := box27662_6_gram10_rightRows.map Grid.ofRows
private theorem box27662_6_gram10_right_eq : splitChild? row27662Orientation.signs box27662_6_gram10_run0 0 0 3 7 (92715742484436) true = box27662_6_gram10_right := by decide +kernel

private def box27662_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_6_gram10_left.bind (run row27662Orientation.signs 10 0x9043437143b9b4a8b3a7a475a783ba73a7535371))).map Grid.toRows)
private def box27662_6_gram11_run0 : Option (Grid 12) := box27662_6_gram11_run0Rows.map Grid.ofRows
private theorem box27662_6_gram11_run0_eq : (box27662_6_gram10_left.bind (run row27662Orientation.signs 10 0x9043437143b9b4a8b3a7a475a783ba73a7535371)) = box27662_6_gram11_run0 := by decide +kernel

private theorem box27662_6_gram11_run : box27662_6_gram10_left.bind (run row27662Orientation.signs 10 0x9043437143b9b4a8b3a7a475a783ba73a7535371) = box27662_6_gram11_run0 :=
  box27662_6_gram11_run0_eq

def box27662_6_gram11 : Tree 12 := .close 10 0x9043437143b9b4a8b3a7a475a783ba73a7535371
private theorem box27662_6_gram11_checked : box27662_6_gram11.checkToFrom row27662Orientation.signs (fun _ => false) box27662_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box27662_6_gram11_run (by decide +kernel)

private def box27662_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_6_gram10_right.bind (run row27662Orientation.signs 15 0x321050212130321098402130b397a475b083987395739173807332717031))).map Grid.toRows)
private def box27662_6_gram12_run0 : Option (Grid 12) := box27662_6_gram12_run0Rows.map Grid.ofRows
private theorem box27662_6_gram12_run0_eq : (box27662_6_gram10_right.bind (run row27662Orientation.signs 15 0x321050212130321098402130b397a475b083987395739173807332717031)) = box27662_6_gram12_run0 := by decide +kernel

private theorem box27662_6_gram12_run : box27662_6_gram10_right.bind (run row27662Orientation.signs 15 0x321050212130321098402130b397a475b083987395739173807332717031) = box27662_6_gram12_run0 :=
  box27662_6_gram12_run0_eq

private def box27662_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_6_gram12_run0 0 0 1 7 (-78285928836312) false).map Grid.toRows)
private def box27662_6_gram12_left : Option (Grid 12) := box27662_6_gram12_leftRows.map Grid.ofRows
private theorem box27662_6_gram12_left_eq : splitChild? row27662Orientation.signs box27662_6_gram12_run0 0 0 1 7 (-78285928836312) false = box27662_6_gram12_left := by decide +kernel

private def box27662_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_6_gram12_run0 0 0 1 7 (-78285928836312) true).map Grid.toRows)
private def box27662_6_gram12_right : Option (Grid 12) := box27662_6_gram12_rightRows.map Grid.ofRows
private theorem box27662_6_gram12_right_eq : splitChild? row27662Orientation.signs box27662_6_gram12_run0 0 0 1 7 (-78285928836312) true = box27662_6_gram12_right := by decide +kernel

private def box27662_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_6_gram12_left.bind (run row27662Orientation.signs 30 0xb39595a3b593a953b352a97152715321954021303210a9b8b5a8a175a984ba73a753a453527140515321502121309173504385715471437132719741))).map Grid.toRows)
private def box27662_6_gram13_run0 : Option (Grid 12) := box27662_6_gram13_run0Rows.map Grid.ofRows
private theorem box27662_6_gram13_run0_eq : (box27662_6_gram12_left.bind (run row27662Orientation.signs 30 0xb39595a3b593a953b352a97152715321954021303210a9b8b5a8a175a984ba73a753a453527140515321502121309173504385715471437132719741)) = box27662_6_gram13_run0 := by decide +kernel

private theorem box27662_6_gram13_run : box27662_6_gram12_left.bind (run row27662Orientation.signs 30 0xb39595a3b593a953b352a97152715321954021303210a9b8b5a8a175a984ba73a753a453527140515321502121309173504385715471437132719741) = box27662_6_gram13_run0 :=
  box27662_6_gram13_run0_eq

def box27662_6_gram13 : Tree 12 := .close 30 0xb39595a3b593a953b352a97152715321954021303210a9b8b5a8a175a984ba73a753a453527140515321502121309173504385715471437132719741
private theorem box27662_6_gram13_checked : box27662_6_gram13.checkToFrom row27662Orientation.signs (fun _ => false) box27662_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box27662_6_gram13_run (by decide +kernel)

private def box27662_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_6_gram12_right.bind (run row27662Orientation.signs 32 0xb593b3529540b34053b943b9b497b2a6b095b475b09495a3ba93b593a9535043b371b071405197419541a94043b9a9b891b8b5a8b475b175b194a084b5935043a97185719840954043b9b5a8b4a8b3a7b497a475a175a984ba7381738073a753a453a2535043857154715371437197417031))).map Grid.toRows)
private def box27662_6_gram14_run0 : Option (Grid 12) := box27662_6_gram14_run0Rows.map Grid.ofRows
private theorem box27662_6_gram14_run0_eq : (box27662_6_gram12_right.bind (run row27662Orientation.signs 32 0xb593b3529540b34053b943b9b497b2a6b095b475b09495a3ba93b593a9535043b371b071405197419541a94043b9a9b891b8b5a8b475b175b194a084b5935043a97185719840954043b9b5a8b4a8b3a7b497a475a175a984ba7381738073a753a453a2535043857154715371437197417031)) = box27662_6_gram14_run0 := by decide +kernel

private def box27662_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_6_gram14_run0.bind (run row27662Orientation.signs 25 0xb593b3529540b34053b943b9b497b2a6b095b475b09495a3ba93b593a9535043b371b071405197419541a94043b9a9b891b8))).map Grid.toRows)
private def box27662_6_gram14_run32 : Option (Grid 12) := box27662_6_gram14_run32Rows.map Grid.ofRows
private theorem box27662_6_gram14_run32_eq : (box27662_6_gram14_run0.bind (run row27662Orientation.signs 25 0xb593b3529540b34053b943b9b497b2a6b095b475b09495a3ba93b593a9535043b371b071405197419541a94043b9a9b891b8)) = box27662_6_gram14_run32 := by decide +kernel

private theorem box27662_6_gram14_run : box27662_6_gram12_right.bind (run row27662Orientation.signs 57 0xb593b3529540b34053b943b9b497b2a6b095b475b09495a3ba93b593a9535043b371b071405197419541a94043b9a9b891b8b5a8b475b175b194a084b5935043a97185719840954043b9b5a8b4a8b3a7b497a475a175a984ba7381738073a753a453a2535043857154715371437197417031) = box27662_6_gram14_run32 :=
  run_from_eq row27662Orientation.signs 32 25 0xb593b3529540b34053b943b9b497b2a6b095b475b09495a3ba93b593a9535043b371b071405197419541a94043b9a9b891b8b5a8b475b175b194a084b5935043a97185719840954043b9b5a8b4a8b3a7b497a475a175a984ba7381738073a753a453a2535043857154715371437197417031 box27662_6_gram14_run0_eq (box27662_6_gram14_run32_eq)

def box27662_6_gram14 : Tree 12 := .close 57 0xb593b3529540b34053b943b9b497b2a6b095b475b09495a3ba93b593a9535043b371b071405197419541a94043b9a9b891b8b5a8b475b175b194a084b5935043a97185719840954043b9b5a8b4a8b3a7b497a475a175a984ba7381738073a753a453a2535043857154715371437197417031
private theorem box27662_6_gram14_checked : box27662_6_gram14.checkToFrom row27662Orientation.signs (fun _ => false) box27662_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box27662_6_gram14_run (by decide +kernel)

def box27662_6_gram12 : Tree 12 := .split 15 0x321050212130321098402130b397a475b083987395739173807332717031 1 7 (-78285928836312) box27662_6_gram13 box27662_6_gram14
private theorem box27662_6_gram12_checked : box27662_6_gram12.checkToFrom row27662Orientation.signs (fun _ => false) box27662_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box27662_6_gram12_run box27662_6_gram12_left_eq box27662_6_gram12_right_eq box27662_6_gram13_checked box27662_6_gram14_checked

def box27662_6_gram10 : Tree 12 := .split 2 0x85415471 3 7 (92715742484436) box27662_6_gram11 box27662_6_gram12
private theorem box27662_6_gram10_checked : box27662_6_gram10.checkToFrom row27662Orientation.signs (fun _ => false) box27662_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box27662_6_gram10_run box27662_6_gram10_left_eq box27662_6_gram10_right_eq box27662_6_gram11_checked box27662_6_gram12_checked

def box27662_6_gram6 : Tree 12 := .split 1 0xb387 1 7 (-89930292986378) box27662_6_gram7 box27662_6_gram10
private theorem box27662_6_gram6_checked : box27662_6_gram6.checkToFrom row27662Orientation.signs (fun _ => false) box27662_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box27662_6_gram6_run box27662_6_gram6_left_eq box27662_6_gram6_right_eq box27662_6_gram7_checked box27662_6_gram10_checked

def box27662_6_gram4 : Tree 12 := .split 0 0x0 3 7 (69984104083915) box27662_6_gram5 box27662_6_gram6
private theorem box27662_6_gram4_checked : box27662_6_gram4.checkToFrom row27662Orientation.signs (fun _ => false) box27662_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box27662_6_gram4_run box27662_6_gram4_left_eq box27662_6_gram4_right_eq box27662_6_gram5_checked box27662_6_gram6_checked

private def box27662_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_6_gram3_right.bind (run row27662Orientation.signs 13 0x7154547171545471715454717154547171545471854171545471))).map Grid.toRows)
private def box27662_6_gram15_run0 : Option (Grid 12) := box27662_6_gram15_run0Rows.map Grid.ofRows
private theorem box27662_6_gram15_run0_eq : (box27662_6_gram3_right.bind (run row27662Orientation.signs 13 0x7154547171545471715454717154547171545471854171545471)) = box27662_6_gram15_run0 := by decide +kernel

private theorem box27662_6_gram15_run : box27662_6_gram3_right.bind (run row27662Orientation.signs 13 0x7154547171545471715454717154547171545471854171545471) = box27662_6_gram15_run0 :=
  box27662_6_gram15_run0_eq

private def box27662_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_6_gram15_run0 0 0 3 7 (69984104083915) false).map Grid.toRows)
private def box27662_6_gram15_left : Option (Grid 12) := box27662_6_gram15_leftRows.map Grid.ofRows
private theorem box27662_6_gram15_left_eq : splitChild? row27662Orientation.signs box27662_6_gram15_run0 0 0 3 7 (69984104083915) false = box27662_6_gram15_left := by decide +kernel

private def box27662_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_6_gram15_run0 0 0 3 7 (69984104083915) true).map Grid.toRows)
private def box27662_6_gram15_right : Option (Grid 12) := box27662_6_gram15_rightRows.map Grid.ofRows
private theorem box27662_6_gram15_right_eq : splitChild? row27662Orientation.signs box27662_6_gram15_run0 0 0 3 7 (69984104083915) true = box27662_6_gram15_right := by decide +kernel

private def box27662_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_6_gram15_left.bind (run row27662Orientation.signs 5 0xa38773a5a783a7535371))).map Grid.toRows)
private def box27662_6_gram16_run0 : Option (Grid 12) := box27662_6_gram16_run0Rows.map Grid.ofRows
private theorem box27662_6_gram16_run0_eq : (box27662_6_gram15_left.bind (run row27662Orientation.signs 5 0xa38773a5a783a7535371)) = box27662_6_gram16_run0 := by decide +kernel

private theorem box27662_6_gram16_run : box27662_6_gram15_left.bind (run row27662Orientation.signs 5 0xa38773a5a783a7535371) = box27662_6_gram16_run0 :=
  box27662_6_gram16_run0_eq

def box27662_6_gram16 : Tree 12 := .close 5 0xa38773a5a783a7535371
private theorem box27662_6_gram16_checked : box27662_6_gram16.checkToFrom row27662Orientation.signs (fun _ => false) box27662_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box27662_6_gram16_run (by decide +kernel)

private def box27662_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_6_gram15_right.bind (run row27662Orientation.signs 20 0xb175b194b593b493954391434371734143b9b5a8b4a8b3a7a4754375a783ba73a753857184715371))).map Grid.toRows)
private def box27662_6_gram17_run0 : Option (Grid 12) := box27662_6_gram17_run0Rows.map Grid.ofRows
private theorem box27662_6_gram17_run0_eq : (box27662_6_gram15_right.bind (run row27662Orientation.signs 20 0xb175b194b593b493954391434371734143b9b5a8b4a8b3a7a4754375a783ba73a753857184715371)) = box27662_6_gram17_run0 := by decide +kernel

private theorem box27662_6_gram17_run : box27662_6_gram15_right.bind (run row27662Orientation.signs 20 0xb175b194b593b493954391434371734143b9b5a8b4a8b3a7a4754375a783ba73a753857184715371) = box27662_6_gram17_run0 :=
  box27662_6_gram17_run0_eq

def box27662_6_gram17 : Tree 12 := .close 20 0xb175b194b593b493954391434371734143b9b5a8b4a8b3a7a4754375a783ba73a753857184715371
private theorem box27662_6_gram17_checked : box27662_6_gram17.checkToFrom row27662Orientation.signs (fun _ => false) box27662_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box27662_6_gram17_run (by decide +kernel)

def box27662_6_gram15 : Tree 12 := .split 13 0x7154547171545471715454717154547171545471854171545471 3 7 (69984104083915) box27662_6_gram16 box27662_6_gram17
private theorem box27662_6_gram15_checked : box27662_6_gram15.checkToFrom row27662Orientation.signs (fun _ => false) box27662_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box27662_6_gram15_run box27662_6_gram15_left_eq box27662_6_gram15_right_eq box27662_6_gram16_checked box27662_6_gram17_checked

def box27662_6_gram3 : Tree 12 := .split 0 0x0 1 7 (-66641564686245) box27662_6_gram4 box27662_6_gram15
private theorem box27662_6_gram3_checked : box27662_6_gram3.checkToFrom row27662Orientation.signs (fun _ => false) box27662_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box27662_6_gram3_run box27662_6_gram3_left_eq box27662_6_gram3_right_eq box27662_6_gram4_checked box27662_6_gram15_checked

private def box27662_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_6_gram2_right.bind (run row27662Orientation.signs 26 0x321073959753954073955021954021303210b574502121303210b497b1939753504395402130b39743753275957354739173a753))).map Grid.toRows)
private def box27662_6_gram18_run0 : Option (Grid 12) := box27662_6_gram18_run0Rows.map Grid.ofRows
private theorem box27662_6_gram18_run0_eq : (box27662_6_gram2_right.bind (run row27662Orientation.signs 26 0x321073959753954073955021954021303210b574502121303210b497b1939753504395402130b39743753275957354739173a753)) = box27662_6_gram18_run0 := by decide +kernel

private theorem box27662_6_gram18_run : box27662_6_gram2_right.bind (run row27662Orientation.signs 26 0x321073959753954073955021954021303210b574502121303210b497b1939753504395402130b39743753275957354739173a753) = box27662_6_gram18_run0 :=
  box27662_6_gram18_run0_eq

private def box27662_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_6_gram18_run0 0 0 1 7 (-66641564686245) false).map Grid.toRows)
private def box27662_6_gram18_left : Option (Grid 12) := box27662_6_gram18_leftRows.map Grid.ofRows
private theorem box27662_6_gram18_left_eq : splitChild? row27662Orientation.signs box27662_6_gram18_run0 0 0 1 7 (-66641564686245) false = box27662_6_gram18_left := by decide +kernel

private def box27662_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_6_gram18_run0 0 0 1 7 (-66641564686245) true).map Grid.toRows)
private def box27662_6_gram18_right : Option (Grid 12) := box27662_6_gram18_rightRows.map Grid.ofRows
private theorem box27662_6_gram18_right_eq : splitChild? row27662Orientation.signs box27662_6_gram18_run0 0 0 1 7 (-66641564686245) true = box27662_6_gram18_right := by decide +kernel

private def box27662_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_6_gram18_left.bind (run row27662Orientation.signs 32 0xb2a6b295ba75b283928382735273a753a2539253b35273215321984021303210b5a8b597b59380739753713270329541ba2185217321532121303210b197a175827391732173a25382713271))).map Grid.toRows)
private def box27662_6_gram19_run0 : Option (Grid 12) := box27662_6_gram19_run0Rows.map Grid.ofRows
private theorem box27662_6_gram19_run0_eq : (box27662_6_gram18_left.bind (run row27662Orientation.signs 32 0xb2a6b295ba75b283928382735273a753a2539253b35273215321984021303210b5a8b597b59380739753713270329541ba2185217321532121303210b197a175827391732173a25382713271)) = box27662_6_gram19_run0 := by decide +kernel

private def box27662_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_6_gram19_run0.bind (run row27662Orientation.signs 6 0xb2a6b295ba75b28392838273))).map Grid.toRows)
private def box27662_6_gram19_run32 : Option (Grid 12) := box27662_6_gram19_run32Rows.map Grid.ofRows
private theorem box27662_6_gram19_run32_eq : (box27662_6_gram19_run0.bind (run row27662Orientation.signs 6 0xb2a6b295ba75b28392838273)) = box27662_6_gram19_run32 := by decide +kernel

private theorem box27662_6_gram19_run : box27662_6_gram18_left.bind (run row27662Orientation.signs 38 0xb2a6b295ba75b283928382735273a753a2539253b35273215321984021303210b5a8b597b59380739753713270329541ba2185217321532121303210b197a175827391732173a25382713271) = box27662_6_gram19_run32 :=
  run_from_eq row27662Orientation.signs 32 6 0xb2a6b295ba75b283928382735273a753a2539253b35273215321984021303210b5a8b597b59380739753713270329541ba2185217321532121303210b197a175827391732173a25382713271 box27662_6_gram19_run0_eq (box27662_6_gram19_run32_eq)

def box27662_6_gram19 : Tree 12 := .close 38 0xb2a6b295ba75b283928382735273a753a2539253b35273215321984021303210b5a8b597b59380739753713270329541ba2185217321532121303210b197a175827391732173a25382713271
private theorem box27662_6_gram19_checked : box27662_6_gram19.checkToFrom row27662Orientation.signs (fun _ => false) box27662_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box27662_6_gram19_run (by decide +kernel)

private def box27662_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_6_gram18_right.bind (run row27662Orientation.signs 32 0xb3a5b395ba75b394b593b3524371527153214390954021303210b5a8b4a8b497b276ba757154b593a453504376b28571547143713271405195415341973150212130b5a8715491735043ba7185715471437132718541b187a475a17571545471))).map Grid.toRows)
private def box27662_6_gram20_run0 : Option (Grid 12) := box27662_6_gram20_run0Rows.map Grid.ofRows
private theorem box27662_6_gram20_run0_eq : (box27662_6_gram18_right.bind (run row27662Orientation.signs 32 0xb3a5b395ba75b394b593b3524371527153214390954021303210b5a8b4a8b497b276ba757154b593a453504376b28571547143713271405195415341973150212130b5a8715491735043ba7185715471437132718541b187a475a17571545471)) = box27662_6_gram20_run0 := by decide +kernel

private def box27662_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_6_gram20_run0.bind (run row27662Orientation.signs 16 0xb3a5b395ba75b394b593b3524371527153214390954021303210b5a8b4a8b497))).map Grid.toRows)
private def box27662_6_gram20_run32 : Option (Grid 12) := box27662_6_gram20_run32Rows.map Grid.ofRows
private theorem box27662_6_gram20_run32_eq : (box27662_6_gram20_run0.bind (run row27662Orientation.signs 16 0xb3a5b395ba75b394b593b3524371527153214390954021303210b5a8b4a8b497)) = box27662_6_gram20_run32 := by decide +kernel

private theorem box27662_6_gram20_run : box27662_6_gram18_right.bind (run row27662Orientation.signs 48 0xb3a5b395ba75b394b593b3524371527153214390954021303210b5a8b4a8b497b276ba757154b593a453504376b28571547143713271405195415341973150212130b5a8715491735043ba7185715471437132718541b187a475a17571545471) = box27662_6_gram20_run32 :=
  run_from_eq row27662Orientation.signs 32 16 0xb3a5b395ba75b394b593b3524371527153214390954021303210b5a8b4a8b497b276ba757154b593a453504376b28571547143713271405195415341973150212130b5a8715491735043ba7185715471437132718541b187a475a17571545471 box27662_6_gram20_run0_eq (box27662_6_gram20_run32_eq)

def box27662_6_gram20 : Tree 12 := .close 48 0xb3a5b395ba75b394b593b3524371527153214390954021303210b5a8b4a8b497b276ba757154b593a453504376b28571547143713271405195415341973150212130b5a8715491735043ba7185715471437132718541b187a475a17571545471
private theorem box27662_6_gram20_checked : box27662_6_gram20.checkToFrom row27662Orientation.signs (fun _ => false) box27662_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box27662_6_gram20_run (by decide +kernel)

def box27662_6_gram18 : Tree 12 := .split 26 0x321073959753954073955021954021303210b574502121303210b497b1939753504395402130b39743753275957354739173a753 1 7 (-66641564686245) box27662_6_gram19 box27662_6_gram20
private theorem box27662_6_gram18_checked : box27662_6_gram18.checkToFrom row27662Orientation.signs (fun _ => false) box27662_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27662_6_gram18_run box27662_6_gram18_left_eq box27662_6_gram18_right_eq box27662_6_gram19_checked box27662_6_gram20_checked

def box27662_6_gram2 : Tree 12 := .split 1 0x9574 3 7 (115447380884958) box27662_6_gram3 box27662_6_gram18
private theorem box27662_6_gram2_checked : box27662_6_gram2.checkToFrom row27662Orientation.signs (fun _ => false) box27662_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27662_6_gram2_run box27662_6_gram2_left_eq box27662_6_gram2_right_eq box27662_6_gram3_checked box27662_6_gram18_checked

def box27662_6_gram0 : Tree 12 := .split 7 0x92b7b27697b4a152a05250214390 1 7 (-113219021286511) box27662_6_gram1 box27662_6_gram2
private theorem box27662_6_gram0_checked : box27662_6_gram0.checkToFrom row27662Orientation.signs (fun _ => false) box27662_6_start = true :=
  Tree.checkToFrom_split_eq box27662_6_gram0_run box27662_6_gram0_left_eq box27662_6_gram0_right_eq box27662_6_gram1_checked box27662_6_gram2_checked

def box27662_6 : CoherenceTree 12 := .box box27662_6_gram0

theorem box27662_6_checked : box27662_6.withAngles row27662Pattern row27662Orientation.signs row27662Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27662Pattern) (s := row27662Orientation.signs) (cuts := row27662Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27662_6_gram0)
    box27662_6_start_eq box27662_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
