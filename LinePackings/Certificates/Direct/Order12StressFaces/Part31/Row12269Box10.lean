module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12269 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12269_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12269Pattern row12269Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box12269_10_start : Option (Grid 12) := box12269_10_startRows.map Grid.ofRows
private theorem box12269_10_start_eq : (some (angleStart row12269Pattern row12269Cuts (207482242207841, 207851678114774))) = box12269_10_start := by decide +kernel

private def box12269_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_start.bind (run row12269Orientation.signs 5 0x321084b9b1a443714031))).map Grid.toRows)
private def box12269_10_gram0_run0 : Option (Grid 12) := box12269_10_gram0_run0Rows.map Grid.ofRows
private theorem box12269_10_gram0_run0_eq : (box12269_10_start.bind (run row12269Orientation.signs 5 0x321084b9b1a443714031)) = box12269_10_gram0_run0 := by decide +kernel

private theorem box12269_10_gram0_run : box12269_10_start.bind (run row12269Orientation.signs 5 0x321084b9b1a443714031) = box12269_10_gram0_run0 :=
  box12269_10_gram0_run0_eq

private def box12269_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram0_run0 0 0 3 6 (116128698489512) false).map Grid.toRows)
private def box12269_10_gram0_left : Option (Grid 12) := box12269_10_gram0_leftRows.map Grid.ofRows
private theorem box12269_10_gram0_left_eq : splitChild? row12269Orientation.signs box12269_10_gram0_run0 0 0 3 6 (116128698489512) false = box12269_10_gram0_left := by decide +kernel

private def box12269_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram0_run0 0 0 3 6 (116128698489512) true).map Grid.toRows)
private def box12269_10_gram0_right : Option (Grid 12) := box12269_10_gram0_rightRows.map Grid.ofRows
private theorem box12269_10_gram0_right_eq : splitChild? row12269Orientation.signs box12269_10_gram0_run0 0 0 3 6 (116128698489512) true = box12269_10_gram0_right := by decide +kernel

private theorem box12269_10_gram1_run : box12269_10_gram0_left.bind (run row12269Orientation.signs 0 0x0) = box12269_10_gram0_left :=
  run_from_zero row12269Orientation.signs 0 box12269_10_gram0_left

private def box12269_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram0_left 0 0 2 8 (-89150402626726) false).map Grid.toRows)
private def box12269_10_gram1_left : Option (Grid 12) := box12269_10_gram1_leftRows.map Grid.ofRows
private theorem box12269_10_gram1_left_eq : splitChild? row12269Orientation.signs box12269_10_gram0_left 0 0 2 8 (-89150402626726) false = box12269_10_gram1_left := by decide +kernel

private def box12269_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram0_left 0 0 2 8 (-89150402626726) true).map Grid.toRows)
private def box12269_10_gram1_right : Option (Grid 12) := box12269_10_gram1_rightRows.map Grid.ofRows
private theorem box12269_10_gram1_right_eq : splitChild? row12269Orientation.signs box12269_10_gram0_left 0 0 2 8 (-89150402626726) true = box12269_10_gram1_right := by decide +kernel

private def box12269_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram1_left.bind (run row12269Orientation.signs 15 0x32b8a2b5b285b65282b5b285658282b5b28582b5b28582b5b28582b5b285))).map Grid.toRows)
private def box12269_10_gram2_run0 : Option (Grid 12) := box12269_10_gram2_run0Rows.map Grid.ofRows
private theorem box12269_10_gram2_run0_eq : (box12269_10_gram1_left.bind (run row12269Orientation.signs 15 0x32b8a2b5b285b65282b5b285658282b5b28582b5b28582b5b28582b5b285)) = box12269_10_gram2_run0 := by decide +kernel

private theorem box12269_10_gram2_run : box12269_10_gram1_left.bind (run row12269Orientation.signs 15 0x32b8a2b5b285b65282b5b285658282b5b28582b5b28582b5b28582b5b285) = box12269_10_gram2_run0 :=
  box12269_10_gram2_run0_eq

private def box12269_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram2_run0 0 0 2 3 (79537055310357) false).map Grid.toRows)
private def box12269_10_gram2_left : Option (Grid 12) := box12269_10_gram2_leftRows.map Grid.ofRows
private theorem box12269_10_gram2_left_eq : splitChild? row12269Orientation.signs box12269_10_gram2_run0 0 0 2 3 (79537055310357) false = box12269_10_gram2_left := by decide +kernel

private def box12269_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram2_run0 0 0 2 3 (79537055310357) true).map Grid.toRows)
private def box12269_10_gram2_right : Option (Grid 12) := box12269_10_gram2_rightRows.map Grid.ofRows
private theorem box12269_10_gram2_right_eq : splitChild? row12269Orientation.signs box12269_10_gram2_run0 0 0 2 3 (79537055310357) true = box12269_10_gram2_right := by decide +kernel

private def box12269_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram2_left.bind (run row12269Orientation.signs 5 0xb183b386b632b3822130))).map Grid.toRows)
private def box12269_10_gram3_run0 : Option (Grid 12) := box12269_10_gram3_run0Rows.map Grid.ofRows
private theorem box12269_10_gram3_run0_eq : (box12269_10_gram2_left.bind (run row12269Orientation.signs 5 0xb183b386b632b3822130)) = box12269_10_gram3_run0 := by decide +kernel

private theorem box12269_10_gram3_run : box12269_10_gram2_left.bind (run row12269Orientation.signs 5 0xb183b386b632b3822130) = box12269_10_gram3_run0 :=
  box12269_10_gram3_run0_eq

private def box12269_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram3_run0 0 0 3 6 (70267208676881) false).map Grid.toRows)
private def box12269_10_gram3_left : Option (Grid 12) := box12269_10_gram3_leftRows.map Grid.ofRows
private theorem box12269_10_gram3_left_eq : splitChild? row12269Orientation.signs box12269_10_gram3_run0 0 0 3 6 (70267208676881) false = box12269_10_gram3_left := by decide +kernel

private def box12269_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram3_run0 0 0 3 6 (70267208676881) true).map Grid.toRows)
private def box12269_10_gram3_right : Option (Grid 12) := box12269_10_gram3_rightRows.map Grid.ofRows
private theorem box12269_10_gram3_right_eq : splitChild? row12269Orientation.signs box12269_10_gram3_run0 0 0 3 6 (70267208676881) true = box12269_10_gram3_right := by decide +kernel

private def box12269_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram3_left.bind (run row12269Orientation.signs 6 0x81b2b132b386617386b2b632))).map Grid.toRows)
private def box12269_10_gram4_run0 : Option (Grid 12) := box12269_10_gram4_run0Rows.map Grid.ofRows
private theorem box12269_10_gram4_run0_eq : (box12269_10_gram3_left.bind (run row12269Orientation.signs 6 0x81b2b132b386617386b2b632)) = box12269_10_gram4_run0 := by decide +kernel

private theorem box12269_10_gram4_run : box12269_10_gram3_left.bind (run row12269Orientation.signs 6 0x81b2b132b386617386b2b632) = box12269_10_gram4_run0 :=
  box12269_10_gram4_run0_eq

private def box12269_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram4_run0 0 0 2 3 (51971387087303) false).map Grid.toRows)
private def box12269_10_gram4_left : Option (Grid 12) := box12269_10_gram4_leftRows.map Grid.ofRows
private theorem box12269_10_gram4_left_eq : splitChild? row12269Orientation.signs box12269_10_gram4_run0 0 0 2 3 (51971387087303) false = box12269_10_gram4_left := by decide +kernel

private def box12269_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram4_run0 0 0 2 3 (51971387087303) true).map Grid.toRows)
private def box12269_10_gram4_right : Option (Grid 12) := box12269_10_gram4_rightRows.map Grid.ofRows
private theorem box12269_10_gram4_right_eq : splitChild? row12269Orientation.signs box12269_10_gram4_run0 0 0 2 3 (51971387087303) true = box12269_10_gram4_right := by decide +kernel

private def box12269_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram4_left.bind (run row12269Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12269_10_gram5_run0 : Option (Grid 12) := box12269_10_gram5_run0Rows.map Grid.ofRows
private theorem box12269_10_gram5_run0_eq : (box12269_10_gram4_left.bind (run row12269Orientation.signs 1 0x8632)) = box12269_10_gram5_run0 := by decide +kernel

private theorem box12269_10_gram5_run : box12269_10_gram4_left.bind (run row12269Orientation.signs 1 0x8632) = box12269_10_gram5_run0 :=
  box12269_10_gram5_run0_eq

def box12269_10_gram5 : Tree 12 := .close 1 0x8632
private theorem box12269_10_gram5_checked : box12269_10_gram5.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box12269_10_gram5_run (by decide +kernel)

private def box12269_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram4_right.bind (run row12269Orientation.signs 16 0xa3b6a376a6b363b2b362a3b7b6a7b732b632a671729692866182863281322130))).map Grid.toRows)
private def box12269_10_gram6_run0 : Option (Grid 12) := box12269_10_gram6_run0Rows.map Grid.ofRows
private theorem box12269_10_gram6_run0_eq : (box12269_10_gram4_right.bind (run row12269Orientation.signs 16 0xa3b6a376a6b363b2b362a3b7b6a7b732b632a671729692866182863281322130)) = box12269_10_gram6_run0 := by decide +kernel

private theorem box12269_10_gram6_run : box12269_10_gram4_right.bind (run row12269Orientation.signs 16 0xa3b6a376a6b363b2b362a3b7b6a7b732b632a671729692866182863281322130) = box12269_10_gram6_run0 :=
  box12269_10_gram6_run0_eq

def box12269_10_gram6 : Tree 12 := .close 16 0xa3b6a376a6b363b2b362a3b7b6a7b732b632a671729692866182863281322130
private theorem box12269_10_gram6_checked : box12269_10_gram6.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box12269_10_gram6_run (by decide +kernel)

def box12269_10_gram4 : Tree 12 := .split 6 0x81b2b132b386617386b2b632 2 3 (51971387087303) box12269_10_gram5 box12269_10_gram6
private theorem box12269_10_gram4_checked : box12269_10_gram4.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box12269_10_gram4_run box12269_10_gram4_left_eq box12269_10_gram4_right_eq box12269_10_gram5_checked box12269_10_gram6_checked

private def box12269_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram3_right.bind (run row12269Orientation.signs 8 0x86528632653263b853b832b8b386b632))).map Grid.toRows)
private def box12269_10_gram7_run0 : Option (Grid 12) := box12269_10_gram7_run0Rows.map Grid.ofRows
private theorem box12269_10_gram7_run0_eq : (box12269_10_gram3_right.bind (run row12269Orientation.signs 8 0x86528632653263b853b832b8b386b632)) = box12269_10_gram7_run0 := by decide +kernel

private theorem box12269_10_gram7_run : box12269_10_gram3_right.bind (run row12269Orientation.signs 8 0x86528632653263b853b832b8b386b632) = box12269_10_gram7_run0 :=
  box12269_10_gram7_run0_eq

def box12269_10_gram7 : Tree 12 := .close 8 0x86528632653263b853b832b8b386b632
private theorem box12269_10_gram7_checked : box12269_10_gram7.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box12269_10_gram7_run (by decide +kernel)

def box12269_10_gram3 : Tree 12 := .split 5 0xb183b386b632b3822130 3 6 (70267208676881) box12269_10_gram4 box12269_10_gram7
private theorem box12269_10_gram3_checked : box12269_10_gram3.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box12269_10_gram3_run box12269_10_gram3_left_eq box12269_10_gram3_right_eq box12269_10_gram4_checked box12269_10_gram7_checked

private def box12269_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram2_right.bind (run row12269Orientation.signs 27 0xb021a6717261213042103210a19491b2b132613292b121303210b18281322130321021303210613021303210b183b382813260322130))).map Grid.toRows)
private def box12269_10_gram8_run0 : Option (Grid 12) := box12269_10_gram8_run0Rows.map Grid.ofRows
private theorem box12269_10_gram8_run0_eq : (box12269_10_gram2_right.bind (run row12269Orientation.signs 27 0xb021a6717261213042103210a19491b2b132613292b121303210b18281322130321021303210613021303210b183b382813260322130)) = box12269_10_gram8_run0 := by decide +kernel

private theorem box12269_10_gram8_run : box12269_10_gram2_right.bind (run row12269Orientation.signs 27 0xb021a6717261213042103210a19491b2b132613292b121303210b18281322130321021303210613021303210b183b382813260322130) = box12269_10_gram8_run0 :=
  box12269_10_gram8_run0_eq

private def box12269_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram8_run0 0 0 3 6 (70267208676881) false).map Grid.toRows)
private def box12269_10_gram8_left : Option (Grid 12) := box12269_10_gram8_leftRows.map Grid.ofRows
private theorem box12269_10_gram8_left_eq : splitChild? row12269Orientation.signs box12269_10_gram8_run0 0 0 3 6 (70267208676881) false = box12269_10_gram8_left := by decide +kernel

private def box12269_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram8_run0 0 0 3 6 (70267208676881) true).map Grid.toRows)
private def box12269_10_gram8_right : Option (Grid 12) := box12269_10_gram8_rightRows.map Grid.ofRows
private theorem box12269_10_gram8_right_eq : splitChild? row12269Orientation.signs box12269_10_gram8_run0 0 0 3 6 (70267208676881) true = box12269_10_gram8_right := by decide +kernel

private def box12269_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram8_left.bind (run row12269Orientation.signs 2 0xa6716132))).map Grid.toRows)
private def box12269_10_gram9_run0 : Option (Grid 12) := box12269_10_gram9_run0Rows.map Grid.ofRows
private theorem box12269_10_gram9_run0_eq : (box12269_10_gram8_left.bind (run row12269Orientation.signs 2 0xa6716132)) = box12269_10_gram9_run0 := by decide +kernel

private theorem box12269_10_gram9_run : box12269_10_gram8_left.bind (run row12269Orientation.signs 2 0xa6716132) = box12269_10_gram9_run0 :=
  box12269_10_gram9_run0_eq

private def box12269_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram9_run0 0 0 3 6 (47336463770565) false).map Grid.toRows)
private def box12269_10_gram9_left : Option (Grid 12) := box12269_10_gram9_leftRows.map Grid.ofRows
private theorem box12269_10_gram9_left_eq : splitChild? row12269Orientation.signs box12269_10_gram9_run0 0 0 3 6 (47336463770565) false = box12269_10_gram9_left := by decide +kernel

private def box12269_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram9_run0 0 0 3 6 (47336463770565) true).map Grid.toRows)
private def box12269_10_gram9_right : Option (Grid 12) := box12269_10_gram9_rightRows.map Grid.ofRows
private theorem box12269_10_gram9_right_eq : splitChild? row12269Orientation.signs box12269_10_gram9_run0 0 0 3 6 (47336463770565) true = box12269_10_gram9_right := by decide +kernel

private def box12269_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram9_left.bind (run row12269Orientation.signs 8 0xa6715120927672635063653261326032))).map Grid.toRows)
private def box12269_10_gram10_run0 : Option (Grid 12) := box12269_10_gram10_run0Rows.map Grid.ofRows
private theorem box12269_10_gram10_run0_eq : (box12269_10_gram9_left.bind (run row12269Orientation.signs 8 0xa6715120927672635063653261326032)) = box12269_10_gram10_run0 := by decide +kernel

private theorem box12269_10_gram10_run : box12269_10_gram9_left.bind (run row12269Orientation.signs 8 0xa6715120927672635063653261326032) = box12269_10_gram10_run0 :=
  box12269_10_gram10_run0_eq

private def box12269_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram10_run0 0 0 2 3 (92742694493167) false).map Grid.toRows)
private def box12269_10_gram10_left : Option (Grid 12) := box12269_10_gram10_leftRows.map Grid.ofRows
private theorem box12269_10_gram10_left_eq : splitChild? row12269Orientation.signs box12269_10_gram10_run0 0 0 2 3 (92742694493167) false = box12269_10_gram10_left := by decide +kernel

private def box12269_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram10_run0 0 0 2 3 (92742694493167) true).map Grid.toRows)
private def box12269_10_gram10_right : Option (Grid 12) := box12269_10_gram10_rightRows.map Grid.ofRows
private theorem box12269_10_gram10_right_eq : splitChild? row12269Orientation.signs box12269_10_gram10_run0 0 0 2 3 (92742694493167) true = box12269_10_gram10_right := by decide +kernel

private def box12269_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram10_left.bind (run row12269Orientation.signs 32 0x61a4a194a6b3a1b291b2b382b632b132a941a241b321a3214296a1b2b182b362813292b164b9b6a7a276b762b652b15281526532b1325132a671b6a79276a194726391b2b38253826132b7212130))).map Grid.toRows)
private def box12269_10_gram11_run0 : Option (Grid 12) := box12269_10_gram11_run0Rows.map Grid.ofRows
private theorem box12269_10_gram11_run0_eq : (box12269_10_gram10_left.bind (run row12269Orientation.signs 32 0x61a4a194a6b3a1b291b2b382b632b132a941a241b321a3214296a1b2b182b362813292b164b9b6a7a276b762b652b15281526532b1325132a671b6a79276a194726391b2b38253826132b7212130)) = box12269_10_gram11_run0 := by decide +kernel

private def box12269_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram11_run0.bind (run row12269Orientation.signs 7 0x61a4a194a6b3a1b291b2b382b632))).map Grid.toRows)
private def box12269_10_gram11_run32 : Option (Grid 12) := box12269_10_gram11_run32Rows.map Grid.ofRows
private theorem box12269_10_gram11_run32_eq : (box12269_10_gram11_run0.bind (run row12269Orientation.signs 7 0x61a4a194a6b3a1b291b2b382b632)) = box12269_10_gram11_run32 := by decide +kernel

private theorem box12269_10_gram11_run : box12269_10_gram10_left.bind (run row12269Orientation.signs 39 0x61a4a194a6b3a1b291b2b382b632b132a941a241b321a3214296a1b2b182b362813292b164b9b6a7a276b762b652b15281526532b1325132a671b6a79276a194726391b2b38253826132b7212130) = box12269_10_gram11_run32 :=
  run_from_eq row12269Orientation.signs 32 7 0x61a4a194a6b3a1b291b2b382b632b132a941a241b321a3214296a1b2b182b362813292b164b9b6a7a276b762b652b15281526532b1325132a671b6a79276a194726391b2b38253826132b7212130 box12269_10_gram11_run0_eq (box12269_10_gram11_run32_eq)

def box12269_10_gram11 : Tree 12 := .close 39 0x61a4a194a6b3a1b291b2b382b632b132a941a241b321a3214296a1b2b182b362813292b164b9b6a7a276b762b652b15281526532b1325132a671b6a79276a194726391b2b38253826132b7212130
private theorem box12269_10_gram11_checked : box12269_10_gram11.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box12269_10_gram11_run (by decide +kernel)

private def box12269_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram10_right.bind (run row12269Orientation.signs 32 0x61946430403143212130421042969276976372634391321064b991b2b982b1829362b652653281326132603292b12130321092769763726393b2b382b18281322130))).map Grid.toRows)
private def box12269_10_gram12_run0 : Option (Grid 12) := box12269_10_gram12_run0Rows.map Grid.ofRows
private theorem box12269_10_gram12_run0_eq : (box12269_10_gram10_right.bind (run row12269Orientation.signs 32 0x61946430403143212130421042969276976372634391321064b991b2b982b1829362b652653281326132603292b12130321092769763726393b2b382b18281322130)) = box12269_10_gram12_run0 := by decide +kernel

private def box12269_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram12_run0.bind (run row12269Orientation.signs 1 0x6194))).map Grid.toRows)
private def box12269_10_gram12_run32 : Option (Grid 12) := box12269_10_gram12_run32Rows.map Grid.ofRows
private theorem box12269_10_gram12_run32_eq : (box12269_10_gram12_run0.bind (run row12269Orientation.signs 1 0x6194)) = box12269_10_gram12_run32 := by decide +kernel

private theorem box12269_10_gram12_run : box12269_10_gram10_right.bind (run row12269Orientation.signs 33 0x61946430403143212130421042969276976372634391321064b991b2b982b1829362b652653281326132603292b12130321092769763726393b2b382b18281322130) = box12269_10_gram12_run32 :=
  run_from_eq row12269Orientation.signs 32 1 0x61946430403143212130421042969276976372634391321064b991b2b982b1829362b652653281326132603292b12130321092769763726393b2b382b18281322130 box12269_10_gram12_run0_eq (box12269_10_gram12_run32_eq)

def box12269_10_gram12 : Tree 12 := .close 33 0x61946430403143212130421042969276976372634391321064b991b2b982b1829362b652653281326132603292b12130321092769763726393b2b382b18281322130
private theorem box12269_10_gram12_checked : box12269_10_gram12.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box12269_10_gram12_run (by decide +kernel)

def box12269_10_gram10 : Tree 12 := .split 8 0xa6715120927672635063653261326032 2 3 (92742694493167) box12269_10_gram11 box12269_10_gram12
private theorem box12269_10_gram10_checked : box12269_10_gram10.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box12269_10_gram10_run box12269_10_gram10_left_eq box12269_10_gram10_right_eq box12269_10_gram11_checked box12269_10_gram12_checked

private def box12269_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram9_right.bind (run row12269Orientation.signs 32 0x90a4a0944063a9b2a0b290b2b982a271a241924140314321423092b64296a194a1b291b2b982b132b03292b172b1a271a94190314031432164304210b6a792b64296a276a076a194a1b291b260b2b982b3629362b13292b172b1a671a271a9414031b721432164b9b6a792b64296a276a194a1b291b2b982b362b13292b172b14391a671a271a941b72164b9b6a792b6a276a1947063a1b291b2b982b362b13292b172b1a671a271b721b6a792b69286a276a19486b2a1b291b2b3629362b132a671a271b721b6a7a276a194a1b291b2b362b13292b1a671a271b721b6a7a276a194a1b291b2b362b13292b1a671a271b721b6a7a276a194a1b291b2b362b132a671a271b6a7a276a1b2b362a671a271b6a7a276a1b2b082b052a671b721a276726350638652b632653261326032))).map Grid.toRows)
private def box12269_10_gram13_run0 : Option (Grid 12) := box12269_10_gram13_run0Rows.map Grid.ofRows
private theorem box12269_10_gram13_run0_eq : (box12269_10_gram9_right.bind (run row12269Orientation.signs 32 0x90a4a0944063a9b2a0b290b2b982a271a241924140314321423092b64296a194a1b291b2b982b132b03292b172b1a271a94190314031432164304210b6a792b64296a276a076a194a1b291b260b2b982b3629362b13292b172b1a671a271a9414031b721432164b9b6a792b64296a276a194a1b291b2b982b362b13292b172b14391a671a271a941b72164b9b6a792b6a276a1947063a1b291b2b982b362b13292b172b1a671a271b721b6a792b69286a276a19486b2a1b291b2b3629362b132a671a271b721b6a7a276a194a1b291b2b362b13292b1a671a271b721b6a7a276a194a1b291b2b362b13292b1a671a271b721b6a7a276a194a1b291b2b362b132a671a271b6a7a276a1b2b362a671a271b6a7a276a1b2b082b052a671b721a276726350638652b632653261326032)) = box12269_10_gram13_run0 := by decide +kernel

private def box12269_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram13_run0.bind (run row12269Orientation.signs 32 0x90a4a0944063a9b2a0b290b2b982a271a241924140314321423092b64296a194a1b291b2b982b132b03292b172b1a271a94190314031432164304210b6a792b64296a276a076a194a1b291b260b2b982b3629362b13292b172b1a671a271a9414031b721432164b9b6a792b64296a276a194a1b291b2b982b362b13292b172b14391a671a271a941b72164b9b6a792b6a276a1947063a1b291b2b982b362b13292b172b1a671a271b721b6a792b69286a276a19486b2a1b291b2b3629362b132a671a271b721b6a7a276a194a1b291b2b362b13292b1a671a271b721b6a7a276a194a1b291b2b362b13292b1a671))).map Grid.toRows)
private def box12269_10_gram13_run32 : Option (Grid 12) := box12269_10_gram13_run32Rows.map Grid.ofRows
private theorem box12269_10_gram13_run32_eq : (box12269_10_gram13_run0.bind (run row12269Orientation.signs 32 0x90a4a0944063a9b2a0b290b2b982a271a241924140314321423092b64296a194a1b291b2b982b132b03292b172b1a271a94190314031432164304210b6a792b64296a276a076a194a1b291b260b2b982b3629362b13292b172b1a671a271a9414031b721432164b9b6a792b64296a276a194a1b291b2b982b362b13292b172b14391a671a271a941b72164b9b6a792b6a276a1947063a1b291b2b982b362b13292b172b1a671a271b721b6a792b69286a276a19486b2a1b291b2b3629362b132a671a271b721b6a7a276a194a1b291b2b362b13292b1a671a271b721b6a7a276a194a1b291b2b362b13292b1a671)) = box12269_10_gram13_run32 := by decide +kernel

private def box12269_10_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram13_run32.bind (run row12269Orientation.signs 32 0x90a4a0944063a9b2a0b290b2b982a271a241924140314321423092b64296a194a1b291b2b982b132b03292b172b1a271a94190314031432164304210b6a792b64296a276a076a194a1b291b260b2b982b3629362b13292b172b1a671a271a9414031b721432164b9b6a792b64296a276a194a1b291b2b982b362b13292b172b14391a671a271a941b72164b9b6a792b6a276a1947063a1b291b2b982b362b13292b172b1a671a271b721b6a792b6))).map Grid.toRows)
private def box12269_10_gram13_run64 : Option (Grid 12) := box12269_10_gram13_run64Rows.map Grid.ofRows
private theorem box12269_10_gram13_run64_eq : (box12269_10_gram13_run32.bind (run row12269Orientation.signs 32 0x90a4a0944063a9b2a0b290b2b982a271a241924140314321423092b64296a194a1b291b2b982b132b03292b172b1a271a94190314031432164304210b6a792b64296a276a076a194a1b291b260b2b982b3629362b13292b172b1a671a271a9414031b721432164b9b6a792b64296a276a194a1b291b2b982b362b13292b172b14391a671a271a941b72164b9b6a792b6a276a1947063a1b291b2b982b362b13292b172b1a671a271b721b6a792b6)) = box12269_10_gram13_run64 := by decide +kernel

private def box12269_10_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram13_run64.bind (run row12269Orientation.signs 32 0x90a4a0944063a9b2a0b290b2b982a271a241924140314321423092b64296a194a1b291b2b982b132b03292b172b1a271a94190314031432164304210b6a792b64296a276a076a194a1b291b260b2b982b3629362b13292b172b1a671a271a9414031b721432164b9b6a792b64296))).map Grid.toRows)
private def box12269_10_gram13_run96 : Option (Grid 12) := box12269_10_gram13_run96Rows.map Grid.ofRows
private theorem box12269_10_gram13_run96_eq : (box12269_10_gram13_run64.bind (run row12269Orientation.signs 32 0x90a4a0944063a9b2a0b290b2b982a271a241924140314321423092b64296a194a1b291b2b982b132b03292b172b1a271a94190314031432164304210b6a792b64296a276a076a194a1b291b260b2b982b3629362b13292b172b1a671a271a9414031b721432164b9b6a792b64296)) = box12269_10_gram13_run96 := by decide +kernel

private def box12269_10_gram13_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram13_run96.bind (run row12269Orientation.signs 23 0x90a4a0944063a9b2a0b290b2b982a271a241924140314321423092b64296a194a1b291b2b982b132b03292b172b1))).map Grid.toRows)
private def box12269_10_gram13_run128 : Option (Grid 12) := box12269_10_gram13_run128Rows.map Grid.ofRows
private theorem box12269_10_gram13_run128_eq : (box12269_10_gram13_run96.bind (run row12269Orientation.signs 23 0x90a4a0944063a9b2a0b290b2b982a271a241924140314321423092b64296a194a1b291b2b982b132b03292b172b1)) = box12269_10_gram13_run128 := by decide +kernel

private theorem box12269_10_gram13_run : box12269_10_gram9_right.bind (run row12269Orientation.signs 151 0x90a4a0944063a9b2a0b290b2b982a271a241924140314321423092b64296a194a1b291b2b982b132b03292b172b1a271a94190314031432164304210b6a792b64296a276a076a194a1b291b260b2b982b3629362b13292b172b1a671a271a9414031b721432164b9b6a792b64296a276a194a1b291b2b982b362b13292b172b14391a671a271a941b72164b9b6a792b6a276a1947063a1b291b2b982b362b13292b172b1a671a271b721b6a792b69286a276a19486b2a1b291b2b3629362b132a671a271b721b6a7a276a194a1b291b2b362b13292b1a671a271b721b6a7a276a194a1b291b2b362b13292b1a671a271b721b6a7a276a194a1b291b2b362b132a671a271b6a7a276a1b2b362a671a271b6a7a276a1b2b082b052a671b721a276726350638652b632653261326032) = box12269_10_gram13_run128 :=
  run_from_eq row12269Orientation.signs 32 119 0x90a4a0944063a9b2a0b290b2b982a271a241924140314321423092b64296a194a1b291b2b982b132b03292b172b1a271a94190314031432164304210b6a792b64296a276a076a194a1b291b260b2b982b3629362b13292b172b1a671a271a9414031b721432164b9b6a792b64296a276a194a1b291b2b982b362b13292b172b14391a671a271a941b72164b9b6a792b6a276a1947063a1b291b2b982b362b13292b172b1a671a271b721b6a792b69286a276a19486b2a1b291b2b3629362b132a671a271b721b6a7a276a194a1b291b2b362b13292b1a671a271b721b6a7a276a194a1b291b2b362b13292b1a671a271b721b6a7a276a194a1b291b2b362b132a671a271b6a7a276a1b2b362a671a271b6a7a276a1b2b082b052a671b721a276726350638652b632653261326032 box12269_10_gram13_run0_eq (run_from_eq row12269Orientation.signs 32 87 0x90a4a0944063a9b2a0b290b2b982a271a241924140314321423092b64296a194a1b291b2b982b132b03292b172b1a271a94190314031432164304210b6a792b64296a276a076a194a1b291b260b2b982b3629362b13292b172b1a671a271a9414031b721432164b9b6a792b64296a276a194a1b291b2b982b362b13292b172b14391a671a271a941b72164b9b6a792b6a276a1947063a1b291b2b982b362b13292b172b1a671a271b721b6a792b69286a276a19486b2a1b291b2b3629362b132a671a271b721b6a7a276a194a1b291b2b362b13292b1a671a271b721b6a7a276a194a1b291b2b362b13292b1a671 box12269_10_gram13_run32_eq (run_from_eq row12269Orientation.signs 32 55 0x90a4a0944063a9b2a0b290b2b982a271a241924140314321423092b64296a194a1b291b2b982b132b03292b172b1a271a94190314031432164304210b6a792b64296a276a076a194a1b291b260b2b982b3629362b13292b172b1a671a271a9414031b721432164b9b6a792b64296a276a194a1b291b2b982b362b13292b172b14391a671a271a941b72164b9b6a792b6a276a1947063a1b291b2b982b362b13292b172b1a671a271b721b6a792b6 box12269_10_gram13_run64_eq (run_from_eq row12269Orientation.signs 32 23 0x90a4a0944063a9b2a0b290b2b982a271a241924140314321423092b64296a194a1b291b2b982b132b03292b172b1a271a94190314031432164304210b6a792b64296a276a076a194a1b291b260b2b982b3629362b13292b172b1a671a271a9414031b721432164b9b6a792b64296 box12269_10_gram13_run96_eq (box12269_10_gram13_run128_eq))))

def box12269_10_gram13 : Tree 12 := .close 151 0x90a4a0944063a9b2a0b290b2b982a271a241924140314321423092b64296a194a1b291b2b982b132b03292b172b1a271a94190314031432164304210b6a792b64296a276a076a194a1b291b260b2b982b3629362b13292b172b1a671a271a9414031b721432164b9b6a792b64296a276a194a1b291b2b982b362b13292b172b14391a671a271a941b72164b9b6a792b6a276a1947063a1b291b2b982b362b13292b172b1a671a271b721b6a792b69286a276a19486b2a1b291b2b3629362b132a671a271b721b6a7a276a194a1b291b2b362b13292b1a671a271b721b6a7a276a194a1b291b2b362b13292b1a671a271b721b6a7a276a194a1b291b2b362b132a671a271b6a7a276a1b2b362a671a271b6a7a276a1b2b082b052a671b721a276726350638652b632653261326032
private theorem box12269_10_gram13_checked : box12269_10_gram13.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box12269_10_gram13_run (by decide +kernel)

def box12269_10_gram9 : Tree 12 := .split 2 0xa6716132 3 6 (47336463770565) box12269_10_gram10 box12269_10_gram13
private theorem box12269_10_gram9_checked : box12269_10_gram9.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box12269_10_gram9_run box12269_10_gram9_left_eq box12269_10_gram9_right_eq box12269_10_gram10_checked box12269_10_gram13_checked

private def box12269_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram8_right.bind (run row12269Orientation.signs 24 0xb6a7b721b132b362b6a7b721b132b362b6a7b721b082b132b063b362b6a76082b65286526532b7217263658286326032))).map Grid.toRows)
private def box12269_10_gram14_run0 : Option (Grid 12) := box12269_10_gram14_run0Rows.map Grid.ofRows
private theorem box12269_10_gram14_run0_eq : (box12269_10_gram8_right.bind (run row12269Orientation.signs 24 0xb6a7b721b132b362b6a7b721b132b362b6a7b721b082b132b063b362b6a76082b65286526532b7217263658286326032)) = box12269_10_gram14_run0 := by decide +kernel

private theorem box12269_10_gram14_run : box12269_10_gram8_right.bind (run row12269Orientation.signs 24 0xb6a7b721b132b362b6a7b721b132b362b6a7b721b082b132b063b362b6a76082b65286526532b7217263658286326032) = box12269_10_gram14_run0 :=
  box12269_10_gram14_run0_eq

private def box12269_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram14_run0 0 0 3 6 (93197953583196) false).map Grid.toRows)
private def box12269_10_gram14_left : Option (Grid 12) := box12269_10_gram14_leftRows.map Grid.ofRows
private theorem box12269_10_gram14_left_eq : splitChild? row12269Orientation.signs box12269_10_gram14_run0 0 0 3 6 (93197953583196) false = box12269_10_gram14_left := by decide +kernel

private def box12269_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram14_run0 0 0 3 6 (93197953583196) true).map Grid.toRows)
private def box12269_10_gram14_right : Option (Grid 12) := box12269_10_gram14_rightRows.map Grid.ofRows
private theorem box12269_10_gram14_right_eq : splitChild? row12269Orientation.signs box12269_10_gram14_run0 0 0 3 6 (93197953583196) true = box12269_10_gram14_right := by decide +kernel

private def box12269_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram14_left.bind (run row12269Orientation.signs 12 0xb372b362b721b321b6a7b172b1327132a6717263b3626132))).map Grid.toRows)
private def box12269_10_gram15_run0 : Option (Grid 12) := box12269_10_gram15_run0Rows.map Grid.ofRows
private theorem box12269_10_gram15_run0_eq : (box12269_10_gram14_left.bind (run row12269Orientation.signs 12 0xb372b362b721b321b6a7b172b1327132a6717263b3626132)) = box12269_10_gram15_run0 := by decide +kernel

private theorem box12269_10_gram15_run : box12269_10_gram14_left.bind (run row12269Orientation.signs 12 0xb372b362b721b321b6a7b172b1327132a6717263b3626132) = box12269_10_gram15_run0 :=
  box12269_10_gram15_run0_eq

def box12269_10_gram15 : Tree 12 := .close 12 0xb372b362b721b321b6a7b172b1327132a6717263b3626132
private theorem box12269_10_gram15_checked : box12269_10_gram15.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box12269_10_gram15_run (by decide +kernel)

private def box12269_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram14_right.bind (run row12269Orientation.signs 16 0xb172b132713272b1b120b076726370636082b362b1628652b632653261326032))).map Grid.toRows)
private def box12269_10_gram16_run0 : Option (Grid 12) := box12269_10_gram16_run0Rows.map Grid.ofRows
private theorem box12269_10_gram16_run0_eq : (box12269_10_gram14_right.bind (run row12269Orientation.signs 16 0xb172b132713272b1b120b076726370636082b362b1628652b632653261326032)) = box12269_10_gram16_run0 := by decide +kernel

private theorem box12269_10_gram16_run : box12269_10_gram14_right.bind (run row12269Orientation.signs 16 0xb172b132713272b1b120b076726370636082b362b1628652b632653261326032) = box12269_10_gram16_run0 :=
  box12269_10_gram16_run0_eq

def box12269_10_gram16 : Tree 12 := .close 16 0xb172b132713272b1b120b076726370636082b362b1628652b632653261326032
private theorem box12269_10_gram16_checked : box12269_10_gram16.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box12269_10_gram16_run (by decide +kernel)

def box12269_10_gram14 : Tree 12 := .split 24 0xb6a7b721b132b362b6a7b721b132b362b6a7b721b082b132b063b362b6a76082b65286526532b7217263658286326032 3 6 (93197953583196) box12269_10_gram15 box12269_10_gram16
private theorem box12269_10_gram14_checked : box12269_10_gram14.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box12269_10_gram14_run box12269_10_gram14_left_eq box12269_10_gram14_right_eq box12269_10_gram15_checked box12269_10_gram16_checked

def box12269_10_gram8 : Tree 12 := .split 27 0xb021a6717261213042103210a19491b2b132613292b121303210b18281322130321021303210613021303210b183b382813260322130 3 6 (70267208676881) box12269_10_gram9 box12269_10_gram14
private theorem box12269_10_gram8_checked : box12269_10_gram8.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box12269_10_gram8_run box12269_10_gram8_left_eq box12269_10_gram8_right_eq box12269_10_gram9_checked box12269_10_gram14_checked

def box12269_10_gram2 : Tree 12 := .split 15 0x32b8a2b5b285b65282b5b285658282b5b28582b5b28582b5b28582b5b285 2 3 (79537055310357) box12269_10_gram3 box12269_10_gram8
private theorem box12269_10_gram2_checked : box12269_10_gram2.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box12269_10_gram2_run box12269_10_gram2_left_eq box12269_10_gram2_right_eq box12269_10_gram3_checked box12269_10_gram8_checked

private theorem box12269_10_gram17_run : box12269_10_gram1_right.bind (run row12269Orientation.signs 0 0x0) = box12269_10_gram1_right :=
  run_from_zero row12269Orientation.signs 0 box12269_10_gram1_right

private def box12269_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram1_right 0 0 2 3 (89150401939056) false).map Grid.toRows)
private def box12269_10_gram17_left : Option (Grid 12) := box12269_10_gram17_leftRows.map Grid.ofRows
private theorem box12269_10_gram17_left_eq : splitChild? row12269Orientation.signs box12269_10_gram1_right 0 0 2 3 (89150401939056) false = box12269_10_gram17_left := by decide +kernel

private def box12269_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram1_right 0 0 2 3 (89150401939056) true).map Grid.toRows)
private def box12269_10_gram17_right : Option (Grid 12) := box12269_10_gram17_rightRows.map Grid.ofRows
private theorem box12269_10_gram17_right_eq : splitChild? row12269Orientation.signs box12269_10_gram1_right 0 0 2 3 (89150401939056) true = box12269_10_gram17_right := by decide +kernel

private theorem box12269_10_gram18_run : box12269_10_gram17_left.bind (run row12269Orientation.signs 0 0x0) = box12269_10_gram17_left :=
  run_from_zero row12269Orientation.signs 0 box12269_10_gram17_left

private def box12269_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram17_left 0 0 3 6 (70267208676881) false).map Grid.toRows)
private def box12269_10_gram18_left : Option (Grid 12) := box12269_10_gram18_leftRows.map Grid.ofRows
private theorem box12269_10_gram18_left_eq : splitChild? row12269Orientation.signs box12269_10_gram17_left 0 0 3 6 (70267208676881) false = box12269_10_gram18_left := by decide +kernel

private def box12269_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram17_left 0 0 3 6 (70267208676881) true).map Grid.toRows)
private def box12269_10_gram18_right : Option (Grid 12) := box12269_10_gram18_rightRows.map Grid.ofRows
private theorem box12269_10_gram18_right_eq : splitChild? row12269Orientation.signs box12269_10_gram17_left 0 0 3 6 (70267208676881) true = box12269_10_gram18_right := by decide +kernel

private theorem box12269_10_gram19_run : box12269_10_gram18_left.bind (run row12269Orientation.signs 0 0x0) = box12269_10_gram18_left :=
  run_from_zero row12269Orientation.signs 0 box12269_10_gram18_left

private def box12269_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram18_left 0 0 2 8 (-56778060745488) false).map Grid.toRows)
private def box12269_10_gram19_left : Option (Grid 12) := box12269_10_gram19_leftRows.map Grid.ofRows
private theorem box12269_10_gram19_left_eq : splitChild? row12269Orientation.signs box12269_10_gram18_left 0 0 2 8 (-56778060745488) false = box12269_10_gram19_left := by decide +kernel

private def box12269_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram18_left 0 0 2 8 (-56778060745488) true).map Grid.toRows)
private def box12269_10_gram19_right : Option (Grid 12) := box12269_10_gram19_rightRows.map Grid.ofRows
private theorem box12269_10_gram19_right_eq : splitChild? row12269Orientation.signs box12269_10_gram18_left 0 0 2 8 (-56778060745488) true = box12269_10_gram19_right := by decide +kernel

private theorem box12269_10_gram20_run : box12269_10_gram19_left.bind (run row12269Orientation.signs 0 0x0) = box12269_10_gram19_left :=
  run_from_zero row12269Orientation.signs 0 box12269_10_gram19_left

private def box12269_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram19_left 0 0 2 3 (56778060401653) false).map Grid.toRows)
private def box12269_10_gram20_left : Option (Grid 12) := box12269_10_gram20_leftRows.map Grid.ofRows
private theorem box12269_10_gram20_left_eq : splitChild? row12269Orientation.signs box12269_10_gram19_left 0 0 2 3 (56778060401653) false = box12269_10_gram20_left := by decide +kernel

private def box12269_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram19_left 0 0 2 3 (56778060401653) true).map Grid.toRows)
private def box12269_10_gram20_right : Option (Grid 12) := box12269_10_gram20_rightRows.map Grid.ofRows
private theorem box12269_10_gram20_right_eq : splitChild? row12269Orientation.signs box12269_10_gram19_left 0 0 2 3 (56778060401653) true = box12269_10_gram20_right := by decide +kernel

private def box12269_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram20_left.bind (run row12269Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12269_10_gram21_run0 : Option (Grid 12) := box12269_10_gram21_run0Rows.map Grid.ofRows
private theorem box12269_10_gram21_run0_eq : (box12269_10_gram20_left.bind (run row12269Orientation.signs 3 0x865286326532)) = box12269_10_gram21_run0 := by decide +kernel

private theorem box12269_10_gram21_run : box12269_10_gram20_left.bind (run row12269Orientation.signs 3 0x865286326532) = box12269_10_gram21_run0 :=
  box12269_10_gram21_run0_eq

def box12269_10_gram21 : Tree 12 := .close 3 0x865286326532
private theorem box12269_10_gram21_checked : box12269_10_gram21.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box12269_10_gram21_run (by decide +kernel)

private def box12269_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram20_right.bind (run row12269Orientation.signs 2 0x86526532))).map Grid.toRows)
private def box12269_10_gram22_run0 : Option (Grid 12) := box12269_10_gram22_run0Rows.map Grid.ofRows
private theorem box12269_10_gram22_run0_eq : (box12269_10_gram20_right.bind (run row12269Orientation.signs 2 0x86526532)) = box12269_10_gram22_run0 := by decide +kernel

private theorem box12269_10_gram22_run : box12269_10_gram20_right.bind (run row12269Orientation.signs 2 0x86526532) = box12269_10_gram22_run0 :=
  box12269_10_gram22_run0_eq

private def box12269_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram22_run0 0 0 3 6 (47336463770565) false).map Grid.toRows)
private def box12269_10_gram22_left : Option (Grid 12) := box12269_10_gram22_leftRows.map Grid.ofRows
private theorem box12269_10_gram22_left_eq : splitChild? row12269Orientation.signs box12269_10_gram22_run0 0 0 3 6 (47336463770565) false = box12269_10_gram22_left := by decide +kernel

private def box12269_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram22_run0 0 0 3 6 (47336463770565) true).map Grid.toRows)
private def box12269_10_gram22_right : Option (Grid 12) := box12269_10_gram22_rightRows.map Grid.ofRows
private theorem box12269_10_gram22_right_eq : splitChild? row12269Orientation.signs box12269_10_gram22_run0 0 0 3 6 (47336463770565) true = box12269_10_gram22_right := by decide +kernel

private theorem box12269_10_gram23_run : box12269_10_gram22_left.bind (run row12269Orientation.signs 0 0x0) = box12269_10_gram22_left :=
  run_from_zero row12269Orientation.signs 0 box12269_10_gram22_left

private def box12269_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram22_left 0 0 2 8 (-72964231686107) false).map Grid.toRows)
private def box12269_10_gram23_left : Option (Grid 12) := box12269_10_gram23_leftRows.map Grid.ofRows
private theorem box12269_10_gram23_left_eq : splitChild? row12269Orientation.signs box12269_10_gram22_left 0 0 2 8 (-72964231686107) false = box12269_10_gram23_left := by decide +kernel

private def box12269_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram22_left 0 0 2 8 (-72964231686107) true).map Grid.toRows)
private def box12269_10_gram23_right : Option (Grid 12) := box12269_10_gram23_rightRows.map Grid.ofRows
private theorem box12269_10_gram23_right_eq : splitChild? row12269Orientation.signs box12269_10_gram22_left 0 0 2 8 (-72964231686107) true = box12269_10_gram23_right := by decide +kernel

private def box12269_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram23_left.bind (run row12269Orientation.signs 20 0x84318421432142b942969286927672638163618281326132213064b93286b685b285658263828632))).map Grid.toRows)
private def box12269_10_gram24_run0 : Option (Grid 12) := box12269_10_gram24_run0Rows.map Grid.ofRows
private theorem box12269_10_gram24_run0_eq : (box12269_10_gram23_left.bind (run row12269Orientation.signs 20 0x84318421432142b942969286927672638163618281326132213064b93286b685b285658263828632)) = box12269_10_gram24_run0 := by decide +kernel

private theorem box12269_10_gram24_run : box12269_10_gram23_left.bind (run row12269Orientation.signs 20 0x84318421432142b942969286927672638163618281326132213064b93286b685b285658263828632) = box12269_10_gram24_run0 :=
  box12269_10_gram24_run0_eq

def box12269_10_gram24 : Tree 12 := .close 20 0x84318421432142b942969286927672638163618281326132213064b93286b685b285658263828632
private theorem box12269_10_gram24_checked : box12269_10_gram24.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box12269_10_gram24_run (by decide +kernel)

private def box12269_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram23_right.bind (run row12269Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12269_10_gram25_run0 : Option (Grid 12) := box12269_10_gram25_run0Rows.map Grid.ofRows
private theorem box12269_10_gram25_run0_eq : (box12269_10_gram23_right.bind (run row12269Orientation.signs 1 0x8632)) = box12269_10_gram25_run0 := by decide +kernel

private theorem box12269_10_gram25_run : box12269_10_gram23_right.bind (run row12269Orientation.signs 1 0x8632) = box12269_10_gram25_run0 :=
  box12269_10_gram25_run0_eq

def box12269_10_gram25 : Tree 12 := .close 1 0x8632
private theorem box12269_10_gram25_checked : box12269_10_gram25.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box12269_10_gram25_run (by decide +kernel)

def box12269_10_gram23 : Tree 12 := .split 0 0x0 2 8 (-72964231686107) box12269_10_gram24 box12269_10_gram25
private theorem box12269_10_gram23_checked : box12269_10_gram23.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box12269_10_gram23_run box12269_10_gram23_left_eq box12269_10_gram23_right_eq box12269_10_gram24_checked box12269_10_gram25_checked

private def box12269_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram22_right.bind (run row12269Orientation.signs 5 0x82636382865286326532))).map Grid.toRows)
private def box12269_10_gram26_run0 : Option (Grid 12) := box12269_10_gram26_run0Rows.map Grid.ofRows
private theorem box12269_10_gram26_run0_eq : (box12269_10_gram22_right.bind (run row12269Orientation.signs 5 0x82636382865286326532)) = box12269_10_gram26_run0 := by decide +kernel

private theorem box12269_10_gram26_run : box12269_10_gram22_right.bind (run row12269Orientation.signs 5 0x82636382865286326532) = box12269_10_gram26_run0 :=
  box12269_10_gram26_run0_eq

def box12269_10_gram26 : Tree 12 := .close 5 0x82636382865286326532
private theorem box12269_10_gram26_checked : box12269_10_gram26.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box12269_10_gram26_run (by decide +kernel)

def box12269_10_gram22 : Tree 12 := .split 2 0x86526532 3 6 (47336463770565) box12269_10_gram23 box12269_10_gram26
private theorem box12269_10_gram22_checked : box12269_10_gram22.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box12269_10_gram22_run box12269_10_gram22_left_eq box12269_10_gram22_right_eq box12269_10_gram23_checked box12269_10_gram26_checked

def box12269_10_gram20 : Tree 12 := .split 0 0x0 2 3 (56778060401653) box12269_10_gram21 box12269_10_gram22
private theorem box12269_10_gram20_checked : box12269_10_gram20.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box12269_10_gram20_run box12269_10_gram20_left_eq box12269_10_gram20_right_eq box12269_10_gram21_checked box12269_10_gram22_checked

private def box12269_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram19_right.bind (run row12269Orientation.signs 4 0x5362635265828632))).map Grid.toRows)
private def box12269_10_gram27_run0 : Option (Grid 12) := box12269_10_gram27_run0Rows.map Grid.ofRows
private theorem box12269_10_gram27_run0_eq : (box12269_10_gram19_right.bind (run row12269Orientation.signs 4 0x5362635265828632)) = box12269_10_gram27_run0 := by decide +kernel

private theorem box12269_10_gram27_run : box12269_10_gram19_right.bind (run row12269Orientation.signs 4 0x5362635265828632) = box12269_10_gram27_run0 :=
  box12269_10_gram27_run0_eq

def box12269_10_gram27 : Tree 12 := .close 4 0x5362635265828632
private theorem box12269_10_gram27_checked : box12269_10_gram27.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box12269_10_gram27_run (by decide +kernel)

def box12269_10_gram19 : Tree 12 := .split 0 0x0 2 8 (-56778060745488) box12269_10_gram20 box12269_10_gram27
private theorem box12269_10_gram19_checked : box12269_10_gram19.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box12269_10_gram19_run box12269_10_gram19_left_eq box12269_10_gram19_right_eq box12269_10_gram20_checked box12269_10_gram27_checked

private def box12269_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram18_right.bind (run row12269Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12269_10_gram28_run0 : Option (Grid 12) := box12269_10_gram28_run0Rows.map Grid.ofRows
private theorem box12269_10_gram28_run0_eq : (box12269_10_gram18_right.bind (run row12269Orientation.signs 2 0x61306032)) = box12269_10_gram28_run0 := by decide +kernel

private theorem box12269_10_gram28_run : box12269_10_gram18_right.bind (run row12269Orientation.signs 2 0x61306032) = box12269_10_gram28_run0 :=
  box12269_10_gram28_run0_eq

private def box12269_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram28_run0 0 0 2 8 (-56778060745488) false).map Grid.toRows)
private def box12269_10_gram28_left : Option (Grid 12) := box12269_10_gram28_leftRows.map Grid.ofRows
private theorem box12269_10_gram28_left_eq : splitChild? row12269Orientation.signs box12269_10_gram28_run0 0 0 2 8 (-56778060745488) false = box12269_10_gram28_left := by decide +kernel

private def box12269_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram28_run0 0 0 2 8 (-56778060745488) true).map Grid.toRows)
private def box12269_10_gram28_right : Option (Grid 12) := box12269_10_gram28_rightRows.map Grid.ofRows
private theorem box12269_10_gram28_right_eq : splitChild? row12269Orientation.signs box12269_10_gram28_run0 0 0 2 8 (-56778060745488) true = box12269_10_gram28_right := by decide +kernel

private def box12269_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram28_left.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_10_gram29_run0 : Option (Grid 12) := box12269_10_gram29_run0Rows.map Grid.ofRows
private theorem box12269_10_gram29_run0_eq : (box12269_10_gram28_left.bind (run row12269Orientation.signs 1 0xb285)) = box12269_10_gram29_run0 := by decide +kernel

private theorem box12269_10_gram29_run : box12269_10_gram28_left.bind (run row12269Orientation.signs 1 0xb285) = box12269_10_gram29_run0 :=
  box12269_10_gram29_run0_eq

private def box12269_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram29_run0 0 0 2 3 (56778060401653) false).map Grid.toRows)
private def box12269_10_gram29_left : Option (Grid 12) := box12269_10_gram29_leftRows.map Grid.ofRows
private theorem box12269_10_gram29_left_eq : splitChild? row12269Orientation.signs box12269_10_gram29_run0 0 0 2 3 (56778060401653) false = box12269_10_gram29_left := by decide +kernel

private def box12269_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram29_run0 0 0 2 3 (56778060401653) true).map Grid.toRows)
private def box12269_10_gram29_right : Option (Grid 12) := box12269_10_gram29_rightRows.map Grid.ofRows
private theorem box12269_10_gram29_right_eq : splitChild? row12269Orientation.signs box12269_10_gram29_run0 0 0 2 3 (56778060401653) true = box12269_10_gram29_right := by decide +kernel

private def box12269_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram29_left.bind (run row12269Orientation.signs 6 0xb632b620b683b083b382b032))).map Grid.toRows)
private def box12269_10_gram30_run0 : Option (Grid 12) := box12269_10_gram30_run0Rows.map Grid.ofRows
private theorem box12269_10_gram30_run0_eq : (box12269_10_gram29_left.bind (run row12269Orientation.signs 6 0xb632b620b683b083b382b032)) = box12269_10_gram30_run0 := by decide +kernel

private theorem box12269_10_gram30_run : box12269_10_gram29_left.bind (run row12269Orientation.signs 6 0xb632b620b683b083b382b032) = box12269_10_gram30_run0 :=
  box12269_10_gram30_run0_eq

def box12269_10_gram30 : Tree 12 := .close 6 0xb632b620b683b083b382b032
private theorem box12269_10_gram30_checked : box12269_10_gram30.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box12269_10_gram30_run (by decide +kernel)

private def box12269_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram29_right.bind (run row12269Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12269_10_gram31_run0 : Option (Grid 12) := box12269_10_gram31_run0Rows.map Grid.ofRows
private theorem box12269_10_gram31_run0_eq : (box12269_10_gram29_right.bind (run row12269Orientation.signs 1 0x2130)) = box12269_10_gram31_run0 := by decide +kernel

private theorem box12269_10_gram31_run : box12269_10_gram29_right.bind (run row12269Orientation.signs 1 0x2130) = box12269_10_gram31_run0 :=
  box12269_10_gram31_run0_eq

private def box12269_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram31_run0 0 0 3 6 (93197953583196) false).map Grid.toRows)
private def box12269_10_gram31_left : Option (Grid 12) := box12269_10_gram31_leftRows.map Grid.ofRows
private theorem box12269_10_gram31_left_eq : splitChild? row12269Orientation.signs box12269_10_gram31_run0 0 0 3 6 (93197953583196) false = box12269_10_gram31_left := by decide +kernel

private def box12269_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram31_run0 0 0 3 6 (93197953583196) true).map Grid.toRows)
private def box12269_10_gram31_right : Option (Grid 12) := box12269_10_gram31_rightRows.map Grid.ofRows
private theorem box12269_10_gram31_right_eq : splitChild? row12269Orientation.signs box12269_10_gram31_run0 0 0 3 6 (93197953583196) true = box12269_10_gram31_right := by decide +kernel

private def box12269_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram31_left.bind (run row12269Orientation.signs 19 0x728387638753756253628652653275b865828673b782b7218721876372638163b18286326132))).map Grid.toRows)
private def box12269_10_gram32_run0 : Option (Grid 12) := box12269_10_gram32_run0Rows.map Grid.ofRows
private theorem box12269_10_gram32_run0_eq : (box12269_10_gram31_left.bind (run row12269Orientation.signs 19 0x728387638753756253628652653275b865828673b782b7218721876372638163b18286326132)) = box12269_10_gram32_run0 := by decide +kernel

private theorem box12269_10_gram32_run : box12269_10_gram31_left.bind (run row12269Orientation.signs 19 0x728387638753756253628652653275b865828673b782b7218721876372638163b18286326132) = box12269_10_gram32_run0 :=
  box12269_10_gram32_run0_eq

def box12269_10_gram32 : Tree 12 := .close 19 0x728387638753756253628652653275b865828673b782b7218721876372638163b18286326132
private theorem box12269_10_gram32_checked : box12269_10_gram32.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box12269_10_gram32_run (by decide +kernel)

private def box12269_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram31_right.bind (run row12269Orientation.signs 14 0x3276728387b2872172b8b78281727132b721872187637263b1828632))).map Grid.toRows)
private def box12269_10_gram33_run0 : Option (Grid 12) := box12269_10_gram33_run0Rows.map Grid.ofRows
private theorem box12269_10_gram33_run0_eq : (box12269_10_gram31_right.bind (run row12269Orientation.signs 14 0x3276728387b2872172b8b78281727132b721872187637263b1828632)) = box12269_10_gram33_run0 := by decide +kernel

private theorem box12269_10_gram33_run : box12269_10_gram31_right.bind (run row12269Orientation.signs 14 0x3276728387b2872172b8b78281727132b721872187637263b1828632) = box12269_10_gram33_run0 :=
  box12269_10_gram33_run0_eq

def box12269_10_gram33 : Tree 12 := .close 14 0x3276728387b2872172b8b78281727132b721872187637263b1828632
private theorem box12269_10_gram33_checked : box12269_10_gram33.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box12269_10_gram33_run (by decide +kernel)

def box12269_10_gram31 : Tree 12 := .split 1 0x2130 3 6 (93197953583196) box12269_10_gram32 box12269_10_gram33
private theorem box12269_10_gram31_checked : box12269_10_gram31.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box12269_10_gram31_run box12269_10_gram31_left_eq box12269_10_gram31_right_eq box12269_10_gram32_checked box12269_10_gram33_checked

def box12269_10_gram29 : Tree 12 := .split 1 0xb285 2 3 (56778060401653) box12269_10_gram30 box12269_10_gram31
private theorem box12269_10_gram29_checked : box12269_10_gram29.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box12269_10_gram29_run box12269_10_gram29_left_eq box12269_10_gram29_right_eq box12269_10_gram30_checked box12269_10_gram31_checked

private def box12269_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram28_right.bind (run row12269Orientation.signs 2 0x50626582))).map Grid.toRows)
private def box12269_10_gram34_run0 : Option (Grid 12) := box12269_10_gram34_run0Rows.map Grid.ofRows
private theorem box12269_10_gram34_run0_eq : (box12269_10_gram28_right.bind (run row12269Orientation.signs 2 0x50626582)) = box12269_10_gram34_run0 := by decide +kernel

private theorem box12269_10_gram34_run : box12269_10_gram28_right.bind (run row12269Orientation.signs 2 0x50626582) = box12269_10_gram34_run0 :=
  box12269_10_gram34_run0_eq

private def box12269_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram34_run0 0 0 2 3 (56778060401653) false).map Grid.toRows)
private def box12269_10_gram34_left : Option (Grid 12) := box12269_10_gram34_leftRows.map Grid.ofRows
private theorem box12269_10_gram34_left_eq : splitChild? row12269Orientation.signs box12269_10_gram34_run0 0 0 2 3 (56778060401653) false = box12269_10_gram34_left := by decide +kernel

private def box12269_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram34_run0 0 0 2 3 (56778060401653) true).map Grid.toRows)
private def box12269_10_gram34_right : Option (Grid 12) := box12269_10_gram34_rightRows.map Grid.ofRows
private theorem box12269_10_gram34_right_eq : splitChild? row12269Orientation.signs box12269_10_gram34_run0 0 0 2 3 (56778060401653) true = box12269_10_gram34_right := by decide +kernel

private def box12269_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram34_left.bind (run row12269Orientation.signs 5 0x80626052863265326032))).map Grid.toRows)
private def box12269_10_gram35_run0 : Option (Grid 12) := box12269_10_gram35_run0Rows.map Grid.ofRows
private theorem box12269_10_gram35_run0_eq : (box12269_10_gram34_left.bind (run row12269Orientation.signs 5 0x80626052863265326032)) = box12269_10_gram35_run0 := by decide +kernel

private theorem box12269_10_gram35_run : box12269_10_gram34_left.bind (run row12269Orientation.signs 5 0x80626052863265326032) = box12269_10_gram35_run0 :=
  box12269_10_gram35_run0_eq

def box12269_10_gram35 : Tree 12 := .close 5 0x80626052863265326032
private theorem box12269_10_gram35_checked : box12269_10_gram35.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box12269_10_gram35_run (by decide +kernel)

private def box12269_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram34_right.bind (run row12269Orientation.signs 6 0x816361828632813261322130))).map Grid.toRows)
private def box12269_10_gram36_run0 : Option (Grid 12) := box12269_10_gram36_run0Rows.map Grid.ofRows
private theorem box12269_10_gram36_run0_eq : (box12269_10_gram34_right.bind (run row12269Orientation.signs 6 0x816361828632813261322130)) = box12269_10_gram36_run0 := by decide +kernel

private theorem box12269_10_gram36_run : box12269_10_gram34_right.bind (run row12269Orientation.signs 6 0x816361828632813261322130) = box12269_10_gram36_run0 :=
  box12269_10_gram36_run0_eq

def box12269_10_gram36 : Tree 12 := .close 6 0x816361828632813261322130
private theorem box12269_10_gram36_checked : box12269_10_gram36.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box12269_10_gram36_run (by decide +kernel)

def box12269_10_gram34 : Tree 12 := .split 2 0x50626582 2 3 (56778060401653) box12269_10_gram35 box12269_10_gram36
private theorem box12269_10_gram34_checked : box12269_10_gram34.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box12269_10_gram34_run box12269_10_gram34_left_eq box12269_10_gram34_right_eq box12269_10_gram35_checked box12269_10_gram36_checked

def box12269_10_gram28 : Tree 12 := .split 2 0x61306032 2 8 (-56778060745488) box12269_10_gram29 box12269_10_gram34
private theorem box12269_10_gram28_checked : box12269_10_gram28.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box12269_10_gram28_run box12269_10_gram28_left_eq box12269_10_gram28_right_eq box12269_10_gram29_checked box12269_10_gram34_checked

def box12269_10_gram18 : Tree 12 := .split 0 0x0 3 6 (70267208676881) box12269_10_gram19 box12269_10_gram28
private theorem box12269_10_gram18_checked : box12269_10_gram18.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box12269_10_gram18_run box12269_10_gram18_left_eq box12269_10_gram18_right_eq box12269_10_gram19_checked box12269_10_gram28_checked

private def box12269_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram17_right.bind (run row12269Orientation.signs 11 0x21303210213032102130321061302130321060322130))).map Grid.toRows)
private def box12269_10_gram37_run0 : Option (Grid 12) := box12269_10_gram37_run0Rows.map Grid.ofRows
private theorem box12269_10_gram37_run0_eq : (box12269_10_gram17_right.bind (run row12269Orientation.signs 11 0x21303210213032102130321061302130321060322130)) = box12269_10_gram37_run0 := by decide +kernel

private theorem box12269_10_gram37_run : box12269_10_gram17_right.bind (run row12269Orientation.signs 11 0x21303210213032102130321061302130321060322130) = box12269_10_gram37_run0 :=
  box12269_10_gram37_run0_eq

private def box12269_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram37_run0 0 0 3 6 (70267208676881) false).map Grid.toRows)
private def box12269_10_gram37_left : Option (Grid 12) := box12269_10_gram37_leftRows.map Grid.ofRows
private theorem box12269_10_gram37_left_eq : splitChild? row12269Orientation.signs box12269_10_gram37_run0 0 0 3 6 (70267208676881) false = box12269_10_gram37_left := by decide +kernel

private def box12269_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram37_run0 0 0 3 6 (70267208676881) true).map Grid.toRows)
private def box12269_10_gram37_right : Option (Grid 12) := box12269_10_gram37_rightRows.map Grid.ofRows
private theorem box12269_10_gram37_right_eq : splitChild? row12269Orientation.signs box12269_10_gram37_run0 0 0 3 6 (70267208676881) true = box12269_10_gram37_right := by decide +kernel

private def box12269_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram37_left.bind (run row12269Orientation.signs 8 0xb1525132a67151205063653261326032))).map Grid.toRows)
private def box12269_10_gram38_run0 : Option (Grid 12) := box12269_10_gram38_run0Rows.map Grid.ofRows
private theorem box12269_10_gram38_run0_eq : (box12269_10_gram37_left.bind (run row12269Orientation.signs 8 0xb1525132a67151205063653261326032)) = box12269_10_gram38_run0 := by decide +kernel

private theorem box12269_10_gram38_run : box12269_10_gram37_left.bind (run row12269Orientation.signs 8 0xb1525132a67151205063653261326032) = box12269_10_gram38_run0 :=
  box12269_10_gram38_run0_eq

private def box12269_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram38_run0 0 0 2 8 (-56778060745488) false).map Grid.toRows)
private def box12269_10_gram38_left : Option (Grid 12) := box12269_10_gram38_leftRows.map Grid.ofRows
private theorem box12269_10_gram38_left_eq : splitChild? row12269Orientation.signs box12269_10_gram38_run0 0 0 2 8 (-56778060745488) false = box12269_10_gram38_left := by decide +kernel

private def box12269_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram38_run0 0 0 2 8 (-56778060745488) true).map Grid.toRows)
private def box12269_10_gram38_right : Option (Grid 12) := box12269_10_gram38_rightRows.map Grid.ofRows
private theorem box12269_10_gram38_right_eq : splitChild? row12269Orientation.signs box12269_10_gram38_run0 0 0 2 8 (-56778060745488) true = box12269_10_gram38_right := by decide +kernel

private def box12269_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram38_left.bind (run row12269Orientation.signs 2 0xb685b285))).map Grid.toRows)
private def box12269_10_gram39_run0 : Option (Grid 12) := box12269_10_gram39_run0Rows.map Grid.ofRows
private theorem box12269_10_gram39_run0_eq : (box12269_10_gram38_left.bind (run row12269Orientation.signs 2 0xb685b285)) = box12269_10_gram39_run0 := by decide +kernel

private theorem box12269_10_gram39_run : box12269_10_gram38_left.bind (run row12269Orientation.signs 2 0xb685b285) = box12269_10_gram39_run0 :=
  box12269_10_gram39_run0_eq

private def box12269_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram39_run0 0 0 3 6 (47336463770565) false).map Grid.toRows)
private def box12269_10_gram39_left : Option (Grid 12) := box12269_10_gram39_leftRows.map Grid.ofRows
private theorem box12269_10_gram39_left_eq : splitChild? row12269Orientation.signs box12269_10_gram39_run0 0 0 3 6 (47336463770565) false = box12269_10_gram39_left := by decide +kernel

private def box12269_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram39_run0 0 0 3 6 (47336463770565) true).map Grid.toRows)
private def box12269_10_gram39_right : Option (Grid 12) := box12269_10_gram39_rightRows.map Grid.ofRows
private theorem box12269_10_gram39_right_eq : splitChild? row12269Orientation.signs box12269_10_gram39_run0 0 0 3 6 (47336463770565) true = box12269_10_gram39_right := by decide +kernel

private def box12269_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram39_left.bind (run row12269Orientation.signs 5 0xa276a671927672636132))).map Grid.toRows)
private def box12269_10_gram40_run0 : Option (Grid 12) := box12269_10_gram40_run0Rows.map Grid.ofRows
private theorem box12269_10_gram40_run0_eq : (box12269_10_gram39_left.bind (run row12269Orientation.signs 5 0xa276a671927672636132)) = box12269_10_gram40_run0 := by decide +kernel

private theorem box12269_10_gram40_run : box12269_10_gram39_left.bind (run row12269Orientation.signs 5 0xa276a671927672636132) = box12269_10_gram40_run0 :=
  box12269_10_gram40_run0_eq

private def box12269_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram40_run0 0 0 2 8 (-72964231686107) false).map Grid.toRows)
private def box12269_10_gram40_left : Option (Grid 12) := box12269_10_gram40_leftRows.map Grid.ofRows
private theorem box12269_10_gram40_left_eq : splitChild? row12269Orientation.signs box12269_10_gram40_run0 0 0 2 8 (-72964231686107) false = box12269_10_gram40_left := by decide +kernel

private def box12269_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram40_run0 0 0 2 8 (-72964231686107) true).map Grid.toRows)
private def box12269_10_gram40_right : Option (Grid 12) := box12269_10_gram40_rightRows.map Grid.ofRows
private theorem box12269_10_gram40_right_eq : splitChild? row12269Orientation.signs box12269_10_gram40_run0 0 0 2 8 (-72964231686107) true = box12269_10_gram40_right := by decide +kernel

private def box12269_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram40_left.bind (run row12269Orientation.signs 20 0x61a4a194a6b3a9b2a2b1a271a32164b9b6a7a1b2b382b6329281b721b321b285a194b18291828132))).map Grid.toRows)
private def box12269_10_gram41_run0 : Option (Grid 12) := box12269_10_gram41_run0Rows.map Grid.ofRows
private theorem box12269_10_gram41_run0_eq : (box12269_10_gram40_left.bind (run row12269Orientation.signs 20 0x61a4a194a6b3a9b2a2b1a271a32164b9b6a7a1b2b382b6329281b721b321b285a194b18291828132)) = box12269_10_gram41_run0 := by decide +kernel

private theorem box12269_10_gram41_run : box12269_10_gram40_left.bind (run row12269Orientation.signs 20 0x61a4a194a6b3a9b2a2b1a271a32164b9b6a7a1b2b382b6329281b721b321b285a194b18291828132) = box12269_10_gram41_run0 :=
  box12269_10_gram41_run0_eq

def box12269_10_gram41 : Tree 12 := .close 20 0x61a4a194a6b3a9b2a2b1a271a32164b9b6a7a1b2b382b6329281b721b321b285a194b18291828132
private theorem box12269_10_gram41_checked : box12269_10_gram41.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram40_left = true :=
  Tree.checkToFrom_close_eq box12269_10_gram41_run (by decide +kernel)

private def box12269_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram40_right.bind (run row12269Orientation.signs 28 0x21969286927691a47263a9b2a1b26382b182918297628632a2b19281a2769276b285a19461839763726381636382b1829182618286528132))).map Grid.toRows)
private def box12269_10_gram42_run0 : Option (Grid 12) := box12269_10_gram42_run0Rows.map Grid.ofRows
private theorem box12269_10_gram42_run0_eq : (box12269_10_gram40_right.bind (run row12269Orientation.signs 28 0x21969286927691a47263a9b2a1b26382b182918297628632a2b19281a2769276b285a19461839763726381636382b1829182618286528132)) = box12269_10_gram42_run0 := by decide +kernel

private theorem box12269_10_gram42_run : box12269_10_gram40_right.bind (run row12269Orientation.signs 28 0x21969286927691a47263a9b2a1b26382b182918297628632a2b19281a2769276b285a19461839763726381636382b1829182618286528132) = box12269_10_gram42_run0 :=
  box12269_10_gram42_run0_eq

def box12269_10_gram42 : Tree 12 := .close 28 0x21969286927691a47263a9b2a1b26382b182918297628632a2b19281a2769276b285a19461839763726381636382b1829182618286528132
private theorem box12269_10_gram42_checked : box12269_10_gram42.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box12269_10_gram42_run (by decide +kernel)

def box12269_10_gram40 : Tree 12 := .split 5 0xa276a671927672636132 2 8 (-72964231686107) box12269_10_gram41 box12269_10_gram42
private theorem box12269_10_gram40_checked : box12269_10_gram40.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram39_left = true :=
  Tree.checkToFrom_split_eq box12269_10_gram40_run box12269_10_gram40_left_eq box12269_10_gram40_right_eq box12269_10_gram41_checked box12269_10_gram42_checked

private def box12269_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram39_right.bind (run row12269Orientation.signs 32 0xa194a9b2a1b292b1a251a941a521a5b8b196a194a8b291b2a271a941a8b792b6a1948763a1b291b2b16292b1b7218721b6a7a276b132a671b721a1b2b362b162a271b6a7a276a671b721a1b2b1827132a271a27672638163b65265326132))).map Grid.toRows)
private def box12269_10_gram43_run0 : Option (Grid 12) := box12269_10_gram43_run0Rows.map Grid.ofRows
private theorem box12269_10_gram43_run0_eq : (box12269_10_gram39_right.bind (run row12269Orientation.signs 32 0xa194a9b2a1b292b1a251a941a521a5b8b196a194a8b291b2a271a941a8b792b6a1948763a1b291b2b16292b1b7218721b6a7a276b132a671b721a1b2b362b162a271b6a7a276a671b721a1b2b1827132a271a27672638163b65265326132)) = box12269_10_gram43_run0 := by decide +kernel

private def box12269_10_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram43_run0.bind (run row12269Orientation.signs 15 0xa194a9b2a1b292b1a251a941a521a5b8b196a194a8b291b2a271a941a8b7))).map Grid.toRows)
private def box12269_10_gram43_run32 : Option (Grid 12) := box12269_10_gram43_run32Rows.map Grid.ofRows
private theorem box12269_10_gram43_run32_eq : (box12269_10_gram43_run0.bind (run row12269Orientation.signs 15 0xa194a9b2a1b292b1a251a941a521a5b8b196a194a8b291b2a271a941a8b7)) = box12269_10_gram43_run32 := by decide +kernel

private theorem box12269_10_gram43_run : box12269_10_gram39_right.bind (run row12269Orientation.signs 47 0xa194a9b2a1b292b1a251a941a521a5b8b196a194a8b291b2a271a941a8b792b6a1948763a1b291b2b16292b1b7218721b6a7a276b132a671b721a1b2b362b162a271b6a7a276a671b721a1b2b1827132a271a27672638163b65265326132) = box12269_10_gram43_run32 :=
  run_from_eq row12269Orientation.signs 32 15 0xa194a9b2a1b292b1a251a941a521a5b8b196a194a8b291b2a271a941a8b792b6a1948763a1b291b2b16292b1b7218721b6a7a276b132a671b721a1b2b362b162a271b6a7a276a671b721a1b2b1827132a271a27672638163b65265326132 box12269_10_gram43_run0_eq (box12269_10_gram43_run32_eq)

def box12269_10_gram43 : Tree 12 := .close 47 0xa194a9b2a1b292b1a251a941a521a5b8b196a194a8b291b2a271a941a8b792b6a1948763a1b291b2b16292b1b7218721b6a7a276b132a671b721a1b2b362b162a271b6a7a276a671b721a1b2b1827132a271a27672638163b65265326132
private theorem box12269_10_gram43_checked : box12269_10_gram43.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box12269_10_gram43_run (by decide +kernel)

def box12269_10_gram39 : Tree 12 := .split 2 0xb685b285 3 6 (47336463770565) box12269_10_gram40 box12269_10_gram43
private theorem box12269_10_gram39_checked : box12269_10_gram39.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box12269_10_gram39_run box12269_10_gram39_left_eq box12269_10_gram39_right_eq box12269_10_gram40_checked box12269_10_gram43_checked

private def box12269_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram38_right.bind (run row12269Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12269_10_gram44_run0 : Option (Grid 12) := box12269_10_gram44_run0Rows.map Grid.ofRows
private theorem box12269_10_gram44_run0_eq : (box12269_10_gram38_right.bind (run row12269Orientation.signs 2 0x86528632)) = box12269_10_gram44_run0 := by decide +kernel

private theorem box12269_10_gram44_run : box12269_10_gram38_right.bind (run row12269Orientation.signs 2 0x86528632) = box12269_10_gram44_run0 :=
  box12269_10_gram44_run0_eq

def box12269_10_gram44 : Tree 12 := .close 2 0x86528632
private theorem box12269_10_gram44_checked : box12269_10_gram44.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box12269_10_gram44_run (by decide +kernel)

def box12269_10_gram38 : Tree 12 := .split 8 0xb1525132a67151205063653261326032 2 8 (-56778060745488) box12269_10_gram39 box12269_10_gram44
private theorem box12269_10_gram38_checked : box12269_10_gram38.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram37_left = true :=
  Tree.checkToFrom_split_eq box12269_10_gram38_run box12269_10_gram38_left_eq box12269_10_gram38_right_eq box12269_10_gram39_checked box12269_10_gram44_checked

private def box12269_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram37_right.bind (run row12269Orientation.signs 3 0xa67161326032))).map Grid.toRows)
private def box12269_10_gram45_run0 : Option (Grid 12) := box12269_10_gram45_run0Rows.map Grid.ofRows
private theorem box12269_10_gram45_run0_eq : (box12269_10_gram37_right.bind (run row12269Orientation.signs 3 0xa67161326032)) = box12269_10_gram45_run0 := by decide +kernel

private theorem box12269_10_gram45_run : box12269_10_gram37_right.bind (run row12269Orientation.signs 3 0xa67161326032) = box12269_10_gram45_run0 :=
  box12269_10_gram45_run0_eq

private def box12269_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram45_run0 0 0 2 8 (-56778060745488) false).map Grid.toRows)
private def box12269_10_gram45_left : Option (Grid 12) := box12269_10_gram45_leftRows.map Grid.ofRows
private theorem box12269_10_gram45_left_eq : splitChild? row12269Orientation.signs box12269_10_gram45_run0 0 0 2 8 (-56778060745488) false = box12269_10_gram45_left := by decide +kernel

private def box12269_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram45_run0 0 0 2 8 (-56778060745488) true).map Grid.toRows)
private def box12269_10_gram45_right : Option (Grid 12) := box12269_10_gram45_rightRows.map Grid.ofRows
private theorem box12269_10_gram45_right_eq : splitChild? row12269Orientation.signs box12269_10_gram45_run0 0 0 2 8 (-56778060745488) true = box12269_10_gram45_right := by decide +kernel

private def box12269_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram45_left.bind (run row12269Orientation.signs 6 0xb1836582b38281628630b285))).map Grid.toRows)
private def box12269_10_gram46_run0 : Option (Grid 12) := box12269_10_gram46_run0Rows.map Grid.ofRows
private theorem box12269_10_gram46_run0_eq : (box12269_10_gram45_left.bind (run row12269Orientation.signs 6 0xb1836582b38281628630b285)) = box12269_10_gram46_run0 := by decide +kernel

private theorem box12269_10_gram46_run : box12269_10_gram45_left.bind (run row12269Orientation.signs 6 0xb1836582b38281628630b285) = box12269_10_gram46_run0 :=
  box12269_10_gram46_run0_eq

private def box12269_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram46_run0 0 0 3 6 (93197953583196) false).map Grid.toRows)
private def box12269_10_gram46_left : Option (Grid 12) := box12269_10_gram46_leftRows.map Grid.ofRows
private theorem box12269_10_gram46_left_eq : splitChild? row12269Orientation.signs box12269_10_gram46_run0 0 0 3 6 (93197953583196) false = box12269_10_gram46_left := by decide +kernel

private def box12269_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram46_run0 0 0 3 6 (93197953583196) true).map Grid.toRows)
private def box12269_10_gram46_right : Option (Grid 12) := box12269_10_gram46_rightRows.map Grid.ofRows
private theorem box12269_10_gram46_right_eq : splitChild? row12269Orientation.signs box12269_10_gram46_run0 0 0 3 6 (93197953583196) true = box12269_10_gram46_right := by decide +kernel

private def box12269_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram46_left.bind (run row12269Orientation.signs 25 0x619491b26182813292b16481862191a4a1b281b2b1727132a271b72164b9a276b685a194726391b2b1828162865265326132))).map Grid.toRows)
private def box12269_10_gram47_run0 : Option (Grid 12) := box12269_10_gram47_run0Rows.map Grid.ofRows
private theorem box12269_10_gram47_run0_eq : (box12269_10_gram46_left.bind (run row12269Orientation.signs 25 0x619491b26182813292b16481862191a4a1b281b2b1727132a271b72164b9a276b685a194726391b2b1828162865265326132)) = box12269_10_gram47_run0 := by decide +kernel

private theorem box12269_10_gram47_run : box12269_10_gram46_left.bind (run row12269Orientation.signs 25 0x619491b26182813292b16481862191a4a1b281b2b1727132a271b72164b9a276b685a194726391b2b1828162865265326132) = box12269_10_gram47_run0 :=
  box12269_10_gram47_run0_eq

def box12269_10_gram47 : Tree 12 := .close 25 0x619491b26182813292b16481862191a4a1b281b2b1727132a271b72164b9a276b685a194726391b2b1828162865265326132
private theorem box12269_10_gram47_checked : box12269_10_gram47.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram46_left = true :=
  Tree.checkToFrom_close_eq box12269_10_gram47_run (by decide +kernel)

private def box12269_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram46_right.bind (run row12269Orientation.signs 10 0x21b721837263b182816286326132862186306130))).map Grid.toRows)
private def box12269_10_gram48_run0 : Option (Grid 12) := box12269_10_gram48_run0Rows.map Grid.ofRows
private theorem box12269_10_gram48_run0_eq : (box12269_10_gram46_right.bind (run row12269Orientation.signs 10 0x21b721837263b182816286326132862186306130)) = box12269_10_gram48_run0 := by decide +kernel

private theorem box12269_10_gram48_run : box12269_10_gram46_right.bind (run row12269Orientation.signs 10 0x21b721837263b182816286326132862186306130) = box12269_10_gram48_run0 :=
  box12269_10_gram48_run0_eq

def box12269_10_gram48 : Tree 12 := .close 10 0x21b721837263b182816286326132862186306130
private theorem box12269_10_gram48_checked : box12269_10_gram48.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box12269_10_gram48_run (by decide +kernel)

def box12269_10_gram46 : Tree 12 := .split 6 0xb1836582b38281628630b285 3 6 (93197953583196) box12269_10_gram47 box12269_10_gram48
private theorem box12269_10_gram46_checked : box12269_10_gram46.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram45_left = true :=
  Tree.checkToFrom_split_eq box12269_10_gram46_run box12269_10_gram46_left_eq box12269_10_gram46_right_eq box12269_10_gram47_checked box12269_10_gram48_checked

private def box12269_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram45_right.bind (run row12269Orientation.signs 3 0x816286328132))).map Grid.toRows)
private def box12269_10_gram49_run0 : Option (Grid 12) := box12269_10_gram49_run0Rows.map Grid.ofRows
private theorem box12269_10_gram49_run0_eq : (box12269_10_gram45_right.bind (run row12269Orientation.signs 3 0x816286328132)) = box12269_10_gram49_run0 := by decide +kernel

private theorem box12269_10_gram49_run : box12269_10_gram45_right.bind (run row12269Orientation.signs 3 0x816286328132) = box12269_10_gram49_run0 :=
  box12269_10_gram49_run0_eq

def box12269_10_gram49 : Tree 12 := .close 3 0x816286328132
private theorem box12269_10_gram49_checked : box12269_10_gram49.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box12269_10_gram49_run (by decide +kernel)

def box12269_10_gram45 : Tree 12 := .split 3 0xa67161326032 2 8 (-56778060745488) box12269_10_gram46 box12269_10_gram49
private theorem box12269_10_gram45_checked : box12269_10_gram45.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram37_right = true :=
  Tree.checkToFrom_split_eq box12269_10_gram45_run box12269_10_gram45_left_eq box12269_10_gram45_right_eq box12269_10_gram46_checked box12269_10_gram49_checked

def box12269_10_gram37 : Tree 12 := .split 11 0x21303210213032102130321061302130321060322130 3 6 (70267208676881) box12269_10_gram38 box12269_10_gram45
private theorem box12269_10_gram37_checked : box12269_10_gram37.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box12269_10_gram37_run box12269_10_gram37_left_eq box12269_10_gram37_right_eq box12269_10_gram38_checked box12269_10_gram45_checked

def box12269_10_gram17 : Tree 12 := .split 0 0x0 2 3 (89150401939056) box12269_10_gram18 box12269_10_gram37
private theorem box12269_10_gram17_checked : box12269_10_gram17.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box12269_10_gram17_run box12269_10_gram17_left_eq box12269_10_gram17_right_eq box12269_10_gram18_checked box12269_10_gram37_checked

def box12269_10_gram1 : Tree 12 := .split 0 0x0 2 8 (-89150402626726) box12269_10_gram2 box12269_10_gram17
private theorem box12269_10_gram1_checked : box12269_10_gram1.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12269_10_gram1_run box12269_10_gram1_left_eq box12269_10_gram1_right_eq box12269_10_gram2_checked box12269_10_gram17_checked

private def box12269_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram0_right.bind (run row12269Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12269_10_gram50_run0 : Option (Grid 12) := box12269_10_gram50_run0Rows.map Grid.ofRows
private theorem box12269_10_gram50_run0_eq : (box12269_10_gram0_right.bind (run row12269Orientation.signs 1 0x8673)) = box12269_10_gram50_run0 := by decide +kernel

private theorem box12269_10_gram50_run : box12269_10_gram0_right.bind (run row12269Orientation.signs 1 0x8673) = box12269_10_gram50_run0 :=
  box12269_10_gram50_run0_eq

private def box12269_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram50_run0 0 0 2 8 (-89150402626726) false).map Grid.toRows)
private def box12269_10_gram50_left : Option (Grid 12) := box12269_10_gram50_leftRows.map Grid.ofRows
private theorem box12269_10_gram50_left_eq : splitChild? row12269Orientation.signs box12269_10_gram50_run0 0 0 2 8 (-89150402626726) false = box12269_10_gram50_left := by decide +kernel

private def box12269_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram50_run0 0 0 2 8 (-89150402626726) true).map Grid.toRows)
private def box12269_10_gram50_right : Option (Grid 12) := box12269_10_gram50_rightRows.map Grid.ofRows
private theorem box12269_10_gram50_right_eq : splitChild? row12269Orientation.signs box12269_10_gram50_run0 0 0 2 8 (-89150402626726) true = box12269_10_gram50_right := by decide +kernel

private def box12269_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram50_left.bind (run row12269Orientation.signs 11 0x32b882b5b28582b5b285b65282b5b285658282b5b285))).map Grid.toRows)
private def box12269_10_gram51_run0 : Option (Grid 12) := box12269_10_gram51_run0Rows.map Grid.ofRows
private theorem box12269_10_gram51_run0_eq : (box12269_10_gram50_left.bind (run row12269Orientation.signs 11 0x32b882b5b28582b5b285b65282b5b285658282b5b285)) = box12269_10_gram51_run0 := by decide +kernel

private theorem box12269_10_gram51_run : box12269_10_gram50_left.bind (run row12269Orientation.signs 11 0x32b882b5b28582b5b285b65282b5b285658282b5b285) = box12269_10_gram51_run0 :=
  box12269_10_gram51_run0_eq

private def box12269_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram51_run0 0 0 2 3 (79537055310357) false).map Grid.toRows)
private def box12269_10_gram51_left : Option (Grid 12) := box12269_10_gram51_leftRows.map Grid.ofRows
private theorem box12269_10_gram51_left_eq : splitChild? row12269Orientation.signs box12269_10_gram51_run0 0 0 2 3 (79537055310357) false = box12269_10_gram51_left := by decide +kernel

private def box12269_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram51_run0 0 0 2 3 (79537055310357) true).map Grid.toRows)
private def box12269_10_gram51_right : Option (Grid 12) := box12269_10_gram51_rightRows.map Grid.ofRows
private theorem box12269_10_gram51_right_eq : splitChild? row12269Orientation.signs box12269_10_gram51_run0 0 0 2 3 (79537055310357) true = box12269_10_gram51_right := by decide +kernel

private def box12269_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram51_left.bind (run row12269Orientation.signs 9 0xb362b63263b832b8b386b683b682b3828632))).map Grid.toRows)
private def box12269_10_gram52_run0 : Option (Grid 12) := box12269_10_gram52_run0Rows.map Grid.ofRows
private theorem box12269_10_gram52_run0_eq : (box12269_10_gram51_left.bind (run row12269Orientation.signs 9 0xb362b63263b832b8b386b683b682b3828632)) = box12269_10_gram52_run0 := by decide +kernel

private theorem box12269_10_gram52_run : box12269_10_gram51_left.bind (run row12269Orientation.signs 9 0xb362b63263b832b8b386b683b682b3828632) = box12269_10_gram52_run0 :=
  box12269_10_gram52_run0_eq

def box12269_10_gram52 : Tree 12 := .close 9 0xb362b63263b832b8b386b683b682b3828632
private theorem box12269_10_gram52_checked : box12269_10_gram52.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram51_left = true :=
  Tree.checkToFrom_close_eq box12269_10_gram52_run (by decide +kernel)

private def box12269_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram51_right.bind (run row12269Orientation.signs 10 0x327672b1b1828162863261322130612032102130))).map Grid.toRows)
private def box12269_10_gram53_run0 : Option (Grid 12) := box12269_10_gram53_run0Rows.map Grid.ofRows
private theorem box12269_10_gram53_run0_eq : (box12269_10_gram51_right.bind (run row12269Orientation.signs 10 0x327672b1b1828162863261322130612032102130)) = box12269_10_gram53_run0 := by decide +kernel

private theorem box12269_10_gram53_run : box12269_10_gram51_right.bind (run row12269Orientation.signs 10 0x327672b1b1828162863261322130612032102130) = box12269_10_gram53_run0 :=
  box12269_10_gram53_run0_eq

def box12269_10_gram53 : Tree 12 := .close 10 0x327672b1b1828162863261322130612032102130
private theorem box12269_10_gram53_checked : box12269_10_gram53.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram51_right = true :=
  Tree.checkToFrom_close_eq box12269_10_gram53_run (by decide +kernel)

def box12269_10_gram51 : Tree 12 := .split 11 0x32b882b5b28582b5b285b65282b5b285658282b5b285 2 3 (79537055310357) box12269_10_gram52 box12269_10_gram53
private theorem box12269_10_gram51_checked : box12269_10_gram51.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram50_left = true :=
  Tree.checkToFrom_split_eq box12269_10_gram51_run box12269_10_gram51_left_eq box12269_10_gram51_right_eq box12269_10_gram52_checked box12269_10_gram53_checked

private theorem box12269_10_gram54_run : box12269_10_gram50_right.bind (run row12269Orientation.signs 0 0x0) = box12269_10_gram50_right :=
  run_from_zero row12269Orientation.signs 0 box12269_10_gram50_right

private def box12269_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram50_right 0 0 2 3 (89150401939056) false).map Grid.toRows)
private def box12269_10_gram54_left : Option (Grid 12) := box12269_10_gram54_leftRows.map Grid.ofRows
private theorem box12269_10_gram54_left_eq : splitChild? row12269Orientation.signs box12269_10_gram50_right 0 0 2 3 (89150401939056) false = box12269_10_gram54_left := by decide +kernel

private def box12269_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram50_right 0 0 2 3 (89150401939056) true).map Grid.toRows)
private def box12269_10_gram54_right : Option (Grid 12) := box12269_10_gram54_rightRows.map Grid.ofRows
private theorem box12269_10_gram54_right_eq : splitChild? row12269Orientation.signs box12269_10_gram50_right 0 0 2 3 (89150401939056) true = box12269_10_gram54_right := by decide +kernel

private def box12269_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram54_left.bind (run row12269Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12269_10_gram55_run0 : Option (Grid 12) := box12269_10_gram55_run0Rows.map Grid.ofRows
private theorem box12269_10_gram55_run0_eq : (box12269_10_gram54_left.bind (run row12269Orientation.signs 1 0x6032)) = box12269_10_gram55_run0 := by decide +kernel

private theorem box12269_10_gram55_run : box12269_10_gram54_left.bind (run row12269Orientation.signs 1 0x6032) = box12269_10_gram55_run0 :=
  box12269_10_gram55_run0_eq

private def box12269_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram55_run0 0 0 3 6 (161990188302143) false).map Grid.toRows)
private def box12269_10_gram55_left : Option (Grid 12) := box12269_10_gram55_leftRows.map Grid.ofRows
private theorem box12269_10_gram55_left_eq : splitChild? row12269Orientation.signs box12269_10_gram55_run0 0 0 3 6 (161990188302143) false = box12269_10_gram55_left := by decide +kernel

private def box12269_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram55_run0 0 0 3 6 (161990188302143) true).map Grid.toRows)
private def box12269_10_gram55_right : Option (Grid 12) := box12269_10_gram55_rightRows.map Grid.ofRows
private theorem box12269_10_gram55_right_eq : splitChild? row12269Orientation.signs box12269_10_gram55_run0 0 0 3 6 (161990188302143) true = box12269_10_gram55_right := by decide +kernel

private def box12269_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram55_left.bind (run row12269Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12269_10_gram56_run0 : Option (Grid 12) := box12269_10_gram56_run0Rows.map Grid.ofRows
private theorem box12269_10_gram56_run0_eq : (box12269_10_gram55_left.bind (run row12269Orientation.signs 1 0x6130)) = box12269_10_gram56_run0 := by decide +kernel

private theorem box12269_10_gram56_run : box12269_10_gram55_left.bind (run row12269Orientation.signs 1 0x6130) = box12269_10_gram56_run0 :=
  box12269_10_gram56_run0_eq

private def box12269_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram56_run0 0 0 2 8 (-56778060745488) false).map Grid.toRows)
private def box12269_10_gram56_left : Option (Grid 12) := box12269_10_gram56_leftRows.map Grid.ofRows
private theorem box12269_10_gram56_left_eq : splitChild? row12269Orientation.signs box12269_10_gram56_run0 0 0 2 8 (-56778060745488) false = box12269_10_gram56_left := by decide +kernel

private def box12269_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram56_run0 0 0 2 8 (-56778060745488) true).map Grid.toRows)
private def box12269_10_gram56_right : Option (Grid 12) := box12269_10_gram56_rightRows.map Grid.ofRows
private theorem box12269_10_gram56_right_eq : splitChild? row12269Orientation.signs box12269_10_gram56_run0 0 0 2 8 (-56778060745488) true = box12269_10_gram56_right := by decide +kernel

private def box12269_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram56_left.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_10_gram57_run0 : Option (Grid 12) := box12269_10_gram57_run0Rows.map Grid.ofRows
private theorem box12269_10_gram57_run0_eq : (box12269_10_gram56_left.bind (run row12269Orientation.signs 1 0xb285)) = box12269_10_gram57_run0 := by decide +kernel

private theorem box12269_10_gram57_run : box12269_10_gram56_left.bind (run row12269Orientation.signs 1 0xb285) = box12269_10_gram57_run0 :=
  box12269_10_gram57_run0_eq

private def box12269_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram57_run0 0 0 2 3 (56778060401653) false).map Grid.toRows)
private def box12269_10_gram57_left : Option (Grid 12) := box12269_10_gram57_leftRows.map Grid.ofRows
private theorem box12269_10_gram57_left_eq : splitChild? row12269Orientation.signs box12269_10_gram57_run0 0 0 2 3 (56778060401653) false = box12269_10_gram57_left := by decide +kernel

private def box12269_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_10_gram57_run0 0 0 2 3 (56778060401653) true).map Grid.toRows)
private def box12269_10_gram57_right : Option (Grid 12) := box12269_10_gram57_rightRows.map Grid.ofRows
private theorem box12269_10_gram57_right_eq : splitChild? row12269Orientation.signs box12269_10_gram57_run0 0 0 2 3 (56778060401653) true = box12269_10_gram57_right := by decide +kernel

private def box12269_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram57_left.bind (run row12269Orientation.signs 3 0x906393b2b382))).map Grid.toRows)
private def box12269_10_gram58_run0 : Option (Grid 12) := box12269_10_gram58_run0Rows.map Grid.ofRows
private theorem box12269_10_gram58_run0_eq : (box12269_10_gram57_left.bind (run row12269Orientation.signs 3 0x906393b2b382)) = box12269_10_gram58_run0 := by decide +kernel

private theorem box12269_10_gram58_run : box12269_10_gram57_left.bind (run row12269Orientation.signs 3 0x906393b2b382) = box12269_10_gram58_run0 :=
  box12269_10_gram58_run0_eq

def box12269_10_gram58 : Tree 12 := .close 3 0x906393b2b382
private theorem box12269_10_gram58_checked : box12269_10_gram58.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram57_left = true :=
  Tree.checkToFrom_close_eq box12269_10_gram58_run (by decide +kernel)

private def box12269_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram57_right.bind (run row12269Orientation.signs 5 0x21838162863261322130))).map Grid.toRows)
private def box12269_10_gram59_run0 : Option (Grid 12) := box12269_10_gram59_run0Rows.map Grid.ofRows
private theorem box12269_10_gram59_run0_eq : (box12269_10_gram57_right.bind (run row12269Orientation.signs 5 0x21838162863261322130)) = box12269_10_gram59_run0 := by decide +kernel

private theorem box12269_10_gram59_run : box12269_10_gram57_right.bind (run row12269Orientation.signs 5 0x21838162863261322130) = box12269_10_gram59_run0 :=
  box12269_10_gram59_run0_eq

def box12269_10_gram59 : Tree 12 := .close 5 0x21838162863261322130
private theorem box12269_10_gram59_checked : box12269_10_gram59.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram57_right = true :=
  Tree.checkToFrom_close_eq box12269_10_gram59_run (by decide +kernel)

def box12269_10_gram57 : Tree 12 := .split 1 0xb285 2 3 (56778060401653) box12269_10_gram58 box12269_10_gram59
private theorem box12269_10_gram57_checked : box12269_10_gram57.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram56_left = true :=
  Tree.checkToFrom_split_eq box12269_10_gram57_run box12269_10_gram57_left_eq box12269_10_gram57_right_eq box12269_10_gram58_checked box12269_10_gram59_checked

private def box12269_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram56_right.bind (run row12269Orientation.signs 2 0x80638620))).map Grid.toRows)
private def box12269_10_gram60_run0 : Option (Grid 12) := box12269_10_gram60_run0Rows.map Grid.ofRows
private theorem box12269_10_gram60_run0_eq : (box12269_10_gram56_right.bind (run row12269Orientation.signs 2 0x80638620)) = box12269_10_gram60_run0 := by decide +kernel

private theorem box12269_10_gram60_run : box12269_10_gram56_right.bind (run row12269Orientation.signs 2 0x80638620) = box12269_10_gram60_run0 :=
  box12269_10_gram60_run0_eq

def box12269_10_gram60 : Tree 12 := .close 2 0x80638620
private theorem box12269_10_gram60_checked : box12269_10_gram60.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram56_right = true :=
  Tree.checkToFrom_close_eq box12269_10_gram60_run (by decide +kernel)

def box12269_10_gram56 : Tree 12 := .split 1 0x6130 2 8 (-56778060745488) box12269_10_gram57 box12269_10_gram60
private theorem box12269_10_gram56_checked : box12269_10_gram56.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram55_left = true :=
  Tree.checkToFrom_split_eq box12269_10_gram56_run box12269_10_gram56_left_eq box12269_10_gram56_right_eq box12269_10_gram57_checked box12269_10_gram60_checked

private def box12269_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram55_right.bind (run row12269Orientation.signs 8 0x62808260863086206082806260328630))).map Grid.toRows)
private def box12269_10_gram61_run0 : Option (Grid 12) := box12269_10_gram61_run0Rows.map Grid.ofRows
private theorem box12269_10_gram61_run0_eq : (box12269_10_gram55_right.bind (run row12269Orientation.signs 8 0x62808260863086206082806260328630)) = box12269_10_gram61_run0 := by decide +kernel

private theorem box12269_10_gram61_run : box12269_10_gram55_right.bind (run row12269Orientation.signs 8 0x62808260863086206082806260328630) = box12269_10_gram61_run0 :=
  box12269_10_gram61_run0_eq

def box12269_10_gram61 : Tree 12 := .close 8 0x62808260863086206082806260328630
private theorem box12269_10_gram61_checked : box12269_10_gram61.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram55_right = true :=
  Tree.checkToFrom_close_eq box12269_10_gram61_run (by decide +kernel)

def box12269_10_gram55 : Tree 12 := .split 1 0x6032 3 6 (161990188302143) box12269_10_gram56 box12269_10_gram61
private theorem box12269_10_gram55_checked : box12269_10_gram55.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram54_left = true :=
  Tree.checkToFrom_split_eq box12269_10_gram55_run box12269_10_gram55_left_eq box12269_10_gram55_right_eq box12269_10_gram56_checked box12269_10_gram61_checked

private def box12269_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_10_gram54_right.bind (run row12269Orientation.signs 22 0x2183816286326132823121303210816286326132823121303210816286326132213061203210213032102130))).map Grid.toRows)
private def box12269_10_gram62_run0 : Option (Grid 12) := box12269_10_gram62_run0Rows.map Grid.ofRows
private theorem box12269_10_gram62_run0_eq : (box12269_10_gram54_right.bind (run row12269Orientation.signs 22 0x2183816286326132823121303210816286326132823121303210816286326132213061203210213032102130)) = box12269_10_gram62_run0 := by decide +kernel

private theorem box12269_10_gram62_run : box12269_10_gram54_right.bind (run row12269Orientation.signs 22 0x2183816286326132823121303210816286326132823121303210816286326132213061203210213032102130) = box12269_10_gram62_run0 :=
  box12269_10_gram62_run0_eq

def box12269_10_gram62 : Tree 12 := .close 22 0x2183816286326132823121303210816286326132823121303210816286326132213061203210213032102130
private theorem box12269_10_gram62_checked : box12269_10_gram62.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram54_right = true :=
  Tree.checkToFrom_close_eq box12269_10_gram62_run (by decide +kernel)

def box12269_10_gram54 : Tree 12 := .split 0 0x0 2 3 (89150401939056) box12269_10_gram55 box12269_10_gram62
private theorem box12269_10_gram54_checked : box12269_10_gram54.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram50_right = true :=
  Tree.checkToFrom_split_eq box12269_10_gram54_run box12269_10_gram54_left_eq box12269_10_gram54_right_eq box12269_10_gram55_checked box12269_10_gram62_checked

def box12269_10_gram50 : Tree 12 := .split 1 0x8673 2 8 (-89150402626726) box12269_10_gram51 box12269_10_gram54
private theorem box12269_10_gram50_checked : box12269_10_gram50.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box12269_10_gram50_run box12269_10_gram50_left_eq box12269_10_gram50_right_eq box12269_10_gram51_checked box12269_10_gram54_checked

def box12269_10_gram0 : Tree 12 := .split 5 0x321084b9b1a443714031 3 6 (116128698489512) box12269_10_gram1 box12269_10_gram50
private theorem box12269_10_gram0_checked : box12269_10_gram0.checkToFrom row12269Orientation.signs (fun _ => false) box12269_10_start = true :=
  Tree.checkToFrom_split_eq box12269_10_gram0_run box12269_10_gram0_left_eq box12269_10_gram0_right_eq box12269_10_gram1_checked box12269_10_gram50_checked

def box12269_10 : CoherenceTree 12 := .box box12269_10_gram0

theorem box12269_10_checked : box12269_10.withAngles row12269Pattern row12269Orientation.signs row12269Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12269Pattern) (s := row12269Orientation.signs) (cuts := row12269Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12269_10_gram0)
    box12269_10_start_eq box12269_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
