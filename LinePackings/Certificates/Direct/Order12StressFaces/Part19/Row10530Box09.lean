module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10530 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10530_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10530Pattern row10530Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box10530_9_start : Option (Grid 12) := box10530_9_startRows.map Grid.ofRows
private theorem box10530_9_start_eq : (some (angleStart row10530Pattern row10530Cuts (208959985835573, 209329421742506))) = box10530_9_start := by decide +kernel

private def box10530_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_9_start.bind (run row10530Orientation.signs 2 0x98a692a6))).map Grid.toRows)
private def box10530_9_gram0_run0 : Option (Grid 12) := box10530_9_gram0_run0Rows.map Grid.ofRows
private theorem box10530_9_gram0_run0_eq : (box10530_9_start.bind (run row10530Orientation.signs 2 0x98a692a6)) = box10530_9_gram0_run0 := by decide +kernel

private theorem box10530_9_gram0_run : box10530_9_start.bind (run row10530Orientation.signs 2 0x98a692a6) = box10530_9_gram0_run0 :=
  box10530_9_gram0_run0_eq

private def box10530_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_9_gram0_run0 0 0 3 9 (-119053892000608) false).map Grid.toRows)
private def box10530_9_gram0_left : Option (Grid 12) := box10530_9_gram0_leftRows.map Grid.ofRows
private theorem box10530_9_gram0_left_eq : splitChild? row10530Orientation.signs box10530_9_gram0_run0 0 0 3 9 (-119053892000608) false = box10530_9_gram0_left := by decide +kernel

private def box10530_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_9_gram0_run0 0 0 3 9 (-119053892000608) true).map Grid.toRows)
private def box10530_9_gram0_right : Option (Grid 12) := box10530_9_gram0_rightRows.map Grid.ofRows
private theorem box10530_9_gram0_right_eq : splitChild? row10530Orientation.signs box10530_9_gram0_run0 0 0 3 9 (-119053892000608) true = box10530_9_gram0_right := by decide +kernel

private def box10530_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_9_gram0_left.bind (run row10530Orientation.signs 1 0x6397))).map Grid.toRows)
private def box10530_9_gram1_run0 : Option (Grid 12) := box10530_9_gram1_run0Rows.map Grid.ofRows
private theorem box10530_9_gram1_run0_eq : (box10530_9_gram0_left.bind (run row10530Orientation.signs 1 0x6397)) = box10530_9_gram1_run0 := by decide +kernel

private theorem box10530_9_gram1_run : box10530_9_gram0_left.bind (run row10530Orientation.signs 1 0x6397) = box10530_9_gram1_run0 :=
  box10530_9_gram1_run0_eq

def box10530_9_gram1 : Tree 12 := .close 1 0x6397
private theorem box10530_9_gram1_checked : box10530_9_gram1.checkToFrom row10530Orientation.signs (fun _ => false) box10530_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box10530_9_gram1_run (by decide +kernel)

private def box10530_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_9_gram0_right.bind (run row10530Orientation.signs 14 0x40314380431040314380431040314380403143804310403143804031))).map Grid.toRows)
private def box10530_9_gram2_run0 : Option (Grid 12) := box10530_9_gram2_run0Rows.map Grid.ofRows
private theorem box10530_9_gram2_run0_eq : (box10530_9_gram0_right.bind (run row10530Orientation.signs 14 0x40314380431040314380431040314380403143804310403143804031)) = box10530_9_gram2_run0 := by decide +kernel

private theorem box10530_9_gram2_run : box10530_9_gram0_right.bind (run row10530Orientation.signs 14 0x40314380431040314380431040314380403143804310403143804031) = box10530_9_gram2_run0 :=
  box10530_9_gram2_run0_eq

private def box10530_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_9_gram2_run0 0 0 3 4 (100065293295793) false).map Grid.toRows)
private def box10530_9_gram2_left : Option (Grid 12) := box10530_9_gram2_leftRows.map Grid.ofRows
private theorem box10530_9_gram2_left_eq : splitChild? row10530Orientation.signs box10530_9_gram2_run0 0 0 3 4 (100065293295793) false = box10530_9_gram2_left := by decide +kernel

private def box10530_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_9_gram2_run0 0 0 3 4 (100065293295793) true).map Grid.toRows)
private def box10530_9_gram2_right : Option (Grid 12) := box10530_9_gram2_rightRows.map Grid.ofRows
private theorem box10530_9_gram2_right_eq : splitChild? row10530Orientation.signs box10530_9_gram2_run0 0 0 3 4 (100065293295793) true = box10530_9_gram2_right := by decide +kernel

private def box10530_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_9_gram2_left.bind (run row10530Orientation.signs 11 0xb3846483b6734380b374403143804031438081434031))).map Grid.toRows)
private def box10530_9_gram3_run0 : Option (Grid 12) := box10530_9_gram3_run0Rows.map Grid.ofRows
private theorem box10530_9_gram3_run0_eq : (box10530_9_gram2_left.bind (run row10530Orientation.signs 11 0xb3846483b6734380b374403143804031438081434031)) = box10530_9_gram3_run0 := by decide +kernel

private theorem box10530_9_gram3_run : box10530_9_gram2_left.bind (run row10530Orientation.signs 11 0xb3846483b6734380b374403143804031438081434031) = box10530_9_gram3_run0 :=
  box10530_9_gram3_run0_eq

private def box10530_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_9_gram3_run0 0 0 3 9 (-73916127129659) false).map Grid.toRows)
private def box10530_9_gram3_left : Option (Grid 12) := box10530_9_gram3_leftRows.map Grid.ofRows
private theorem box10530_9_gram3_left_eq : splitChild? row10530Orientation.signs box10530_9_gram3_run0 0 0 3 9 (-73916127129659) false = box10530_9_gram3_left := by decide +kernel

private def box10530_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_9_gram3_run0 0 0 3 9 (-73916127129659) true).map Grid.toRows)
private def box10530_9_gram3_right : Option (Grid 12) := box10530_9_gram3_rightRows.map Grid.ofRows
private theorem box10530_9_gram3_right_eq : splitChild? row10530Orientation.signs box10530_9_gram3_run0 0 0 3 9 (-73916127129659) true = box10530_9_gram3_right := by decide +kernel

private def box10530_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_9_gram3_left.bind (run row10530Orientation.signs 11 0x21306032326060327691618460847693649361939263))).map Grid.toRows)
private def box10530_9_gram4_run0 : Option (Grid 12) := box10530_9_gram4_run0Rows.map Grid.ofRows
private theorem box10530_9_gram4_run0_eq : (box10530_9_gram3_left.bind (run row10530Orientation.signs 11 0x21306032326060327691618460847693649361939263)) = box10530_9_gram4_run0 := by decide +kernel

private theorem box10530_9_gram4_run : box10530_9_gram3_left.bind (run row10530Orientation.signs 11 0x21306032326060327691618460847693649361939263) = box10530_9_gram4_run0 :=
  box10530_9_gram4_run0_eq

private def box10530_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_9_gram4_run0 0 0 3 4 (76313237813578) false).map Grid.toRows)
private def box10530_9_gram4_left : Option (Grid 12) := box10530_9_gram4_leftRows.map Grid.ofRows
private theorem box10530_9_gram4_left_eq : splitChild? row10530Orientation.signs box10530_9_gram4_run0 0 0 3 4 (76313237813578) false = box10530_9_gram4_left := by decide +kernel

private def box10530_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_9_gram4_run0 0 0 3 4 (76313237813578) true).map Grid.toRows)
private def box10530_9_gram4_right : Option (Grid 12) := box10530_9_gram4_rightRows.map Grid.ofRows
private theorem box10530_9_gram4_right_eq : splitChild? row10530Orientation.signs box10530_9_gram4_run0 0 0 3 4 (76313237813578) true = box10530_9_gram4_right := by decide +kernel

private def box10530_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_9_gram4_left.bind (run row10530Orientation.signs 5 0x60744083607376437043))).map Grid.toRows)
private def box10530_9_gram5_run0 : Option (Grid 12) := box10530_9_gram5_run0Rows.map Grid.ofRows
private theorem box10530_9_gram5_run0_eq : (box10530_9_gram4_left.bind (run row10530Orientation.signs 5 0x60744083607376437043)) = box10530_9_gram5_run0 := by decide +kernel

private theorem box10530_9_gram5_run : box10530_9_gram4_left.bind (run row10530Orientation.signs 5 0x60744083607376437043) = box10530_9_gram5_run0 :=
  box10530_9_gram5_run0_eq

def box10530_9_gram5 : Tree 12 := .close 5 0x60744083607376437043
private theorem box10530_9_gram5_checked : box10530_9_gram5.checkToFrom row10530Orientation.signs (fun _ => false) box10530_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box10530_9_gram5_run (by decide +kernel)

private def box10530_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_9_gram4_right.bind (run row10530Orientation.signs 32 0x63212130321021766174746372637163764364707640613021303210637461746074718374632163706360326470764032402130632087a998764276617460747183726370636032647074607640324087a942966074987370638743603276916470617087403240421042966184607464937063704360434031))).map Grid.toRows)
private def box10530_9_gram6_run0 : Option (Grid 12) := box10530_9_gram6_run0Rows.map Grid.ofRows
private theorem box10530_9_gram6_run0_eq : (box10530_9_gram4_right.bind (run row10530Orientation.signs 32 0x63212130321021766174746372637163764364707640613021303210637461746074718374632163706360326470764032402130632087a998764276617460747183726370636032647074607640324087a942966074987370638743603276916470617087403240421042966184607464937063704360434031)) = box10530_9_gram6_run0 := by decide +kernel

private def box10530_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_9_gram6_run0.bind (run row10530Orientation.signs 29 0x63212130321021766174746372637163764364707640613021303210637461746074718374632163706360326470764032402130632087a99876))).map Grid.toRows)
private def box10530_9_gram6_run32 : Option (Grid 12) := box10530_9_gram6_run32Rows.map Grid.ofRows
private theorem box10530_9_gram6_run32_eq : (box10530_9_gram6_run0.bind (run row10530Orientation.signs 29 0x63212130321021766174746372637163764364707640613021303210637461746074718374632163706360326470764032402130632087a99876)) = box10530_9_gram6_run32 := by decide +kernel

private theorem box10530_9_gram6_run : box10530_9_gram4_right.bind (run row10530Orientation.signs 61 0x63212130321021766174746372637163764364707640613021303210637461746074718374632163706360326470764032402130632087a998764276617460747183726370636032647074607640324087a942966074987370638743603276916470617087403240421042966184607464937063704360434031) = box10530_9_gram6_run32 :=
  run_from_eq row10530Orientation.signs 32 29 0x63212130321021766174746372637163764364707640613021303210637461746074718374632163706360326470764032402130632087a998764276617460747183726370636032647074607640324087a942966074987370638743603276916470617087403240421042966184607464937063704360434031 box10530_9_gram6_run0_eq (box10530_9_gram6_run32_eq)

def box10530_9_gram6 : Tree 12 := .close 61 0x63212130321021766174746372637163764364707640613021303210637461746074718374632163706360326470764032402130632087a998764276617460747183726370636032647074607640324087a942966074987370638743603276916470617087403240421042966184607464937063704360434031
private theorem box10530_9_gram6_checked : box10530_9_gram6.checkToFrom row10530Orientation.signs (fun _ => false) box10530_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box10530_9_gram6_run (by decide +kernel)

def box10530_9_gram4 : Tree 12 := .split 11 0x21306032326060327691618460847693649361939263 3 4 (76313237813578) box10530_9_gram5 box10530_9_gram6
private theorem box10530_9_gram4_checked : box10530_9_gram4.checkToFrom row10530Orientation.signs (fun _ => false) box10530_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box10530_9_gram4_run box10530_9_gram4_left_eq box10530_9_gram4_right_eq box10530_9_gram5_checked box10530_9_gram6_checked

private def box10530_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_9_gram3_right.bind (run row10530Orientation.signs 32 0x63b86174b3646493b673b64376436032769160313260613063b8b37660846174649361936483b673b643764363b8b3766184769364936483b673b64376436032326063b8b37664936483b673b64360436032326063b8b3766493b673b64363b8b37664936483b673b64363b8b3766493b673b64363b8b37664936483b673b64363b8b37664936483b673b64363b8b376b643b376b6436493))).map Grid.toRows)
private def box10530_9_gram7_run0 : Option (Grid 12) := box10530_9_gram7_run0Rows.map Grid.ofRows
private theorem box10530_9_gram7_run0_eq : (box10530_9_gram3_right.bind (run row10530Orientation.signs 32 0x63b86174b3646493b673b64376436032769160313260613063b8b37660846174649361936483b673b643764363b8b3766184769364936483b673b64376436032326063b8b37664936483b673b64360436032326063b8b3766493b673b64363b8b37664936483b673b64363b8b3766493b673b64363b8b37664936483b673b64363b8b37664936483b673b64363b8b376b643b376b6436493)) = box10530_9_gram7_run0 := by decide +kernel

private def box10530_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_9_gram7_run0.bind (run row10530Orientation.signs 32 0x63b86174b3646493b673b64376436032769160313260613063b8b37660846174649361936483b673b643764363b8b3766184769364936483b673b64376436032326063b8b37664936483b673b64360436032326063b8b376))).map Grid.toRows)
private def box10530_9_gram7_run32 : Option (Grid 12) := box10530_9_gram7_run32Rows.map Grid.ofRows
private theorem box10530_9_gram7_run32_eq : (box10530_9_gram7_run0.bind (run row10530Orientation.signs 32 0x63b86174b3646493b673b64376436032769160313260613063b8b37660846174649361936483b673b643764363b8b3766184769364936483b673b64376436032326063b8b37664936483b673b64360436032326063b8b376)) = box10530_9_gram7_run32 := by decide +kernel

private def box10530_9_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_9_gram7_run32.bind (run row10530Orientation.signs 12 0x63b86174b3646493b673b643764360327691603132606130))).map Grid.toRows)
private def box10530_9_gram7_run64 : Option (Grid 12) := box10530_9_gram7_run64Rows.map Grid.ofRows
private theorem box10530_9_gram7_run64_eq : (box10530_9_gram7_run32.bind (run row10530Orientation.signs 12 0x63b86174b3646493b673b643764360327691603132606130)) = box10530_9_gram7_run64 := by decide +kernel

private theorem box10530_9_gram7_run : box10530_9_gram3_right.bind (run row10530Orientation.signs 76 0x63b86174b3646493b673b64376436032769160313260613063b8b37660846174649361936483b673b643764363b8b3766184769364936483b673b64376436032326063b8b37664936483b673b64360436032326063b8b3766493b673b64363b8b37664936483b673b64363b8b3766493b673b64363b8b37664936483b673b64363b8b37664936483b673b64363b8b376b643b376b6436493) = box10530_9_gram7_run64 :=
  run_from_eq row10530Orientation.signs 32 44 0x63b86174b3646493b673b64376436032769160313260613063b8b37660846174649361936483b673b643764363b8b3766184769364936483b673b64376436032326063b8b37664936483b673b64360436032326063b8b3766493b673b64363b8b37664936483b673b64363b8b3766493b673b64363b8b37664936483b673b64363b8b37664936483b673b64363b8b376b643b376b6436493 box10530_9_gram7_run0_eq (run_from_eq row10530Orientation.signs 32 12 0x63b86174b3646493b673b64376436032769160313260613063b8b37660846174649361936483b673b643764363b8b3766184769364936483b673b64376436032326063b8b37664936483b673b64360436032326063b8b376 box10530_9_gram7_run32_eq (box10530_9_gram7_run64_eq))

private def box10530_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_9_gram7_run64 0 0 3 9 (-51347244694185) false).map Grid.toRows)
private def box10530_9_gram7_left : Option (Grid 12) := box10530_9_gram7_leftRows.map Grid.ofRows
private theorem box10530_9_gram7_left_eq : splitChild? row10530Orientation.signs box10530_9_gram7_run64 0 0 3 9 (-51347244694185) false = box10530_9_gram7_left := by decide +kernel

private def box10530_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_9_gram7_run64 0 0 3 9 (-51347244694185) true).map Grid.toRows)
private def box10530_9_gram7_right : Option (Grid 12) := box10530_9_gram7_rightRows.map Grid.ofRows
private theorem box10530_9_gram7_right_eq : splitChild? row10530Orientation.signs box10530_9_gram7_run64 0 0 3 9 (-51347244694185) true = box10530_9_gram7_right := by decide +kernel

private def box10530_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_9_gram7_left.bind (run row10530Orientation.signs 2 0x31606130))).map Grid.toRows)
private def box10530_9_gram8_run0 : Option (Grid 12) := box10530_9_gram8_run0Rows.map Grid.ofRows
private theorem box10530_9_gram8_run0_eq : (box10530_9_gram7_left.bind (run row10530Orientation.signs 2 0x31606130)) = box10530_9_gram8_run0 := by decide +kernel

private theorem box10530_9_gram8_run : box10530_9_gram7_left.bind (run row10530Orientation.signs 2 0x31606130) = box10530_9_gram8_run0 :=
  box10530_9_gram8_run0_eq

def box10530_9_gram8 : Tree 12 := .close 2 0x31606130
private theorem box10530_9_gram8_checked : box10530_9_gram8.checkToFrom row10530Orientation.signs (fun _ => false) box10530_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box10530_9_gram8_run (by decide +kernel)

private def box10530_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_9_gram7_right.bind (run row10530Orientation.signs 2 0x31606130))).map Grid.toRows)
private def box10530_9_gram9_run0 : Option (Grid 12) := box10530_9_gram9_run0Rows.map Grid.ofRows
private theorem box10530_9_gram9_run0_eq : (box10530_9_gram7_right.bind (run row10530Orientation.signs 2 0x31606130)) = box10530_9_gram9_run0 := by decide +kernel

private theorem box10530_9_gram9_run : box10530_9_gram7_right.bind (run row10530Orientation.signs 2 0x31606130) = box10530_9_gram9_run0 :=
  box10530_9_gram9_run0_eq

def box10530_9_gram9 : Tree 12 := .close 2 0x31606130
private theorem box10530_9_gram9_checked : box10530_9_gram9.checkToFrom row10530Orientation.signs (fun _ => false) box10530_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box10530_9_gram9_run (by decide +kernel)

def box10530_9_gram7 : Tree 12 := .split 76 0x63b86174b3646493b673b64376436032769160313260613063b8b37660846174649361936483b673b643764363b8b3766184769364936483b673b64376436032326063b8b37664936483b673b64360436032326063b8b3766493b673b64363b8b37664936483b673b64363b8b3766493b673b64363b8b37664936483b673b64363b8b37664936483b673b64363b8b376b643b376b6436493 3 9 (-51347244694185) box10530_9_gram8 box10530_9_gram9
private theorem box10530_9_gram7_checked : box10530_9_gram7.checkToFrom row10530Orientation.signs (fun _ => false) box10530_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box10530_9_gram7_run box10530_9_gram7_left_eq box10530_9_gram7_right_eq box10530_9_gram8_checked box10530_9_gram9_checked

def box10530_9_gram3 : Tree 12 := .split 11 0xb3846483b6734380b374403143804031438081434031 3 9 (-73916127129659) box10530_9_gram4 box10530_9_gram7
private theorem box10530_9_gram3_checked : box10530_9_gram3.checkToFrom row10530Orientation.signs (fun _ => false) box10530_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box10530_9_gram3_run box10530_9_gram3_left_eq box10530_9_gram3_right_eq box10530_9_gram4_checked box10530_9_gram7_checked

private def box10530_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_9_gram2_right.bind (run row10530Orientation.signs 32 0x4062604264326032326142314260613021306320321042762176618460847183726387437643814380436032403164806470746032607640213063204310648760848743804370436032769140316470617032608740763043106184608481437143804370436032403132604310608480436032403132604310649340314310))).map Grid.toRows)
private def box10530_9_gram10_run0 : Option (Grid 12) := box10530_9_gram10_run0Rows.map Grid.ofRows
private theorem box10530_9_gram10_run0_eq : (box10530_9_gram2_right.bind (run row10530Orientation.signs 32 0x4062604264326032326142314260613021306320321042762176618460847183726387437643814380436032403164806470746032607640213063204310648760848743804370436032769140316470617032608740763043106184608481437143804370436032403132604310608480436032403132604310649340314310)) = box10530_9_gram10_run0 := by decide +kernel

private def box10530_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_9_gram10_run0.bind (run row10530Orientation.signs 32 0x40626042643260323261423142606130213063203210427621766184608471837263874376438143804360324031648064707460326076402130632043106487))).map Grid.toRows)
private def box10530_9_gram10_run32 : Option (Grid 12) := box10530_9_gram10_run32Rows.map Grid.ofRows
private theorem box10530_9_gram10_run32_eq : (box10530_9_gram10_run0.bind (run row10530Orientation.signs 32 0x40626042643260323261423142606130213063203210427621766184608471837263874376438143804360324031648064707460326076402130632043106487)) = box10530_9_gram10_run32 := by decide +kernel

private theorem box10530_9_gram10_run : box10530_9_gram2_right.bind (run row10530Orientation.signs 64 0x4062604264326032326142314260613021306320321042762176618460847183726387437643814380436032403164806470746032607640213063204310648760848743804370436032769140316470617032608740763043106184608481437143804370436032403132604310608480436032403132604310649340314310) = box10530_9_gram10_run32 :=
  run_from_eq row10530Orientation.signs 32 32 0x4062604264326032326142314260613021306320321042762176618460847183726387437643814380436032403164806470746032607640213063204310648760848743804370436032769140316470617032608740763043106184608481437143804370436032403132604310608480436032403132604310649340314310 box10530_9_gram10_run0_eq (box10530_9_gram10_run32_eq)

def box10530_9_gram10 : Tree 12 := .close 64 0x4062604264326032326142314260613021306320321042762176618460847183726387437643814380436032403164806470746032607640213063204310648760848743804370436032769140316470617032608740763043106184608481437143804370436032403132604310608480436032403132604310649340314310
private theorem box10530_9_gram10_checked : box10530_9_gram10.checkToFrom row10530Orientation.signs (fun _ => false) box10530_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box10530_9_gram10_run (by decide +kernel)

def box10530_9_gram2 : Tree 12 := .split 14 0x40314380431040314380431040314380403143804310403143804031 3 4 (100065293295793) box10530_9_gram3 box10530_9_gram10
private theorem box10530_9_gram2_checked : box10530_9_gram2.checkToFrom row10530Orientation.signs (fun _ => false) box10530_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box10530_9_gram2_run box10530_9_gram2_left_eq box10530_9_gram2_right_eq box10530_9_gram3_checked box10530_9_gram10_checked

def box10530_9_gram0 : Tree 12 := .split 2 0x98a692a6 3 9 (-119053892000608) box10530_9_gram1 box10530_9_gram2
private theorem box10530_9_gram0_checked : box10530_9_gram0.checkToFrom row10530Orientation.signs (fun _ => false) box10530_9_start = true :=
  Tree.checkToFrom_split_eq box10530_9_gram0_run box10530_9_gram0_left_eq box10530_9_gram0_right_eq box10530_9_gram1_checked box10530_9_gram2_checked

def box10530_9 : CoherenceTree 12 := .box box10530_9_gram0

theorem box10530_9_checked : box10530_9.withAngles row10530Pattern row10530Orientation.signs row10530Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10530Pattern) (s := row10530Orientation.signs) (cuts := row10530Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box10530_9_gram0)
    box10530_9_start_eq box10530_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
