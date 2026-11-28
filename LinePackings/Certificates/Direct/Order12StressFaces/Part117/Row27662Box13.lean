module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27662 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27662_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27662Pattern row27662Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27662_13_start : Option (Grid 12) := box27662_13_startRows.map Grid.ofRows
private theorem box27662_13_start_eq : (some (angleStart row27662Pattern row27662Cuts (208590549928640, 208959985835573))) = box27662_13_start := by decide +kernel

private def box27662_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_13_start.bind (run row27662Orientation.signs 15 0x9574b49797b43210b576b27676b2a4817130a15270525021439021509240))).map Grid.toRows)
private def box27662_13_gram0_run0 : Option (Grid 12) := box27662_13_gram0_run0Rows.map Grid.ofRows
private theorem box27662_13_gram0_run0_eq : (box27662_13_start.bind (run row27662Orientation.signs 15 0x9574b49797b43210b576b27676b2a4817130a15270525021439021509240)) = box27662_13_gram0_run0 := by decide +kernel

private theorem box27662_13_gram0_run : box27662_13_start.bind (run row27662Orientation.signs 15 0x9574b49797b43210b576b27676b2a4817130a15270525021439021509240) = box27662_13_gram0_run0 :=
  box27662_13_gram0_run0_eq

private def box27662_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_13_gram0_run0 0 0 3 7 (119304628816982) false).map Grid.toRows)
private def box27662_13_gram0_left : Option (Grid 12) := box27662_13_gram0_leftRows.map Grid.ofRows
private theorem box27662_13_gram0_left_eq : splitChild? row27662Orientation.signs box27662_13_gram0_run0 0 0 3 7 (119304628816982) false = box27662_13_gram0_left := by decide +kernel

private def box27662_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_13_gram0_run0 0 0 3 7 (119304628816982) true).map Grid.toRows)
private def box27662_13_gram0_right : Option (Grid 12) := box27662_13_gram0_rightRows.map Grid.ofRows
private theorem box27662_13_gram0_right_eq : splitChild? row27662Orientation.signs box27662_13_gram0_run0 0 0 3 7 (119304628816982) true = box27662_13_gram0_right := by decide +kernel

private def box27662_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_13_gram0_left.bind (run row27662Orientation.signs 1 0xa783))).map Grid.toRows)
private def box27662_13_gram1_run0 : Option (Grid 12) := box27662_13_gram1_run0Rows.map Grid.ofRows
private theorem box27662_13_gram1_run0_eq : (box27662_13_gram0_left.bind (run row27662Orientation.signs 1 0xa783)) = box27662_13_gram1_run0 := by decide +kernel

private theorem box27662_13_gram1_run : box27662_13_gram0_left.bind (run row27662Orientation.signs 1 0xa783) = box27662_13_gram1_run0 :=
  box27662_13_gram1_run0_eq

private def box27662_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_13_gram1_run0 0 0 1 7 (-114231831595803) false).map Grid.toRows)
private def box27662_13_gram1_left : Option (Grid 12) := box27662_13_gram1_leftRows.map Grid.ofRows
private theorem box27662_13_gram1_left_eq : splitChild? row27662Orientation.signs box27662_13_gram1_run0 0 0 1 7 (-114231831595803) false = box27662_13_gram1_left := by decide +kernel

private def box27662_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_13_gram1_run0 0 0 1 7 (-114231831595803) true).map Grid.toRows)
private def box27662_13_gram1_right : Option (Grid 12) := box27662_13_gram1_rightRows.map Grid.ofRows
private theorem box27662_13_gram1_right_eq : splitChild? row27662Orientation.signs box27662_13_gram1_run0 0 0 1 7 (-114231831595803) true = box27662_13_gram1_right := by decide +kernel

private def box27662_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_13_gram1_left.bind (run row27662Orientation.signs 11 0xa18282a1a2312130321032a8a28721a5a175a7818271))).map Grid.toRows)
private def box27662_13_gram2_run0 : Option (Grid 12) := box27662_13_gram2_run0Rows.map Grid.ofRows
private theorem box27662_13_gram2_run0_eq : (box27662_13_gram1_left.bind (run row27662Orientation.signs 11 0xa18282a1a2312130321032a8a28721a5a175a7818271)) = box27662_13_gram2_run0 := by decide +kernel

private theorem box27662_13_gram2_run : box27662_13_gram1_left.bind (run row27662Orientation.signs 11 0xa18282a1a2312130321032a8a28721a5a175a7818271) = box27662_13_gram2_run0 :=
  box27662_13_gram2_run0_eq

def box27662_13_gram2 : Tree 12 := .close 11 0xa18282a1a2312130321032a8a28721a5a175a7818271
private theorem box27662_13_gram2_checked : box27662_13_gram2.checkToFrom row27662Orientation.signs (fun _ => false) box27662_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box27662_13_gram2_run (by decide +kernel)

private def box27662_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_13_gram1_right.bind (run row27662Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27662_13_gram3_run0 : Option (Grid 12) := box27662_13_gram3_run0Rows.map Grid.ofRows
private theorem box27662_13_gram3_run0_eq : (box27662_13_gram1_right.bind (run row27662Orientation.signs 1 0x5471)) = box27662_13_gram3_run0 := by decide +kernel

private theorem box27662_13_gram3_run : box27662_13_gram1_right.bind (run row27662Orientation.signs 1 0x5471) = box27662_13_gram3_run0 :=
  box27662_13_gram3_run0_eq

private def box27662_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_13_gram3_run0 0 0 3 7 (75494195479525) false).map Grid.toRows)
private def box27662_13_gram3_left : Option (Grid 12) := box27662_13_gram3_leftRows.map Grid.ofRows
private theorem box27662_13_gram3_left_eq : splitChild? row27662Orientation.signs box27662_13_gram3_run0 0 0 3 7 (75494195479525) false = box27662_13_gram3_left := by decide +kernel

private def box27662_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_13_gram3_run0 0 0 3 7 (75494195479525) true).map Grid.toRows)
private def box27662_13_gram3_right : Option (Grid 12) := box27662_13_gram3_rightRows.map Grid.ofRows
private theorem box27662_13_gram3_right_eq : splitChild? row27662Orientation.signs box27662_13_gram3_run0 0 0 3 7 (75494195479525) true = box27662_13_gram3_right := by decide +kernel

private def box27662_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_13_gram3_left.bind (run row27662Orientation.signs 32 0x543043b9b4a8b387a475b493a783ba7354735043403150212150543043b9b7a8b4a8b497b387a38797b4a783ba73504343b9b7a8b4a873a8b387a475a783ba73a753))).map Grid.toRows)
private def box27662_13_gram4_run0 : Option (Grid 12) := box27662_13_gram4_run0Rows.map Grid.ofRows
private theorem box27662_13_gram4_run0_eq : (box27662_13_gram3_left.bind (run row27662Orientation.signs 32 0x543043b9b4a8b387a475b493a783ba7354735043403150212150543043b9b7a8b4a8b497b387a38797b4a783ba73504343b9b7a8b4a873a8b387a475a783ba73a753)) = box27662_13_gram4_run0 := by decide +kernel

private def box27662_13_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_13_gram4_run0.bind (run row27662Orientation.signs 1 0x5430))).map Grid.toRows)
private def box27662_13_gram4_run32 : Option (Grid 12) := box27662_13_gram4_run32Rows.map Grid.ofRows
private theorem box27662_13_gram4_run32_eq : (box27662_13_gram4_run0.bind (run row27662Orientation.signs 1 0x5430)) = box27662_13_gram4_run32 := by decide +kernel

private theorem box27662_13_gram4_run : box27662_13_gram3_left.bind (run row27662Orientation.signs 33 0x543043b9b4a8b387a475b493a783ba7354735043403150212150543043b9b7a8b4a8b497b387a38797b4a783ba73504343b9b7a8b4a873a8b387a475a783ba73a753) = box27662_13_gram4_run32 :=
  run_from_eq row27662Orientation.signs 32 1 0x543043b9b4a8b387a475b493a783ba7354735043403150212150543043b9b7a8b4a8b497b387a38797b4a783ba73504343b9b7a8b4a873a8b387a475a783ba73a753 box27662_13_gram4_run0_eq (box27662_13_gram4_run32_eq)

def box27662_13_gram4 : Tree 12 := .close 33 0x543043b9b4a8b387a475b493a783ba7354735043403150212150543043b9b7a8b4a8b497b387a38797b4a783ba73504343b9b7a8b4a873a8b387a475a783ba73a753
private theorem box27662_13_gram4_checked : box27662_13_gram4.checkToFrom row27662Orientation.signs (fun _ => false) box27662_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box27662_13_gram4_run (by decide +kernel)

private theorem box27662_13_gram5_run : box27662_13_gram3_right.bind (run row27662Orientation.signs 0 0x0) = box27662_13_gram3_right :=
  run_from_zero row27662Orientation.signs 0 box27662_13_gram3_right

private def box27662_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_13_gram3_right 0 0 1 7 (-70957061849066) false).map Grid.toRows)
private def box27662_13_gram5_left : Option (Grid 12) := box27662_13_gram5_leftRows.map Grid.ofRows
private theorem box27662_13_gram5_left_eq : splitChild? row27662Orientation.signs box27662_13_gram3_right 0 0 1 7 (-70957061849066) false = box27662_13_gram5_left := by decide +kernel

private def box27662_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_13_gram3_right 0 0 1 7 (-70957061849066) true).map Grid.toRows)
private def box27662_13_gram5_right : Option (Grid 12) := box27662_13_gram5_rightRows.map Grid.ofRows
private theorem box27662_13_gram5_right_eq : splitChild? row27662Orientation.signs box27662_13_gram3_right 0 0 1 7 (-70957061849066) true = box27662_13_gram5_right := by decide +kernel

private def box27662_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_13_gram5_left.bind (run row27662Orientation.signs 9 0x502132102130321021303210213082713271))).map Grid.toRows)
private def box27662_13_gram6_run0 : Option (Grid 12) := box27662_13_gram6_run0Rows.map Grid.ofRows
private theorem box27662_13_gram6_run0_eq : (box27662_13_gram5_left.bind (run row27662Orientation.signs 9 0x502132102130321021303210213082713271)) = box27662_13_gram6_run0 := by decide +kernel

private theorem box27662_13_gram6_run : box27662_13_gram5_left.bind (run row27662Orientation.signs 9 0x502132102130321021303210213082713271) = box27662_13_gram6_run0 :=
  box27662_13_gram6_run0_eq

private def box27662_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_13_gram6_run0 0 0 3 7 (97399412148253) false).map Grid.toRows)
private def box27662_13_gram6_left : Option (Grid 12) := box27662_13_gram6_leftRows.map Grid.ofRows
private theorem box27662_13_gram6_left_eq : splitChild? row27662Orientation.signs box27662_13_gram6_run0 0 0 3 7 (97399412148253) false = box27662_13_gram6_left := by decide +kernel

private def box27662_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_13_gram6_run0 0 0 3 7 (97399412148253) true).map Grid.toRows)
private def box27662_13_gram6_right : Option (Grid 12) := box27662_13_gram6_rightRows.map Grid.ofRows
private theorem box27662_13_gram6_right_eq : splitChild? row27662Orientation.signs box27662_13_gram6_run0 0 0 3 7 (97399412148253) true = box27662_13_gram6_right := by decide +kernel

private def box27662_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_13_gram6_left.bind (run row27662Orientation.signs 9 0xb193b3879873957385739173a753b0727031))).map Grid.toRows)
private def box27662_13_gram7_run0 : Option (Grid 12) := box27662_13_gram7_run0Rows.map Grid.ofRows
private theorem box27662_13_gram7_run0_eq : (box27662_13_gram6_left.bind (run row27662Orientation.signs 9 0xb193b3879873957385739173a753b0727031)) = box27662_13_gram7_run0 := by decide +kernel

private theorem box27662_13_gram7_run : box27662_13_gram6_left.bind (run row27662Orientation.signs 9 0xb193b3879873957385739173a753b0727031) = box27662_13_gram7_run0 :=
  box27662_13_gram7_run0_eq

private def box27662_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_13_gram7_run0 0 0 1 7 (-92594446722435) false).map Grid.toRows)
private def box27662_13_gram7_left : Option (Grid 12) := box27662_13_gram7_leftRows.map Grid.ofRows
private theorem box27662_13_gram7_left_eq : splitChild? row27662Orientation.signs box27662_13_gram7_run0 0 0 1 7 (-92594446722435) false = box27662_13_gram7_left := by decide +kernel

private def box27662_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_13_gram7_run0 0 0 1 7 (-92594446722435) true).map Grid.toRows)
private def box27662_13_gram7_right : Option (Grid 12) := box27662_13_gram7_rightRows.map Grid.ofRows
private theorem box27662_13_gram7_right_eq : splitChild? row27662Orientation.signs box27662_13_gram7_run0 0 0 1 7 (-92594446722435) true = box27662_13_gram7_right := by decide +kernel

private def box27662_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_13_gram7_left.bind (run row27662Orientation.signs 32 0xb130b3a9a9b8b3a7a7b5b095b09498a395a3b593b0735073a953a753a971b321a3215321954021303210a9b8b5a8b4a8b1a8b497ba75a475b175b593a2838573a753a982b2815271974192314031b5215321502143509840954021303210b5a8b1a7b187a1758273917321738073504385a2ba82a78154714371827132717031))).map Grid.toRows)
private def box27662_13_gram8_run0 : Option (Grid 12) := box27662_13_gram8_run0Rows.map Grid.ofRows
private theorem box27662_13_gram8_run0_eq : (box27662_13_gram7_left.bind (run row27662Orientation.signs 32 0xb130b3a9a9b8b3a7a7b5b095b09498a395a3b593b0735073a953a753a971b321a3215321954021303210a9b8b5a8b4a8b1a8b497ba75a475b175b593a2838573a753a982b2815271974192314031b5215321502143509840954021303210b5a8b1a7b187a1758273917321738073504385a2ba82a78154714371827132717031)) = box27662_13_gram8_run0 := by decide +kernel

private def box27662_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_13_gram8_run0.bind (run row27662Orientation.signs 32 0xb130b3a9a9b8b3a7a7b5b095b09498a395a3b593b0735073a953a753a971b321a3215321954021303210a9b8b5a8b4a8b1a8b497ba75a475b175b593a2838573))).map Grid.toRows)
private def box27662_13_gram8_run32 : Option (Grid 12) := box27662_13_gram8_run32Rows.map Grid.ofRows
private theorem box27662_13_gram8_run32_eq : (box27662_13_gram8_run0.bind (run row27662Orientation.signs 32 0xb130b3a9a9b8b3a7a7b5b095b09498a395a3b593b0735073a953a753a971b321a3215321954021303210a9b8b5a8b4a8b1a8b497ba75a475b175b593a2838573)) = box27662_13_gram8_run32 := by decide +kernel

private theorem box27662_13_gram8_run : box27662_13_gram7_left.bind (run row27662Orientation.signs 64 0xb130b3a9a9b8b3a7a7b5b095b09498a395a3b593b0735073a953a753a971b321a3215321954021303210a9b8b5a8b4a8b1a8b497ba75a475b175b593a2838573a753a982b2815271974192314031b5215321502143509840954021303210b5a8b1a7b187a1758273917321738073504385a2ba82a78154714371827132717031) = box27662_13_gram8_run32 :=
  run_from_eq row27662Orientation.signs 32 32 0xb130b3a9a9b8b3a7a7b5b095b09498a395a3b593b0735073a953a753a971b321a3215321954021303210a9b8b5a8b4a8b1a8b497ba75a475b175b593a2838573a753a982b2815271974192314031b5215321502143509840954021303210b5a8b1a7b187a1758273917321738073504385a2ba82a78154714371827132717031 box27662_13_gram8_run0_eq (box27662_13_gram8_run32_eq)

def box27662_13_gram8 : Tree 12 := .close 64 0xb130b3a9a9b8b3a7a7b5b095b09498a395a3b593b0735073a953a753a971b321a3215321954021303210a9b8b5a8b4a8b1a8b497ba75a475b175b593a2838573a753a982b2815271974192314031b5215321502143509840954021303210b5a8b1a7b187a1758273917321738073504385a2ba82a78154714371827132717031
private theorem box27662_13_gram8_checked : box27662_13_gram8.checkToFrom row27662Orientation.signs (fun _ => false) box27662_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box27662_13_gram8_run (by decide +kernel)

private def box27662_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_13_gram7_right.bind (run row27662Orientation.signs 2 0x95405471))).map Grid.toRows)
private def box27662_13_gram9_run0 : Option (Grid 12) := box27662_13_gram9_run0Rows.map Grid.ofRows
private theorem box27662_13_gram9_run0_eq : (box27662_13_gram7_right.bind (run row27662Orientation.signs 2 0x95405471)) = box27662_13_gram9_run0 := by decide +kernel

private theorem box27662_13_gram9_run : box27662_13_gram7_right.bind (run row27662Orientation.signs 2 0x95405471) = box27662_13_gram9_run0 :=
  box27662_13_gram9_run0_eq

private def box27662_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_13_gram9_run0 0 0 3 7 (86446803813889) false).map Grid.toRows)
private def box27662_13_gram9_left : Option (Grid 12) := box27662_13_gram9_leftRows.map Grid.ofRows
private theorem box27662_13_gram9_left_eq : splitChild? row27662Orientation.signs box27662_13_gram9_run0 0 0 3 7 (86446803813889) false = box27662_13_gram9_left := by decide +kernel

private def box27662_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_13_gram9_run0 0 0 3 7 (86446803813889) true).map Grid.toRows)
private def box27662_13_gram9_right : Option (Grid 12) := box27662_13_gram9_rightRows.map Grid.ofRows
private theorem box27662_13_gram9_right_eq : splitChild? row27662Orientation.signs box27662_13_gram9_run0 0 0 3 7 (86446803813889) true = box27662_13_gram9_right := by decide +kernel

private def box27662_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_13_gram9_left.bind (run row27662Orientation.signs 13 0x50434371403143b9b4a8b3a7b497a475a783ba73a75397535371))).map Grid.toRows)
private def box27662_13_gram10_run0 : Option (Grid 12) := box27662_13_gram10_run0Rows.map Grid.ofRows
private theorem box27662_13_gram10_run0_eq : (box27662_13_gram9_left.bind (run row27662Orientation.signs 13 0x50434371403143b9b4a8b3a7b497a475a783ba73a75397535371)) = box27662_13_gram10_run0 := by decide +kernel

private theorem box27662_13_gram10_run : box27662_13_gram9_left.bind (run row27662Orientation.signs 13 0x50434371403143b9b4a8b3a7b497a475a783ba73a75397535371) = box27662_13_gram10_run0 :=
  box27662_13_gram10_run0_eq

def box27662_13_gram10 : Tree 12 := .close 13 0x50434371403143b9b4a8b3a7b497a475a783ba73a75397535371
private theorem box27662_13_gram10_checked : box27662_13_gram10.checkToFrom row27662Orientation.signs (fun _ => false) box27662_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box27662_13_gram10_run (by decide +kernel)

private def box27662_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_13_gram9_right.bind (run row27662Orientation.signs 4 0x4350b387a7838173))).map Grid.toRows)
private def box27662_13_gram11_run0 : Option (Grid 12) := box27662_13_gram11_run0Rows.map Grid.ofRows
private theorem box27662_13_gram11_run0_eq : (box27662_13_gram9_right.bind (run row27662Orientation.signs 4 0x4350b387a7838173)) = box27662_13_gram11_run0 := by decide +kernel

private theorem box27662_13_gram11_run : box27662_13_gram9_right.bind (run row27662Orientation.signs 4 0x4350b387a7838173) = box27662_13_gram11_run0 :=
  box27662_13_gram11_run0_eq

private def box27662_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_13_gram11_run0 0 0 1 7 (-81775754285751) false).map Grid.toRows)
private def box27662_13_gram11_left : Option (Grid 12) := box27662_13_gram11_leftRows.map Grid.ofRows
private theorem box27662_13_gram11_left_eq : splitChild? row27662Orientation.signs box27662_13_gram11_run0 0 0 1 7 (-81775754285751) false = box27662_13_gram11_left := by decide +kernel

private def box27662_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_13_gram11_run0 0 0 1 7 (-81775754285751) true).map Grid.toRows)
private def box27662_13_gram11_right : Option (Grid 12) := box27662_13_gram11_rightRows.map Grid.ofRows
private theorem box27662_13_gram11_right_eq : splitChild? row27662Orientation.signs box27662_13_gram11_run0 0 0 1 7 (-81775754285751) true = box27662_13_gram11_right := by decide +kernel

private def box27662_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_13_gram11_left.bind (run row27662Orientation.signs 10 0x43b9b4a8b3a7a475ba73a7538471547153714371))).map Grid.toRows)
private def box27662_13_gram12_run0 : Option (Grid 12) := box27662_13_gram12_run0Rows.map Grid.ofRows
private theorem box27662_13_gram12_run0_eq : (box27662_13_gram11_left.bind (run row27662Orientation.signs 10 0x43b9b4a8b3a7a475ba73a7538471547153714371)) = box27662_13_gram12_run0 := by decide +kernel

private theorem box27662_13_gram12_run : box27662_13_gram11_left.bind (run row27662Orientation.signs 10 0x43b9b4a8b3a7a475ba73a7538471547153714371) = box27662_13_gram12_run0 :=
  box27662_13_gram12_run0_eq

def box27662_13_gram12 : Tree 12 := .close 10 0x43b9b4a8b3a7a475ba73a7538471547153714371
private theorem box27662_13_gram12_checked : box27662_13_gram12.checkToFrom row27662Orientation.signs (fun _ => false) box27662_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box27662_13_gram12_run (by decide +kernel)

private def box27662_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_13_gram11_right.bind (run row27662Orientation.signs 9 0x43b9b4a8b3a7a475ba73a753547153714371))).map Grid.toRows)
private def box27662_13_gram13_run0 : Option (Grid 12) := box27662_13_gram13_run0Rows.map Grid.ofRows
private theorem box27662_13_gram13_run0_eq : (box27662_13_gram11_right.bind (run row27662Orientation.signs 9 0x43b9b4a8b3a7a475ba73a753547153714371)) = box27662_13_gram13_run0 := by decide +kernel

private theorem box27662_13_gram13_run : box27662_13_gram11_right.bind (run row27662Orientation.signs 9 0x43b9b4a8b3a7a475ba73a753547153714371) = box27662_13_gram13_run0 :=
  box27662_13_gram13_run0_eq

def box27662_13_gram13 : Tree 12 := .close 9 0x43b9b4a8b3a7a475ba73a753547153714371
private theorem box27662_13_gram13_checked : box27662_13_gram13.checkToFrom row27662Orientation.signs (fun _ => false) box27662_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box27662_13_gram13_run (by decide +kernel)

def box27662_13_gram11 : Tree 12 := .split 4 0x4350b387a7838173 1 7 (-81775754285751) box27662_13_gram12 box27662_13_gram13
private theorem box27662_13_gram11_checked : box27662_13_gram11.checkToFrom row27662Orientation.signs (fun _ => false) box27662_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box27662_13_gram11_run box27662_13_gram11_left_eq box27662_13_gram11_right_eq box27662_13_gram12_checked box27662_13_gram13_checked

def box27662_13_gram9 : Tree 12 := .split 2 0x95405471 3 7 (86446803813889) box27662_13_gram10 box27662_13_gram11
private theorem box27662_13_gram9_checked : box27662_13_gram9.checkToFrom row27662Orientation.signs (fun _ => false) box27662_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box27662_13_gram9_run box27662_13_gram9_left_eq box27662_13_gram9_right_eq box27662_13_gram10_checked box27662_13_gram11_checked

def box27662_13_gram7 : Tree 12 := .split 9 0xb193b3879873957385739173a753b0727031 1 7 (-92594446722435) box27662_13_gram8 box27662_13_gram9
private theorem box27662_13_gram7_checked : box27662_13_gram7.checkToFrom row27662Orientation.signs (fun _ => false) box27662_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box27662_13_gram7_run box27662_13_gram7_left_eq box27662_13_gram7_right_eq box27662_13_gram8_checked box27662_13_gram9_checked

private def box27662_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_13_gram6_right.bind (run row27662Orientation.signs 32 0xba938273a9538132703221303210a9b8b497a975a9829840ba738273b0738073a753975392538032703140315321502143502130321071325021213032108273954121303210b397a175b08398739573917321738073a753703243713271))).map Grid.toRows)
private def box27662_13_gram14_run0 : Option (Grid 12) := box27662_13_gram14_run0Rows.map Grid.ofRows
private theorem box27662_13_gram14_run0_eq : (box27662_13_gram6_right.bind (run row27662Orientation.signs 32 0xba938273a9538132703221303210a9b8b497a975a9829840ba738273b0738073a753975392538032703140315321502143502130321071325021213032108273954121303210b397a175b08398739573917321738073a753703243713271)) = box27662_13_gram14_run0 := by decide +kernel

private def box27662_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_13_gram14_run0.bind (run row27662Orientation.signs 15 0xba938273a9538132703221303210a9b8b497a975a9829840ba738273b073))).map Grid.toRows)
private def box27662_13_gram14_run32 : Option (Grid 12) := box27662_13_gram14_run32Rows.map Grid.ofRows
private theorem box27662_13_gram14_run32_eq : (box27662_13_gram14_run0.bind (run row27662Orientation.signs 15 0xba938273a9538132703221303210a9b8b497a975a9829840ba738273b073)) = box27662_13_gram14_run32 := by decide +kernel

private theorem box27662_13_gram14_run : box27662_13_gram6_right.bind (run row27662Orientation.signs 47 0xba938273a9538132703221303210a9b8b497a975a9829840ba738273b0738073a753975392538032703140315321502143502130321071325021213032108273954121303210b397a175b08398739573917321738073a753703243713271) = box27662_13_gram14_run32 :=
  run_from_eq row27662Orientation.signs 32 15 0xba938273a9538132703221303210a9b8b497a975a9829840ba738273b0738073a753975392538032703140315321502143502130321071325021213032108273954121303210b397a175b08398739573917321738073a753703243713271 box27662_13_gram14_run0_eq (box27662_13_gram14_run32_eq)

private def box27662_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_13_gram14_run32 0 0 1 7 (-87405542848900) false).map Grid.toRows)
private def box27662_13_gram14_left : Option (Grid 12) := box27662_13_gram14_leftRows.map Grid.ofRows
private theorem box27662_13_gram14_left_eq : splitChild? row27662Orientation.signs box27662_13_gram14_run32 0 0 1 7 (-87405542848900) false = box27662_13_gram14_left := by decide +kernel

private def box27662_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_13_gram14_run32 0 0 1 7 (-87405542848900) true).map Grid.toRows)
private def box27662_13_gram14_right : Option (Grid 12) := box27662_13_gram14_rightRows.map Grid.ofRows
private theorem box27662_13_gram14_right_eq : splitChild? row27662Orientation.signs box27662_13_gram14_run32 0 0 1 7 (-87405542848900) true = box27662_13_gram14_right := by decide +kernel

private def box27662_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_13_gram14_left.bind (run row27662Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27662_13_gram15_run0 : Option (Grid 12) := box27662_13_gram15_run0Rows.map Grid.ofRows
private theorem box27662_13_gram15_run0_eq : (box27662_13_gram14_left.bind (run row27662Orientation.signs 1 0x3271)) = box27662_13_gram15_run0 := by decide +kernel

private theorem box27662_13_gram15_run : box27662_13_gram14_left.bind (run row27662Orientation.signs 1 0x3271) = box27662_13_gram15_run0 :=
  box27662_13_gram15_run0_eq

def box27662_13_gram15 : Tree 12 := .close 1 0x3271
private theorem box27662_13_gram15_checked : box27662_13_gram15.checkToFrom row27662Orientation.signs (fun _ => false) box27662_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box27662_13_gram15_run (by decide +kernel)

private def box27662_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_13_gram14_right.bind (run row27662Orientation.signs 32 0xb0a4b0944053a043a451a051b49053405430a4b943b9a3b8a1b8b4a8ba75a975a475b175a175b194b094b593b062a781a481b281a7514031b321b49043b9a1b8b7a8b4a895b7b27660b5a475b175a175b394b194b09465a3ba93b593a781a481b071a7517621b321b490a9b8a1b8b7a8b4a861b7a475b175a175b194b094ba93b593a9539753a781b071a751b321984095406320a9b8a1b8b4a865b7b497b276a475b175b194ba93b593a953a753975376b2b3526052403153214350b5a8b4a8a4758073504363526152857154714371527170318521))).map Grid.toRows)
private def box27662_13_gram16_run0 : Option (Grid 12) := box27662_13_gram16_run0Rows.map Grid.ofRows
private theorem box27662_13_gram16_run0_eq : (box27662_13_gram14_right.bind (run row27662Orientation.signs 32 0xb0a4b0944053a043a451a051b49053405430a4b943b9a3b8a1b8b4a8ba75a975a475b175a175b194b094b593b062a781a481b281a7514031b321b49043b9a1b8b7a8b4a895b7b27660b5a475b175a175b394b194b09465a3ba93b593a781a481b071a7517621b321b490a9b8a1b8b7a8b4a861b7a475b175a175b194b094ba93b593a9539753a781b071a751b321984095406320a9b8a1b8b4a865b7b497b276a475b175b194ba93b593a953a753975376b2b3526052403153214350b5a8b4a8a4758073504363526152857154714371527170318521)) = box27662_13_gram16_run0 := by decide +kernel

private def box27662_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_13_gram16_run0.bind (run row27662Orientation.signs 32 0xb0a4b0944053a043a451a051b49053405430a4b943b9a3b8a1b8b4a8ba75a975a475b175a175b194b094b593b062a781a481b281a7514031b321b49043b9a1b8b7a8b4a895b7b27660b5a475b175a175b394b194b09465a3ba93b593a781a481b071a7517621b321b490a9b8a1b8b7a8b4a861b7a475b175a175b194b094ba93b593a9539753a781b071a751b321984095406320a9b8))).map Grid.toRows)
private def box27662_13_gram16_run32 : Option (Grid 12) := box27662_13_gram16_run32Rows.map Grid.ofRows
private theorem box27662_13_gram16_run32_eq : (box27662_13_gram16_run0.bind (run row27662Orientation.signs 32 0xb0a4b0944053a043a451a051b49053405430a4b943b9a3b8a1b8b4a8ba75a975a475b175a175b194b094b593b062a781a481b281a7514031b321b49043b9a1b8b7a8b4a895b7b27660b5a475b175a175b394b194b09465a3ba93b593a781a481b071a7517621b321b490a9b8a1b8b7a8b4a861b7a475b175a175b194b094ba93b593a9539753a781b071a751b321984095406320a9b8)) = box27662_13_gram16_run32 := by decide +kernel

private def box27662_13_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_13_gram16_run32.bind (run row27662Orientation.signs 32 0xb0a4b0944053a043a451a051b49053405430a4b943b9a3b8a1b8b4a8ba75a975a475b175a175b194b094b593b062a781a481b281a7514031b321b49043b9a1b8b7a8b4a895b7b27660b5a475b175a175b394b194b094))).map Grid.toRows)
private def box27662_13_gram16_run64 : Option (Grid 12) := box27662_13_gram16_run64Rows.map Grid.ofRows
private theorem box27662_13_gram16_run64_eq : (box27662_13_gram16_run32.bind (run row27662Orientation.signs 32 0xb0a4b0944053a043a451a051b49053405430a4b943b9a3b8a1b8b4a8ba75a975a475b175a175b194b094b593b062a781a481b281a7514031b321b49043b9a1b8b7a8b4a895b7b27660b5a475b175a175b394b194b094)) = box27662_13_gram16_run64 := by decide +kernel

private def box27662_13_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_13_gram16_run64.bind (run row27662Orientation.signs 11 0xb0a4b0944053a043a451a051b49053405430a4b943b9))).map Grid.toRows)
private def box27662_13_gram16_run96 : Option (Grid 12) := box27662_13_gram16_run96Rows.map Grid.ofRows
private theorem box27662_13_gram16_run96_eq : (box27662_13_gram16_run64.bind (run row27662Orientation.signs 11 0xb0a4b0944053a043a451a051b49053405430a4b943b9)) = box27662_13_gram16_run96 := by decide +kernel

private theorem box27662_13_gram16_run : box27662_13_gram14_right.bind (run row27662Orientation.signs 107 0xb0a4b0944053a043a451a051b49053405430a4b943b9a3b8a1b8b4a8ba75a975a475b175a175b194b094b593b062a781a481b281a7514031b321b49043b9a1b8b7a8b4a895b7b27660b5a475b175a175b394b194b09465a3ba93b593a781a481b071a7517621b321b490a9b8a1b8b7a8b4a861b7a475b175a175b194b094ba93b593a9539753a781b071a751b321984095406320a9b8a1b8b4a865b7b497b276a475b175b194ba93b593a953a753975376b2b3526052403153214350b5a8b4a8a4758073504363526152857154714371527170318521) = box27662_13_gram16_run96 :=
  run_from_eq row27662Orientation.signs 32 75 0xb0a4b0944053a043a451a051b49053405430a4b943b9a3b8a1b8b4a8ba75a975a475b175a175b194b094b593b062a781a481b281a7514031b321b49043b9a1b8b7a8b4a895b7b27660b5a475b175a175b394b194b09465a3ba93b593a781a481b071a7517621b321b490a9b8a1b8b7a8b4a861b7a475b175a175b194b094ba93b593a9539753a781b071a751b321984095406320a9b8a1b8b4a865b7b497b276a475b175b194ba93b593a953a753975376b2b3526052403153214350b5a8b4a8a4758073504363526152857154714371527170318521 box27662_13_gram16_run0_eq (run_from_eq row27662Orientation.signs 32 43 0xb0a4b0944053a043a451a051b49053405430a4b943b9a3b8a1b8b4a8ba75a975a475b175a175b194b094b593b062a781a481b281a7514031b321b49043b9a1b8b7a8b4a895b7b27660b5a475b175a175b394b194b09465a3ba93b593a781a481b071a7517621b321b490a9b8a1b8b7a8b4a861b7a475b175a175b194b094ba93b593a9539753a781b071a751b321984095406320a9b8 box27662_13_gram16_run32_eq (run_from_eq row27662Orientation.signs 32 11 0xb0a4b0944053a043a451a051b49053405430a4b943b9a3b8a1b8b4a8ba75a975a475b175a175b194b094b593b062a781a481b281a7514031b321b49043b9a1b8b7a8b4a895b7b27660b5a475b175a175b394b194b094 box27662_13_gram16_run64_eq (box27662_13_gram16_run96_eq)))

def box27662_13_gram16 : Tree 12 := .close 107 0xb0a4b0944053a043a451a051b49053405430a4b943b9a3b8a1b8b4a8ba75a975a475b175a175b194b094b593b062a781a481b281a7514031b321b49043b9a1b8b7a8b4a895b7b27660b5a475b175a175b394b194b09465a3ba93b593a781a481b071a7517621b321b490a9b8a1b8b7a8b4a861b7a475b175a175b194b094ba93b593a9539753a781b071a751b321984095406320a9b8a1b8b4a865b7b497b276a475b175b194ba93b593a953a753975376b2b3526052403153214350b5a8b4a8a4758073504363526152857154714371527170318521
private theorem box27662_13_gram16_checked : box27662_13_gram16.checkToFrom row27662Orientation.signs (fun _ => false) box27662_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box27662_13_gram16_run (by decide +kernel)

def box27662_13_gram14 : Tree 12 := .split 47 0xba938273a9538132703221303210a9b8b497a975a9829840ba738273b0738073a753975392538032703140315321502143502130321071325021213032108273954121303210b397a175b08398739573917321738073a753703243713271 1 7 (-87405542848900) box27662_13_gram15 box27662_13_gram16
private theorem box27662_13_gram14_checked : box27662_13_gram14.checkToFrom row27662Orientation.signs (fun _ => false) box27662_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box27662_13_gram14_run box27662_13_gram14_left_eq box27662_13_gram14_right_eq box27662_13_gram15_checked box27662_13_gram16_checked

def box27662_13_gram6 : Tree 12 := .split 9 0x502132102130321021303210213082713271 3 7 (97399412148253) box27662_13_gram7 box27662_13_gram14
private theorem box27662_13_gram6_checked : box27662_13_gram6.checkToFrom row27662Orientation.signs (fun _ => false) box27662_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box27662_13_gram6_run box27662_13_gram6_left_eq box27662_13_gram6_right_eq box27662_13_gram7_checked box27662_13_gram14_checked

private def box27662_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_13_gram5_right.bind (run row27662Orientation.signs 3 0x547171545471))).map Grid.toRows)
private def box27662_13_gram17_run0 : Option (Grid 12) := box27662_13_gram17_run0Rows.map Grid.ofRows
private theorem box27662_13_gram17_run0_eq : (box27662_13_gram5_right.bind (run row27662Orientation.signs 3 0x547171545471)) = box27662_13_gram17_run0 := by decide +kernel

private theorem box27662_13_gram17_run : box27662_13_gram5_right.bind (run row27662Orientation.signs 3 0x547171545471) = box27662_13_gram17_run0 :=
  box27662_13_gram17_run0_eq

def box27662_13_gram17 : Tree 12 := .close 3 0x547171545471
private theorem box27662_13_gram17_checked : box27662_13_gram17.checkToFrom row27662Orientation.signs (fun _ => false) box27662_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box27662_13_gram17_run (by decide +kernel)

def box27662_13_gram5 : Tree 12 := .split 0 0x0 1 7 (-70957061849066) box27662_13_gram6 box27662_13_gram17
private theorem box27662_13_gram5_checked : box27662_13_gram5.checkToFrom row27662Orientation.signs (fun _ => false) box27662_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box27662_13_gram5_run box27662_13_gram5_left_eq box27662_13_gram5_right_eq box27662_13_gram6_checked box27662_13_gram17_checked

def box27662_13_gram3 : Tree 12 := .split 1 0x5471 3 7 (75494195479525) box27662_13_gram4 box27662_13_gram5
private theorem box27662_13_gram3_checked : box27662_13_gram3.checkToFrom row27662Orientation.signs (fun _ => false) box27662_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27662_13_gram3_run box27662_13_gram3_left_eq box27662_13_gram3_right_eq box27662_13_gram4_checked box27662_13_gram5_checked

def box27662_13_gram1 : Tree 12 := .split 1 0xa783 1 7 (-114231831595803) box27662_13_gram2 box27662_13_gram3
private theorem box27662_13_gram1_checked : box27662_13_gram1.checkToFrom row27662Orientation.signs (fun _ => false) box27662_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27662_13_gram1_run box27662_13_gram1_left_eq box27662_13_gram1_right_eq box27662_13_gram2_checked box27662_13_gram3_checked

private def box27662_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_13_gram0_right.bind (run row27662Orientation.signs 32 0xa975a7409540a7b9a9b8a0957095a975987550949054ba938593987354739753a453a0437032405150214350984095408540213053103210a9b87395ba75437532755094905498a3b5939873547380734051ba2150215490435095402130531052103210b19773957095a97532755094a984a1849054b1939753a453a253a0534051954150217130213053105210b3977095a47543753275509495749754915490547093957354739173a753))).map Grid.toRows)
private def box27662_13_gram18_run0 : Option (Grid 12) := box27662_13_gram18_run0Rows.map Grid.ofRows
private theorem box27662_13_gram18_run0_eq : (box27662_13_gram0_right.bind (run row27662Orientation.signs 32 0xa975a7409540a7b9a9b8a0957095a975987550949054ba938593987354739753a453a0437032405150214350984095408540213053103210a9b87395ba75437532755094905498a3b5939873547380734051ba2150215490435095402130531052103210b19773957095a97532755094a984a1849054b1939753a453a253a0534051954150217130213053105210b3977095a47543753275509495749754915490547093957354739173a753)) = box27662_13_gram18_run0 := by decide +kernel

private def box27662_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_13_gram18_run0.bind (run row27662Orientation.signs 32 0xa975a7409540a7b9a9b8a0957095a975987550949054ba938593987354739753a453a0437032405150214350984095408540213053103210a9b87395ba75437532755094905498a3b5939873547380734051ba2150215490435095402130531052103210b19773957095a975))).map Grid.toRows)
private def box27662_13_gram18_run32 : Option (Grid 12) := box27662_13_gram18_run32Rows.map Grid.ofRows
private theorem box27662_13_gram18_run32_eq : (box27662_13_gram18_run0.bind (run row27662Orientation.signs 32 0xa975a7409540a7b9a9b8a0957095a975987550949054ba938593987354739753a453a0437032405150214350984095408540213053103210a9b87395ba75437532755094905498a3b5939873547380734051ba2150215490435095402130531052103210b19773957095a975)) = box27662_13_gram18_run32 := by decide +kernel

private def box27662_13_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_13_gram18_run32.bind (run row27662Orientation.signs 22 0xa975a7409540a7b9a9b8a0957095a975987550949054ba938593987354739753a453a0437032405150214350))).map Grid.toRows)
private def box27662_13_gram18_run64 : Option (Grid 12) := box27662_13_gram18_run64Rows.map Grid.ofRows
private theorem box27662_13_gram18_run64_eq : (box27662_13_gram18_run32.bind (run row27662Orientation.signs 22 0xa975a7409540a7b9a9b8a0957095a975987550949054ba938593987354739753a453a0437032405150214350)) = box27662_13_gram18_run64 := by decide +kernel

private theorem box27662_13_gram18_run : box27662_13_gram0_right.bind (run row27662Orientation.signs 86 0xa975a7409540a7b9a9b8a0957095a975987550949054ba938593987354739753a453a0437032405150214350984095408540213053103210a9b87395ba75437532755094905498a3b5939873547380734051ba2150215490435095402130531052103210b19773957095a97532755094a984a1849054b1939753a453a253a0534051954150217130213053105210b3977095a47543753275509495749754915490547093957354739173a753) = box27662_13_gram18_run64 :=
  run_from_eq row27662Orientation.signs 32 54 0xa975a7409540a7b9a9b8a0957095a975987550949054ba938593987354739753a453a0437032405150214350984095408540213053103210a9b87395ba75437532755094905498a3b5939873547380734051ba2150215490435095402130531052103210b19773957095a97532755094a984a1849054b1939753a453a253a0534051954150217130213053105210b3977095a47543753275509495749754915490547093957354739173a753 box27662_13_gram18_run0_eq (run_from_eq row27662Orientation.signs 32 22 0xa975a7409540a7b9a9b8a0957095a975987550949054ba938593987354739753a453a0437032405150214350984095408540213053103210a9b87395ba75437532755094905498a3b5939873547380734051ba2150215490435095402130531052103210b19773957095a975 box27662_13_gram18_run32_eq (box27662_13_gram18_run64_eq))

def box27662_13_gram18 : Tree 12 := .close 86 0xa975a7409540a7b9a9b8a0957095a975987550949054ba938593987354739753a453a0437032405150214350984095408540213053103210a9b87395ba75437532755094905498a3b5939873547380734051ba2150215490435095402130531052103210b19773957095a97532755094a984a1849054b1939753a453a253a0534051954150217130213053105210b3977095a47543753275509495749754915490547093957354739173a753
private theorem box27662_13_gram18_checked : box27662_13_gram18.checkToFrom row27662Orientation.signs (fun _ => false) box27662_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box27662_13_gram18_run (by decide +kernel)

def box27662_13_gram0 : Tree 12 := .split 15 0x9574b49797b43210b576b27676b2a4817130a15270525021439021509240 3 7 (119304628816982) box27662_13_gram1 box27662_13_gram18
private theorem box27662_13_gram0_checked : box27662_13_gram0.checkToFrom row27662Orientation.signs (fun _ => false) box27662_13_start = true :=
  Tree.checkToFrom_split_eq box27662_13_gram0_run box27662_13_gram0_left_eq box27662_13_gram0_right_eq box27662_13_gram1_checked box27662_13_gram18_checked

def box27662_13 : CoherenceTree 12 := .box box27662_13_gram0

theorem box27662_13_checked : box27662_13.withAngles row27662Pattern row27662Orientation.signs row27662Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27662Pattern) (s := row27662Orientation.signs) (cuts := row27662Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27662_13_gram0)
    box27662_13_start_eq box27662_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
