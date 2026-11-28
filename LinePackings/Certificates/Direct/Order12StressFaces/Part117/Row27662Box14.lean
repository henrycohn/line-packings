module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27662 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27662_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27662Pattern row27662Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27662_14_start : Option (Grid 12) := box27662_14_startRows.map Grid.ofRows
private theorem box27662_14_start_eq : (some (angleStart row27662Pattern row27662Cuts (208959985835573, 209329421742506))) = box27662_14_start := by decide +kernel

private def box27662_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_14_start.bind (run row27662Orientation.signs 11 0x9574a48150212150321092b7b57697b4b38476b2a152))).map Grid.toRows)
private def box27662_14_gram0_run0 : Option (Grid 12) := box27662_14_gram0_run0Rows.map Grid.ofRows
private theorem box27662_14_gram0_run0_eq : (box27662_14_start.bind (run row27662Orientation.signs 11 0x9574a48150212150321092b7b57697b4b38476b2a152)) = box27662_14_gram0_run0 := by decide +kernel

private theorem box27662_14_gram0_run : box27662_14_start.bind (run row27662Orientation.signs 11 0x9574a48150212150321092b7b57697b4b38476b2a152) = box27662_14_gram0_run0 :=
  box27662_14_gram0_run0_eq

private def box27662_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_14_gram0_run0 0 0 3 7 (119560973964187) false).map Grid.toRows)
private def box27662_14_gram0_left : Option (Grid 12) := box27662_14_gram0_leftRows.map Grid.ofRows
private theorem box27662_14_gram0_left_eq : splitChild? row27662Orientation.signs box27662_14_gram0_run0 0 0 3 7 (119560973964187) false = box27662_14_gram0_left := by decide +kernel

private def box27662_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_14_gram0_run0 0 0 3 7 (119560973964187) true).map Grid.toRows)
private def box27662_14_gram0_right : Option (Grid 12) := box27662_14_gram0_rightRows.map Grid.ofRows
private theorem box27662_14_gram0_right_eq : splitChild? row27662Orientation.signs box27662_14_gram0_run0 0 0 3 7 (119560973964187) true = box27662_14_gram0_right := by decide +kernel

private theorem box27662_14_gram1_run : box27662_14_gram0_left.bind (run row27662Orientation.signs 0 0x0) = box27662_14_gram0_left :=
  run_from_zero row27662Orientation.signs 0 box27662_14_gram0_left

private def box27662_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_14_gram0_left 0 0 1 7 (-113829700761318) false).map Grid.toRows)
private def box27662_14_gram1_left : Option (Grid 12) := box27662_14_gram1_leftRows.map Grid.ofRows
private theorem box27662_14_gram1_left_eq : splitChild? row27662Orientation.signs box27662_14_gram0_left 0 0 1 7 (-113829700761318) false = box27662_14_gram1_left := by decide +kernel

private def box27662_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_14_gram0_left 0 0 1 7 (-113829700761318) true).map Grid.toRows)
private def box27662_14_gram1_right : Option (Grid 12) := box27662_14_gram1_rightRows.map Grid.ofRows
private theorem box27662_14_gram1_right_eq : splitChild? row27662Orientation.signs box27662_14_gram0_left 0 0 1 7 (-113829700761318) true = box27662_14_gram1_right := by decide +kernel

private def box27662_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_14_gram1_left.bind (run row27662Orientation.signs 3 0x312032a88271))).map Grid.toRows)
private def box27662_14_gram2_run0 : Option (Grid 12) := box27662_14_gram2_run0Rows.map Grid.ofRows
private theorem box27662_14_gram2_run0_eq : (box27662_14_gram1_left.bind (run row27662Orientation.signs 3 0x312032a88271)) = box27662_14_gram2_run0 := by decide +kernel

private theorem box27662_14_gram2_run : box27662_14_gram1_left.bind (run row27662Orientation.signs 3 0x312032a88271) = box27662_14_gram2_run0 :=
  box27662_14_gram2_run0_eq

def box27662_14_gram2 : Tree 12 := .close 3 0x312032a88271
private theorem box27662_14_gram2_checked : box27662_14_gram2.checkToFrom row27662Orientation.signs (fun _ => false) box27662_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box27662_14_gram2_run (by decide +kernel)

private def box27662_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_14_gram1_right.bind (run row27662Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27662_14_gram3_run0 : Option (Grid 12) := box27662_14_gram3_run0Rows.map Grid.ofRows
private theorem box27662_14_gram3_run0_eq : (box27662_14_gram1_right.bind (run row27662Orientation.signs 1 0x5471)) = box27662_14_gram3_run0 := by decide +kernel

private theorem box27662_14_gram3_run : box27662_14_gram1_right.bind (run row27662Orientation.signs 1 0x5471) = box27662_14_gram3_run0 :=
  box27662_14_gram3_run0_eq

private def box27662_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_14_gram3_run0 0 0 3 7 (76139246397430) false).map Grid.toRows)
private def box27662_14_gram3_left : Option (Grid 12) := box27662_14_gram3_leftRows.map Grid.ofRows
private theorem box27662_14_gram3_left_eq : splitChild? row27662Orientation.signs box27662_14_gram3_run0 0 0 3 7 (76139246397430) false = box27662_14_gram3_left := by decide +kernel

private def box27662_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_14_gram3_run0 0 0 3 7 (76139246397430) true).map Grid.toRows)
private def box27662_14_gram3_right : Option (Grid 12) := box27662_14_gram3_rightRows.map Grid.ofRows
private theorem box27662_14_gram3_right_eq : splitChild? row27662Orientation.signs box27662_14_gram3_run0 0 0 3 7 (76139246397430) true = box27662_14_gram3_right := by decide +kernel

private def box27662_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_14_gram3_left.bind (run row27662Orientation.signs 32 0x705370435043403143505340543043b9b4a8b387ba7354735043b4815021215043b9b7a8b4a8b497b387b193a783ba739143504343b9b7a8b4a873a8b387a475a783ba73a753))).map Grid.toRows)
private def box27662_14_gram4_run0 : Option (Grid 12) := box27662_14_gram4_run0Rows.map Grid.ofRows
private theorem box27662_14_gram4_run0_eq : (box27662_14_gram3_left.bind (run row27662Orientation.signs 32 0x705370435043403143505340543043b9b4a8b387ba7354735043b4815021215043b9b7a8b4a8b497b387b193a783ba739143504343b9b7a8b4a873a8b387a475a783ba73a753)) = box27662_14_gram4_run0 := by decide +kernel

private def box27662_14_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_14_gram4_run0.bind (run row27662Orientation.signs 3 0x705370435043))).map Grid.toRows)
private def box27662_14_gram4_run32 : Option (Grid 12) := box27662_14_gram4_run32Rows.map Grid.ofRows
private theorem box27662_14_gram4_run32_eq : (box27662_14_gram4_run0.bind (run row27662Orientation.signs 3 0x705370435043)) = box27662_14_gram4_run32 := by decide +kernel

private theorem box27662_14_gram4_run : box27662_14_gram3_left.bind (run row27662Orientation.signs 35 0x705370435043403143505340543043b9b4a8b387ba7354735043b4815021215043b9b7a8b4a8b497b387b193a783ba739143504343b9b7a8b4a873a8b387a475a783ba73a753) = box27662_14_gram4_run32 :=
  run_from_eq row27662Orientation.signs 32 3 0x705370435043403143505340543043b9b4a8b387ba7354735043b4815021215043b9b7a8b4a8b497b387b193a783ba739143504343b9b7a8b4a873a8b387a475a783ba73a753 box27662_14_gram4_run0_eq (box27662_14_gram4_run32_eq)

def box27662_14_gram4 : Tree 12 := .close 35 0x705370435043403143505340543043b9b4a8b387ba7354735043b4815021215043b9b7a8b4a8b497b387b193a783ba739143504343b9b7a8b4a873a8b387a475a783ba73a753
private theorem box27662_14_gram4_checked : box27662_14_gram4.checkToFrom row27662Orientation.signs (fun _ => false) box27662_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box27662_14_gram4_run (by decide +kernel)

private theorem box27662_14_gram5_run : box27662_14_gram3_right.bind (run row27662Orientation.signs 0 0x0) = box27662_14_gram3_right :=
  run_from_zero row27662Orientation.signs 0 box27662_14_gram3_right

private def box27662_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_14_gram3_right 0 0 1 7 (-71304031510014) false).map Grid.toRows)
private def box27662_14_gram5_left : Option (Grid 12) := box27662_14_gram5_leftRows.map Grid.ofRows
private theorem box27662_14_gram5_left_eq : splitChild? row27662Orientation.signs box27662_14_gram3_right 0 0 1 7 (-71304031510014) false = box27662_14_gram5_left := by decide +kernel

private def box27662_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_14_gram3_right 0 0 1 7 (-71304031510014) true).map Grid.toRows)
private def box27662_14_gram5_right : Option (Grid 12) := box27662_14_gram5_rightRows.map Grid.ofRows
private theorem box27662_14_gram5_right_eq : splitChild? row27662Orientation.signs box27662_14_gram3_right 0 0 1 7 (-71304031510014) true = box27662_14_gram5_right := by decide +kernel

private def box27662_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_14_gram5_left.bind (run row27662Orientation.signs 11 0x3210213032105021213032102130ba82547182713271))).map Grid.toRows)
private def box27662_14_gram6_run0 : Option (Grid 12) := box27662_14_gram6_run0Rows.map Grid.ofRows
private theorem box27662_14_gram6_run0_eq : (box27662_14_gram5_left.bind (run row27662Orientation.signs 11 0x3210213032105021213032102130ba82547182713271)) = box27662_14_gram6_run0 := by decide +kernel

private theorem box27662_14_gram6_run : box27662_14_gram5_left.bind (run row27662Orientation.signs 11 0x3210213032105021213032102130ba82547182713271) = box27662_14_gram6_run0 :=
  box27662_14_gram6_run0_eq

private def box27662_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_14_gram6_run0 0 0 3 7 (97850110180808) false).map Grid.toRows)
private def box27662_14_gram6_left : Option (Grid 12) := box27662_14_gram6_leftRows.map Grid.ofRows
private theorem box27662_14_gram6_left_eq : splitChild? row27662Orientation.signs box27662_14_gram6_run0 0 0 3 7 (97850110180808) false = box27662_14_gram6_left := by decide +kernel

private def box27662_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_14_gram6_run0 0 0 3 7 (97850110180808) true).map Grid.toRows)
private def box27662_14_gram6_right : Option (Grid 12) := box27662_14_gram6_rightRows.map Grid.ofRows
private theorem box27662_14_gram6_right_eq : splitChild? row27662Orientation.signs box27662_14_gram6_run0 0 0 3 7 (97850110180808) true = box27662_14_gram6_right := by decide +kernel

private def box27662_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_14_gram6_left.bind (run row27662Orientation.signs 11 0xb193a051b387a475a783987395739173a753b0727031))).map Grid.toRows)
private def box27662_14_gram7_run0 : Option (Grid 12) := box27662_14_gram7_run0Rows.map Grid.ofRows
private theorem box27662_14_gram7_run0_eq : (box27662_14_gram6_left.bind (run row27662Orientation.signs 11 0xb193a051b387a475a783987395739173a753b0727031)) = box27662_14_gram7_run0 := by decide +kernel

private theorem box27662_14_gram7_run : box27662_14_gram6_left.bind (run row27662Orientation.signs 11 0xb193a051b387a475a783987395739173a753b0727031) = box27662_14_gram7_run0 :=
  box27662_14_gram7_run0_eq

private def box27662_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_14_gram7_run0 0 0 1 7 (-92566866135666) false).map Grid.toRows)
private def box27662_14_gram7_left : Option (Grid 12) := box27662_14_gram7_leftRows.map Grid.ofRows
private theorem box27662_14_gram7_left_eq : splitChild? row27662Orientation.signs box27662_14_gram7_run0 0 0 1 7 (-92566866135666) false = box27662_14_gram7_left := by decide +kernel

private def box27662_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_14_gram7_run0 0 0 1 7 (-92566866135666) true).map Grid.toRows)
private def box27662_14_gram7_right : Option (Grid 12) := box27662_14_gram7_rightRows.map Grid.ofRows
private theorem box27662_14_gram7_right_eq : splitChild? row27662Orientation.signs box27662_14_gram7_run0 0 0 1 7 (-92566866135666) true = box27662_14_gram7_right := by decide +kernel

private def box27662_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_14_gram7_left.bind (run row27662Orientation.signs 32 0x43b9b3a9a9b8b4a8b3a8b3a7b497a7b5ba75a47598a3b593a953a7539753b321a3215321a490a95043509540a93021303210a9b8b5a8b1a8b175b593a2838573b281a051a03140315321502143509840954021303210b5a8b187a175a08421738073504385a2ba827032a78154714371827132717031))).map Grid.toRows)
private def box27662_14_gram8_run0 : Option (Grid 12) := box27662_14_gram8_run0Rows.map Grid.ofRows
private theorem box27662_14_gram8_run0_eq : (box27662_14_gram7_left.bind (run row27662Orientation.signs 32 0x43b9b3a9a9b8b4a8b3a8b3a7b497a7b5ba75a47598a3b593a953a7539753b321a3215321a490a95043509540a93021303210a9b8b5a8b1a8b175b593a2838573b281a051a03140315321502143509840954021303210b5a8b187a175a08421738073504385a2ba827032a78154714371827132717031)) = box27662_14_gram8_run0 := by decide +kernel

private def box27662_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_14_gram8_run0.bind (run row27662Orientation.signs 27 0x43b9b3a9a9b8b4a8b3a8b3a7b497a7b5ba75a47598a3b593a953a7539753b321a3215321a490a95043509540a93021303210a9b8b5a8))).map Grid.toRows)
private def box27662_14_gram8_run32 : Option (Grid 12) := box27662_14_gram8_run32Rows.map Grid.ofRows
private theorem box27662_14_gram8_run32_eq : (box27662_14_gram8_run0.bind (run row27662Orientation.signs 27 0x43b9b3a9a9b8b4a8b3a8b3a7b497a7b5ba75a47598a3b593a953a7539753b321a3215321a490a95043509540a93021303210a9b8b5a8)) = box27662_14_gram8_run32 := by decide +kernel

private theorem box27662_14_gram8_run : box27662_14_gram7_left.bind (run row27662Orientation.signs 59 0x43b9b3a9a9b8b4a8b3a8b3a7b497a7b5ba75a47598a3b593a953a7539753b321a3215321a490a95043509540a93021303210a9b8b5a8b1a8b175b593a2838573b281a051a03140315321502143509840954021303210b5a8b187a175a08421738073504385a2ba827032a78154714371827132717031) = box27662_14_gram8_run32 :=
  run_from_eq row27662Orientation.signs 32 27 0x43b9b3a9a9b8b4a8b3a8b3a7b497a7b5ba75a47598a3b593a953a7539753b321a3215321a490a95043509540a93021303210a9b8b5a8b1a8b175b593a2838573b281a051a03140315321502143509840954021303210b5a8b187a175a08421738073504385a2ba827032a78154714371827132717031 box27662_14_gram8_run0_eq (box27662_14_gram8_run32_eq)

def box27662_14_gram8 : Tree 12 := .close 59 0x43b9b3a9a9b8b4a8b3a8b3a7b497a7b5ba75a47598a3b593a953a7539753b321a3215321a490a95043509540a93021303210a9b8b5a8b1a8b175b593a2838573b281a051a03140315321502143509840954021303210b5a8b187a175a08421738073504385a2ba827032a78154714371827132717031
private theorem box27662_14_gram8_checked : box27662_14_gram8.checkToFrom row27662Orientation.signs (fun _ => false) box27662_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box27662_14_gram8_run (by decide +kernel)

private def box27662_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_14_gram7_right.bind (run row27662Orientation.signs 2 0x43505471))).map Grid.toRows)
private def box27662_14_gram9_run0 : Option (Grid 12) := box27662_14_gram9_run0Rows.map Grid.ofRows
private theorem box27662_14_gram9_run0_eq : (box27662_14_gram7_right.bind (run row27662Orientation.signs 2 0x43505471)) = box27662_14_gram9_run0 := by decide +kernel

private theorem box27662_14_gram9_run : box27662_14_gram7_right.bind (run row27662Orientation.signs 2 0x43505471) = box27662_14_gram9_run0 :=
  box27662_14_gram9_run0_eq

private def box27662_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_14_gram9_run0 0 0 3 7 (86994678289119) false).map Grid.toRows)
private def box27662_14_gram9_left : Option (Grid 12) := box27662_14_gram9_leftRows.map Grid.ofRows
private theorem box27662_14_gram9_left_eq : splitChild? row27662Orientation.signs box27662_14_gram9_run0 0 0 3 7 (86994678289119) false = box27662_14_gram9_left := by decide +kernel

private def box27662_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_14_gram9_run0 0 0 3 7 (86994678289119) true).map Grid.toRows)
private def box27662_14_gram9_right : Option (Grid 12) := box27662_14_gram9_rightRows.map Grid.ofRows
private theorem box27662_14_gram9_right_eq : splitChild? row27662Orientation.signs box27662_14_gram9_run0 0 0 3 7 (86994678289119) true = box27662_14_gram9_right := by decide +kernel

private def box27662_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_14_gram9_left.bind (run row27662Orientation.signs 18 0x4083847380734073705370435043403143b9b4a8b3a7a387a475a783ba73a75353717031))).map Grid.toRows)
private def box27662_14_gram10_run0 : Option (Grid 12) := box27662_14_gram10_run0Rows.map Grid.ofRows
private theorem box27662_14_gram10_run0_eq : (box27662_14_gram9_left.bind (run row27662Orientation.signs 18 0x4083847380734073705370435043403143b9b4a8b3a7a387a475a783ba73a75353717031)) = box27662_14_gram10_run0 := by decide +kernel

private theorem box27662_14_gram10_run : box27662_14_gram9_left.bind (run row27662Orientation.signs 18 0x4083847380734073705370435043403143b9b4a8b3a7a387a475a783ba73a75353717031) = box27662_14_gram10_run0 :=
  box27662_14_gram10_run0_eq

def box27662_14_gram10 : Tree 12 := .close 18 0x4083847380734073705370435043403143b9b4a8b3a7a387a475a783ba73a75353717031
private theorem box27662_14_gram10_checked : box27662_14_gram10.checkToFrom row27662Orientation.signs (fun _ => false) box27662_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box27662_14_gram10_run (by decide +kernel)

private def box27662_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_14_gram9_right.bind (run row27662Orientation.signs 32 0xb0a4b094a084a0439043ba81a481b081a4514031b49043b940b9a1b8b4a8b1a8b3a7a475a175b194b094a781a481b081ba71a751b490a1b8b4a8b175b194b094ba73a481b081a751b490a1b8b5a8b4a8b194b094ba73857380737032a481b081a751b4903210a1b8b194b094b490b4a8b497b175b094ba73a7539753b081403153214350954021303210b5a8b4a8ba7385738073a75350437032403153215021435021303210b497b175b593954021303210b5a8b184b073975385719541854150212130b4a8b387a475a175a783ba7395738573917381735043437132717031))).map Grid.toRows)
private def box27662_14_gram11_run0 : Option (Grid 12) := box27662_14_gram11_run0Rows.map Grid.ofRows
private theorem box27662_14_gram11_run0_eq : (box27662_14_gram9_right.bind (run row27662Orientation.signs 32 0xb0a4b094a084a0439043ba81a481b081a4514031b49043b940b9a1b8b4a8b1a8b3a7a475a175b194b094a781a481b081ba71a751b490a1b8b4a8b175b194b094ba73a481b081a751b490a1b8b5a8b4a8b194b094ba73857380737032a481b081a751b4903210a1b8b194b094b490b4a8b497b175b094ba73a7539753b081403153214350954021303210b5a8b4a8ba7385738073a75350437032403153215021435021303210b497b175b593954021303210b5a8b184b073975385719541854150212130b4a8b387a475a175a783ba7395738573917381735043437132717031)) = box27662_14_gram11_run0 := by decide +kernel

private def box27662_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_14_gram11_run0.bind (run row27662Orientation.signs 32 0xb0a4b094a084a0439043ba81a481b081a4514031b49043b940b9a1b8b4a8b1a8b3a7a475a175b194b094a781a481b081ba71a751b490a1b8b4a8b175b194b094ba73a481b081a751b490a1b8b5a8b4a8b194b094ba73857380737032a481b081a751b4903210a1b8b194b094b490b4a8b497b175b094ba73a7539753b081403153214350954021303210b5a8b4a8ba7385738073a75350437032403153215021))).map Grid.toRows)
private def box27662_14_gram11_run32 : Option (Grid 12) := box27662_14_gram11_run32Rows.map Grid.ofRows
private theorem box27662_14_gram11_run32_eq : (box27662_14_gram11_run0.bind (run row27662Orientation.signs 32 0xb0a4b094a084a0439043ba81a481b081a4514031b49043b940b9a1b8b4a8b1a8b3a7a475a175b194b094a781a481b081ba71a751b490a1b8b4a8b175b194b094ba73a481b081a751b490a1b8b5a8b4a8b194b094ba73857380737032a481b081a751b4903210a1b8b194b094b490b4a8b497b175b094ba73a7539753b081403153214350954021303210b5a8b4a8ba7385738073a75350437032403153215021)) = box27662_14_gram11_run32 := by decide +kernel

private def box27662_14_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_14_gram11_run32.bind (run row27662Orientation.signs 32 0xb0a4b094a084a0439043ba81a481b081a4514031b49043b940b9a1b8b4a8b1a8b3a7a475a175b194b094a781a481b081ba71a751b490a1b8b4a8b175b194b094ba73a481b081a751b490a1b8b5a8b4a8b194b094ba73857380737032a481b081))).map Grid.toRows)
private def box27662_14_gram11_run64 : Option (Grid 12) := box27662_14_gram11_run64Rows.map Grid.ofRows
private theorem box27662_14_gram11_run64_eq : (box27662_14_gram11_run32.bind (run row27662Orientation.signs 32 0xb0a4b094a084a0439043ba81a481b081a4514031b49043b940b9a1b8b4a8b1a8b3a7a475a175b194b094a781a481b081ba71a751b490a1b8b4a8b175b194b094ba73a481b081a751b490a1b8b5a8b4a8b194b094ba73857380737032a481b081)) = box27662_14_gram11_run64 := by decide +kernel

private def box27662_14_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_14_gram11_run64.bind (run row27662Orientation.signs 16 0xb0a4b094a084a0439043ba81a481b081a4514031b49043b940b9a1b8b4a8b1a8))).map Grid.toRows)
private def box27662_14_gram11_run96 : Option (Grid 12) := box27662_14_gram11_run96Rows.map Grid.ofRows
private theorem box27662_14_gram11_run96_eq : (box27662_14_gram11_run64.bind (run row27662Orientation.signs 16 0xb0a4b094a084a0439043ba81a481b081a4514031b49043b940b9a1b8b4a8b1a8)) = box27662_14_gram11_run96 := by decide +kernel

private theorem box27662_14_gram11_run : box27662_14_gram9_right.bind (run row27662Orientation.signs 112 0xb0a4b094a084a0439043ba81a481b081a4514031b49043b940b9a1b8b4a8b1a8b3a7a475a175b194b094a781a481b081ba71a751b490a1b8b4a8b175b194b094ba73a481b081a751b490a1b8b5a8b4a8b194b094ba73857380737032a481b081a751b4903210a1b8b194b094b490b4a8b497b175b094ba73a7539753b081403153214350954021303210b5a8b4a8ba7385738073a75350437032403153215021435021303210b497b175b593954021303210b5a8b184b073975385719541854150212130b4a8b387a475a175a783ba7395738573917381735043437132717031) = box27662_14_gram11_run96 :=
  run_from_eq row27662Orientation.signs 32 80 0xb0a4b094a084a0439043ba81a481b081a4514031b49043b940b9a1b8b4a8b1a8b3a7a475a175b194b094a781a481b081ba71a751b490a1b8b4a8b175b194b094ba73a481b081a751b490a1b8b5a8b4a8b194b094ba73857380737032a481b081a751b4903210a1b8b194b094b490b4a8b497b175b094ba73a7539753b081403153214350954021303210b5a8b4a8ba7385738073a75350437032403153215021435021303210b497b175b593954021303210b5a8b184b073975385719541854150212130b4a8b387a475a175a783ba7395738573917381735043437132717031 box27662_14_gram11_run0_eq (run_from_eq row27662Orientation.signs 32 48 0xb0a4b094a084a0439043ba81a481b081a4514031b49043b940b9a1b8b4a8b1a8b3a7a475a175b194b094a781a481b081ba71a751b490a1b8b4a8b175b194b094ba73a481b081a751b490a1b8b5a8b4a8b194b094ba73857380737032a481b081a751b4903210a1b8b194b094b490b4a8b497b175b094ba73a7539753b081403153214350954021303210b5a8b4a8ba7385738073a75350437032403153215021 box27662_14_gram11_run32_eq (run_from_eq row27662Orientation.signs 32 16 0xb0a4b094a084a0439043ba81a481b081a4514031b49043b940b9a1b8b4a8b1a8b3a7a475a175b194b094a781a481b081ba71a751b490a1b8b4a8b175b194b094ba73a481b081a751b490a1b8b5a8b4a8b194b094ba73857380737032a481b081 box27662_14_gram11_run64_eq (box27662_14_gram11_run96_eq)))

def box27662_14_gram11 : Tree 12 := .close 112 0xb0a4b094a084a0439043ba81a481b081a4514031b49043b940b9a1b8b4a8b1a8b3a7a475a175b194b094a781a481b081ba71a751b490a1b8b4a8b175b194b094ba73a481b081a751b490a1b8b5a8b4a8b194b094ba73857380737032a481b081a751b4903210a1b8b194b094b490b4a8b497b175b094ba73a7539753b081403153214350954021303210b5a8b4a8ba7385738073a75350437032403153215021435021303210b497b175b593954021303210b5a8b184b073975385719541854150212130b4a8b387a475a175a783ba7395738573917381735043437132717031
private theorem box27662_14_gram11_checked : box27662_14_gram11.checkToFrom row27662Orientation.signs (fun _ => false) box27662_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box27662_14_gram11_run (by decide +kernel)

def box27662_14_gram9 : Tree 12 := .split 2 0x43505471 3 7 (86994678289119) box27662_14_gram10 box27662_14_gram11
private theorem box27662_14_gram9_checked : box27662_14_gram9.checkToFrom row27662Orientation.signs (fun _ => false) box27662_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box27662_14_gram9_run box27662_14_gram9_left_eq box27662_14_gram9_right_eq box27662_14_gram10_checked box27662_14_gram11_checked

def box27662_14_gram7 : Tree 12 := .split 11 0xb193a051b387a475a783987395739173a753b0727031 1 7 (-92566866135666) box27662_14_gram8 box27662_14_gram9
private theorem box27662_14_gram7_checked : box27662_14_gram7.checkToFrom row27662Orientation.signs (fun _ => false) box27662_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box27662_14_gram7_run box27662_14_gram7_left_eq box27662_14_gram7_right_eq box27662_14_gram8_checked box27662_14_gram9_checked

private def box27662_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_14_gram6_right.bind (run row27662Orientation.signs 32 0xa1b8b7a8a175b194ba93b4a8a475b175a781a481a751a9b8a1b8b5a8b175a175b19498a3b5938573b4a8b497a475a953975381327132a781a481a75185215321954021303210a1b8b5a8b175a175b194b59385738273b4a8b497a475a7539753504381327132a781a481547143714031852153214350954021303210a1b8b5a8b197b175b1948573827397535043813271325471437140318521532150214350954021303210b5a8b4a8b497a475ba93b593827381327132a48154714371403185215021435021303210a9b8ba938273b073a9535043813271324371532150214350984021303210a9758273a75397535043a98271329231403153215021435021303210a9b8b193827395415021984021303210b397b08398739573917321738073437132717031))).map Grid.toRows)
private def box27662_14_gram12_run0 : Option (Grid 12) := box27662_14_gram12_run0Rows.map Grid.ofRows
private theorem box27662_14_gram12_run0_eq : (box27662_14_gram6_right.bind (run row27662Orientation.signs 32 0xa1b8b7a8a175b194ba93b4a8a475b175a781a481a751a9b8a1b8b5a8b175a175b19498a3b5938573b4a8b497a475a953975381327132a781a481a75185215321954021303210a1b8b5a8b175a175b194b59385738273b4a8b497a475a7539753504381327132a781a481547143714031852153214350954021303210a1b8b5a8b197b175b1948573827397535043813271325471437140318521532150214350954021303210b5a8b4a8b497a475ba93b593827381327132a48154714371403185215021435021303210a9b8ba938273b073a9535043813271324371532150214350984021303210a9758273a75397535043a98271329231403153215021435021303210a9b8b193827395415021984021303210b397b08398739573917321738073437132717031)) = box27662_14_gram12_run0 := by decide +kernel

private def box27662_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_14_gram12_run0.bind (run row27662Orientation.signs 32 0xa1b8b7a8a175b194ba93b4a8a475b175a781a481a751a9b8a1b8b5a8b175a175b19498a3b5938573b4a8b497a475a953975381327132a781a481a75185215321954021303210a1b8b5a8b175a175b194b59385738273b4a8b497a475a7539753504381327132a781a481547143714031852153214350954021303210a1b8b5a8b197b175b1948573827397535043813271325471437140318521532150214350954021303210b5a8b4a8b497a475ba93b593827381327132a48154714371403185215021435021303210a9b8ba938273b073a9535043813271324371532150214350984021303210))).map Grid.toRows)
private def box27662_14_gram12_run32 : Option (Grid 12) := box27662_14_gram12_run32Rows.map Grid.ofRows
private theorem box27662_14_gram12_run32_eq : (box27662_14_gram12_run0.bind (run row27662Orientation.signs 32 0xa1b8b7a8a175b194ba93b4a8a475b175a781a481a751a9b8a1b8b5a8b175a175b19498a3b5938573b4a8b497a475a953975381327132a781a481a75185215321954021303210a1b8b5a8b175a175b194b59385738273b4a8b497a475a7539753504381327132a781a481547143714031852153214350954021303210a1b8b5a8b197b175b1948573827397535043813271325471437140318521532150214350954021303210b5a8b4a8b497a475ba93b593827381327132a48154714371403185215021435021303210a9b8ba938273b073a9535043813271324371532150214350984021303210)) = box27662_14_gram12_run32 := by decide +kernel

private def box27662_14_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_14_gram12_run32.bind (run row27662Orientation.signs 32 0xa1b8b7a8a175b194ba93b4a8a475b175a781a481a751a9b8a1b8b5a8b175a175b19498a3b5938573b4a8b497a475a953975381327132a781a481a75185215321954021303210a1b8b5a8b175a175b194b59385738273b4a8b497a475a7539753504381327132a781a481547143714031852153214350954021303210a1b8b5a8b197b175b1948573827397535043813271325471437140318521532150214350954021303210b5a8))).map Grid.toRows)
private def box27662_14_gram12_run64 : Option (Grid 12) := box27662_14_gram12_run64Rows.map Grid.ofRows
private theorem box27662_14_gram12_run64_eq : (box27662_14_gram12_run32.bind (run row27662Orientation.signs 32 0xa1b8b7a8a175b194ba93b4a8a475b175a781a481a751a9b8a1b8b5a8b175a175b19498a3b5938573b4a8b497a475a953975381327132a781a481a75185215321954021303210a1b8b5a8b175a175b194b59385738273b4a8b497a475a7539753504381327132a781a481547143714031852153214350954021303210a1b8b5a8b197b175b1948573827397535043813271325471437140318521532150214350954021303210b5a8)) = box27662_14_gram12_run64 := by decide +kernel

private def box27662_14_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_14_gram12_run64.bind (run row27662Orientation.signs 32 0xa1b8b7a8a175b194ba93b4a8a475b175a781a481a751a9b8a1b8b5a8b175a175b19498a3b5938573b4a8b497a475a953975381327132a781a481a75185215321954021303210a1b8b5a8b175a175b194b59385738273b4a8b497a475a7539753504381327132a781))).map Grid.toRows)
private def box27662_14_gram12_run96 : Option (Grid 12) := box27662_14_gram12_run96Rows.map Grid.ofRows
private theorem box27662_14_gram12_run96_eq : (box27662_14_gram12_run64.bind (run row27662Orientation.signs 32 0xa1b8b7a8a175b194ba93b4a8a475b175a781a481a751a9b8a1b8b5a8b175a175b19498a3b5938573b4a8b497a475a953975381327132a781a481a75185215321954021303210a1b8b5a8b175a175b194b59385738273b4a8b497a475a7539753504381327132a781)) = box27662_14_gram12_run96 := by decide +kernel

private def box27662_14_gram12_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_14_gram12_run96.bind (run row27662Orientation.signs 20 0xa1b8b7a8a175b194ba93b4a8a475b175a781a481a751a9b8a1b8b5a8b175a175b19498a3b5938573))).map Grid.toRows)
private def box27662_14_gram12_run128 : Option (Grid 12) := box27662_14_gram12_run128Rows.map Grid.ofRows
private theorem box27662_14_gram12_run128_eq : (box27662_14_gram12_run96.bind (run row27662Orientation.signs 20 0xa1b8b7a8a175b194ba93b4a8a475b175a781a481a751a9b8a1b8b5a8b175a175b19498a3b5938573)) = box27662_14_gram12_run128 := by decide +kernel

private theorem box27662_14_gram12_run : box27662_14_gram6_right.bind (run row27662Orientation.signs 148 0xa1b8b7a8a175b194ba93b4a8a475b175a781a481a751a9b8a1b8b5a8b175a175b19498a3b5938573b4a8b497a475a953975381327132a781a481a75185215321954021303210a1b8b5a8b175a175b194b59385738273b4a8b497a475a7539753504381327132a781a481547143714031852153214350954021303210a1b8b5a8b197b175b1948573827397535043813271325471437140318521532150214350954021303210b5a8b4a8b497a475ba93b593827381327132a48154714371403185215021435021303210a9b8ba938273b073a9535043813271324371532150214350984021303210a9758273a75397535043a98271329231403153215021435021303210a9b8b193827395415021984021303210b397b08398739573917321738073437132717031) = box27662_14_gram12_run128 :=
  run_from_eq row27662Orientation.signs 32 116 0xa1b8b7a8a175b194ba93b4a8a475b175a781a481a751a9b8a1b8b5a8b175a175b19498a3b5938573b4a8b497a475a953975381327132a781a481a75185215321954021303210a1b8b5a8b175a175b194b59385738273b4a8b497a475a7539753504381327132a781a481547143714031852153214350954021303210a1b8b5a8b197b175b1948573827397535043813271325471437140318521532150214350954021303210b5a8b4a8b497a475ba93b593827381327132a48154714371403185215021435021303210a9b8ba938273b073a9535043813271324371532150214350984021303210a9758273a75397535043a98271329231403153215021435021303210a9b8b193827395415021984021303210b397b08398739573917321738073437132717031 box27662_14_gram12_run0_eq (run_from_eq row27662Orientation.signs 32 84 0xa1b8b7a8a175b194ba93b4a8a475b175a781a481a751a9b8a1b8b5a8b175a175b19498a3b5938573b4a8b497a475a953975381327132a781a481a75185215321954021303210a1b8b5a8b175a175b194b59385738273b4a8b497a475a7539753504381327132a781a481547143714031852153214350954021303210a1b8b5a8b197b175b1948573827397535043813271325471437140318521532150214350954021303210b5a8b4a8b497a475ba93b593827381327132a48154714371403185215021435021303210a9b8ba938273b073a9535043813271324371532150214350984021303210 box27662_14_gram12_run32_eq (run_from_eq row27662Orientation.signs 32 52 0xa1b8b7a8a175b194ba93b4a8a475b175a781a481a751a9b8a1b8b5a8b175a175b19498a3b5938573b4a8b497a475a953975381327132a781a481a75185215321954021303210a1b8b5a8b175a175b194b59385738273b4a8b497a475a7539753504381327132a781a481547143714031852153214350954021303210a1b8b5a8b197b175b1948573827397535043813271325471437140318521532150214350954021303210b5a8 box27662_14_gram12_run64_eq (run_from_eq row27662Orientation.signs 32 20 0xa1b8b7a8a175b194ba93b4a8a475b175a781a481a751a9b8a1b8b5a8b175a175b19498a3b5938573b4a8b497a475a953975381327132a781a481a75185215321954021303210a1b8b5a8b175a175b194b59385738273b4a8b497a475a7539753504381327132a781 box27662_14_gram12_run96_eq (box27662_14_gram12_run128_eq))))

private def box27662_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_14_gram12_run128 0 0 1 7 (-85900509409801) false).map Grid.toRows)
private def box27662_14_gram12_left : Option (Grid 12) := box27662_14_gram12_leftRows.map Grid.ofRows
private theorem box27662_14_gram12_left_eq : splitChild? row27662Orientation.signs box27662_14_gram12_run128 0 0 1 7 (-85900509409801) false = box27662_14_gram12_left := by decide +kernel

private def box27662_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_14_gram12_run128 0 0 1 7 (-85900509409801) true).map Grid.toRows)
private def box27662_14_gram12_right : Option (Grid 12) := box27662_14_gram12_rightRows.map Grid.ofRows
private theorem box27662_14_gram12_right_eq : splitChild? row27662Orientation.signs box27662_14_gram12_run128 0 0 1 7 (-85900509409801) true = box27662_14_gram12_right := by decide +kernel

private def box27662_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_14_gram12_left.bind (run row27662Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27662_14_gram13_run0 : Option (Grid 12) := box27662_14_gram13_run0Rows.map Grid.ofRows
private theorem box27662_14_gram13_run0_eq : (box27662_14_gram12_left.bind (run row27662Orientation.signs 1 0x3271)) = box27662_14_gram13_run0 := by decide +kernel

private theorem box27662_14_gram13_run : box27662_14_gram12_left.bind (run row27662Orientation.signs 1 0x3271) = box27662_14_gram13_run0 :=
  box27662_14_gram13_run0_eq

def box27662_14_gram13 : Tree 12 := .close 1 0x3271
private theorem box27662_14_gram13_checked : box27662_14_gram13.checkToFrom row27662Orientation.signs (fun _ => false) box27662_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box27662_14_gram13_run (by decide +kernel)

private def box27662_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_14_gram12_right.bind (run row27662Orientation.signs 32 0xb3a6a3b563b5b3a5b395ba7565a3b593a781b32195406320a3b8a1b8b7a895b7b27660b5b175b394b194b09465a3b5939753504376b265a26052ba81a781a7514031b3215321435095406320a1b8b7a8b5a8b4a8b1a8a2b6b276a475b175a175b394504376b263526052a781a481b281b081ba71b57185718471547143715271a751))).map Grid.toRows)
private def box27662_14_gram14_run0 : Option (Grid 12) := box27662_14_gram14_run0Rows.map Grid.ofRows
private theorem box27662_14_gram14_run0_eq : (box27662_14_gram12_right.bind (run row27662Orientation.signs 32 0xb3a6a3b563b5b3a5b395ba7565a3b593a781b32195406320a3b8a1b8b7a895b7b27660b5b175b394b194b09465a3b5939753504376b265a26052ba81a781a7514031b3215321435095406320a1b8b7a8b5a8b4a8b1a8a2b6b276a475b175a175b394504376b263526052a781a481b281b081ba71b57185718471547143715271a751)) = box27662_14_gram14_run0 := by decide +kernel

private def box27662_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_14_gram14_run0.bind (run row27662Orientation.signs 32 0xb3a6a3b563b5b3a5b395ba7565a3b593a781b32195406320a3b8a1b8b7a895b7b27660b5b175b394b194b09465a3b5939753504376b265a26052ba81a781a7514031))).map Grid.toRows)
private def box27662_14_gram14_run32 : Option (Grid 12) := box27662_14_gram14_run32Rows.map Grid.ofRows
private theorem box27662_14_gram14_run32_eq : (box27662_14_gram14_run0.bind (run row27662Orientation.signs 32 0xb3a6a3b563b5b3a5b395ba7565a3b593a781b32195406320a3b8a1b8b7a895b7b27660b5b175b394b194b09465a3b5939753504376b265a26052ba81a781a7514031)) = box27662_14_gram14_run32 := by decide +kernel

private def box27662_14_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_14_gram14_run32.bind (run row27662Orientation.signs 1 0xb3a6))).map Grid.toRows)
private def box27662_14_gram14_run64 : Option (Grid 12) := box27662_14_gram14_run64Rows.map Grid.ofRows
private theorem box27662_14_gram14_run64_eq : (box27662_14_gram14_run32.bind (run row27662Orientation.signs 1 0xb3a6)) = box27662_14_gram14_run64 := by decide +kernel

private theorem box27662_14_gram14_run : box27662_14_gram12_right.bind (run row27662Orientation.signs 65 0xb3a6a3b563b5b3a5b395ba7565a3b593a781b32195406320a3b8a1b8b7a895b7b27660b5b175b394b194b09465a3b5939753504376b265a26052ba81a781a7514031b3215321435095406320a1b8b7a8b5a8b4a8b1a8a2b6b276a475b175a175b394504376b263526052a781a481b281b081ba71b57185718471547143715271a751) = box27662_14_gram14_run64 :=
  run_from_eq row27662Orientation.signs 32 33 0xb3a6a3b563b5b3a5b395ba7565a3b593a781b32195406320a3b8a1b8b7a895b7b27660b5b175b394b194b09465a3b5939753504376b265a26052ba81a781a7514031b3215321435095406320a1b8b7a8b5a8b4a8b1a8a2b6b276a475b175a175b394504376b263526052a781a481b281b081ba71b57185718471547143715271a751 box27662_14_gram14_run0_eq (run_from_eq row27662Orientation.signs 32 1 0xb3a6a3b563b5b3a5b395ba7565a3b593a781b32195406320a3b8a1b8b7a895b7b27660b5b175b394b194b09465a3b5939753504376b265a26052ba81a781a7514031 box27662_14_gram14_run32_eq (box27662_14_gram14_run64_eq))

def box27662_14_gram14 : Tree 12 := .close 65 0xb3a6a3b563b5b3a5b395ba7565a3b593a781b32195406320a3b8a1b8b7a895b7b27660b5b175b394b194b09465a3b5939753504376b265a26052ba81a781a7514031b3215321435095406320a1b8b7a8b5a8b4a8b1a8a2b6b276a475b175a175b394504376b263526052a781a481b281b081ba71b57185718471547143715271a751
private theorem box27662_14_gram14_checked : box27662_14_gram14.checkToFrom row27662Orientation.signs (fun _ => false) box27662_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box27662_14_gram14_run (by decide +kernel)

def box27662_14_gram12 : Tree 12 := .split 148 0xa1b8b7a8a175b194ba93b4a8a475b175a781a481a751a9b8a1b8b5a8b175a175b19498a3b5938573b4a8b497a475a953975381327132a781a481a75185215321954021303210a1b8b5a8b175a175b194b59385738273b4a8b497a475a7539753504381327132a781a481547143714031852153214350954021303210a1b8b5a8b197b175b1948573827397535043813271325471437140318521532150214350954021303210b5a8b4a8b497a475ba93b593827381327132a48154714371403185215021435021303210a9b8ba938273b073a9535043813271324371532150214350984021303210a9758273a75397535043a98271329231403153215021435021303210a9b8b193827395415021984021303210b397b08398739573917321738073437132717031 1 7 (-85900509409801) box27662_14_gram13 box27662_14_gram14
private theorem box27662_14_gram12_checked : box27662_14_gram12.checkToFrom row27662Orientation.signs (fun _ => false) box27662_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box27662_14_gram12_run box27662_14_gram12_left_eq box27662_14_gram12_right_eq box27662_14_gram13_checked box27662_14_gram14_checked

def box27662_14_gram6 : Tree 12 := .split 11 0x3210213032105021213032102130ba82547182713271 3 7 (97850110180808) box27662_14_gram7 box27662_14_gram12
private theorem box27662_14_gram6_checked : box27662_14_gram6.checkToFrom row27662Orientation.signs (fun _ => false) box27662_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box27662_14_gram6_run box27662_14_gram6_left_eq box27662_14_gram6_right_eq box27662_14_gram7_checked box27662_14_gram12_checked

private def box27662_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_14_gram5_right.bind (run row27662Orientation.signs 2 0x51745471))).map Grid.toRows)
private def box27662_14_gram15_run0 : Option (Grid 12) := box27662_14_gram15_run0Rows.map Grid.ofRows
private theorem box27662_14_gram15_run0_eq : (box27662_14_gram5_right.bind (run row27662Orientation.signs 2 0x51745471)) = box27662_14_gram15_run0 := by decide +kernel

private theorem box27662_14_gram15_run : box27662_14_gram5_right.bind (run row27662Orientation.signs 2 0x51745471) = box27662_14_gram15_run0 :=
  box27662_14_gram15_run0_eq

def box27662_14_gram15 : Tree 12 := .close 2 0x51745471
private theorem box27662_14_gram15_checked : box27662_14_gram15.checkToFrom row27662Orientation.signs (fun _ => false) box27662_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box27662_14_gram15_run (by decide +kernel)

def box27662_14_gram5 : Tree 12 := .split 0 0x0 1 7 (-71304031510014) box27662_14_gram6 box27662_14_gram15
private theorem box27662_14_gram5_checked : box27662_14_gram5.checkToFrom row27662Orientation.signs (fun _ => false) box27662_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box27662_14_gram5_run box27662_14_gram5_left_eq box27662_14_gram5_right_eq box27662_14_gram6_checked box27662_14_gram15_checked

def box27662_14_gram3 : Tree 12 := .split 1 0x5471 3 7 (76139246397430) box27662_14_gram4 box27662_14_gram5
private theorem box27662_14_gram3_checked : box27662_14_gram3.checkToFrom row27662Orientation.signs (fun _ => false) box27662_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27662_14_gram3_run box27662_14_gram3_left_eq box27662_14_gram3_right_eq box27662_14_gram4_checked box27662_14_gram5_checked

def box27662_14_gram1 : Tree 12 := .split 0 0x0 1 7 (-113829700761318) box27662_14_gram2 box27662_14_gram3
private theorem box27662_14_gram1_checked : box27662_14_gram1.checkToFrom row27662Orientation.signs (fun _ => false) box27662_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27662_14_gram1_run box27662_14_gram1_left_eq box27662_14_gram1_right_eq box27662_14_gram2_checked box27662_14_gram3_checked

private def box27662_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_14_gram0_right.bind (run row27662Orientation.signs 21 0x321032752130531052103210327550949054547340515021439021305310521032755094905495735473))).map Grid.toRows)
private def box27662_14_gram16_run0 : Option (Grid 12) := box27662_14_gram16_run0Rows.map Grid.ofRows
private theorem box27662_14_gram16_run0_eq : (box27662_14_gram0_right.bind (run row27662Orientation.signs 21 0x321032752130531052103210327550949054547340515021439021305310521032755094905495735473)) = box27662_14_gram16_run0 := by decide +kernel

private theorem box27662_14_gram16_run : box27662_14_gram0_right.bind (run row27662Orientation.signs 21 0x321032752130531052103210327550949054547340515021439021305310521032755094905495735473) = box27662_14_gram16_run0 :=
  box27662_14_gram16_run0_eq

def box27662_14_gram16 : Tree 12 := .close 21 0x321032752130531052103210327550949054547340515021439021305310521032755094905495735473
private theorem box27662_14_gram16_checked : box27662_14_gram16.checkToFrom row27662Orientation.signs (fun _ => false) box27662_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box27662_14_gram16_run (by decide +kernel)

def box27662_14_gram0 : Tree 12 := .split 11 0x9574a48150212150321092b7b57697b4b38476b2a152 3 7 (119560973964187) box27662_14_gram1 box27662_14_gram16
private theorem box27662_14_gram0_checked : box27662_14_gram0.checkToFrom row27662Orientation.signs (fun _ => false) box27662_14_start = true :=
  Tree.checkToFrom_split_eq box27662_14_gram0_run box27662_14_gram0_left_eq box27662_14_gram0_right_eq box27662_14_gram1_checked box27662_14_gram16_checked

def box27662_14 : CoherenceTree 12 := .box box27662_14_gram0

theorem box27662_14_checked : box27662_14.withAngles row27662Pattern row27662Orientation.signs row27662Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27662Pattern) (s := row27662Orientation.signs) (cuts := row27662Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27662_14_gram0)
    box27662_14_start_eq box27662_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
