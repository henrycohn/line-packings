module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18116 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18116_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18116Pattern row18116Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box18116_13_start : Option (Grid 12) := box18116_13_startRows.map Grid.ofRows
private theorem box18116_13_start_eq : (some (angleStart row18116Pattern row18116Cuts (208590549928640, 208959985835573))) = box18116_13_start := by decide +kernel

private def box18116_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_13_start.bind (run row18116Orientation.signs 24 0xa3b4215342312130321021533210b4a9215342302130321042532153904354a1748170813251a0418041723021303210))).map Grid.toRows)
private def box18116_13_gram0_run0 : Option (Grid 12) := box18116_13_gram0_run0Rows.map Grid.ofRows
private theorem box18116_13_gram0_run0_eq : (box18116_13_start.bind (run row18116Orientation.signs 24 0xa3b4215342312130321021533210b4a9215342302130321042532153904354a1748170813251a0418041723021303210)) = box18116_13_gram0_run0 := by decide +kernel

private theorem box18116_13_gram0_run : box18116_13_start.bind (run row18116Orientation.signs 24 0xa3b4215342312130321021533210b4a9215342302130321042532153904354a1748170813251a0418041723021303210) = box18116_13_gram0_run0 :=
  box18116_13_gram0_run0_eq

private def box18116_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_13_gram0_run0 0 0 0 6 (107591075434027) false).map Grid.toRows)
private def box18116_13_gram0_left : Option (Grid 12) := box18116_13_gram0_leftRows.map Grid.ofRows
private theorem box18116_13_gram0_left_eq : splitChild? row18116Orientation.signs box18116_13_gram0_run0 0 0 0 6 (107591075434027) false = box18116_13_gram0_left := by decide +kernel

private def box18116_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_13_gram0_run0 0 0 0 6 (107591075434027) true).map Grid.toRows)
private def box18116_13_gram0_right : Option (Grid 12) := box18116_13_gram0_rightRows.map Grid.ofRows
private theorem box18116_13_gram0_right_eq : splitChild? row18116Orientation.signs box18116_13_gram0_run0 0 0 0 6 (107591075434027) true = box18116_13_gram0_right := by decide +kernel

private def box18116_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_13_gram0_left.bind (run row18116Orientation.signs 21 0xa0522130541042103210a254215350212130421032102153213032102153213032102153213063203210))).map Grid.toRows)
private def box18116_13_gram1_run0 : Option (Grid 12) := box18116_13_gram1_run0Rows.map Grid.ofRows
private theorem box18116_13_gram1_run0_eq : (box18116_13_gram0_left.bind (run row18116Orientation.signs 21 0xa0522130541042103210a254215350212130421032102153213032102153213032102153213063203210)) = box18116_13_gram1_run0 := by decide +kernel

private theorem box18116_13_gram1_run : box18116_13_gram0_left.bind (run row18116Orientation.signs 21 0xa0522130541042103210a254215350212130421032102153213032102153213032102153213063203210) = box18116_13_gram1_run0 :=
  box18116_13_gram1_run0_eq

private def box18116_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_13_gram1_run0 0 0 4 6 (-131144320349063) false).map Grid.toRows)
private def box18116_13_gram1_left : Option (Grid 12) := box18116_13_gram1_leftRows.map Grid.ofRows
private theorem box18116_13_gram1_left_eq : splitChild? row18116Orientation.signs box18116_13_gram1_run0 0 0 4 6 (-131144320349063) false = box18116_13_gram1_left := by decide +kernel

private def box18116_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_13_gram1_run0 0 0 4 6 (-131144320349063) true).map Grid.toRows)
private def box18116_13_gram1_right : Option (Grid 12) := box18116_13_gram1_rightRows.map Grid.ofRows
private theorem box18116_13_gram1_right_eq : splitChild? row18116Orientation.signs box18116_13_gram1_run0 0 0 4 6 (-131144320349063) true = box18116_13_gram1_right := by decide +kernel

private theorem box18116_13_gram2_run : box18116_13_gram1_left.bind (run row18116Orientation.signs 0 0x0) = box18116_13_gram1_left :=
  run_from_zero row18116Orientation.signs 0 box18116_13_gram1_left

private def box18116_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_13_gram1_left 0 0 0 6 (67636683768177) false).map Grid.toRows)
private def box18116_13_gram2_left : Option (Grid 12) := box18116_13_gram2_leftRows.map Grid.ofRows
private theorem box18116_13_gram2_left_eq : splitChild? row18116Orientation.signs box18116_13_gram1_left 0 0 0 6 (67636683768177) false = box18116_13_gram2_left := by decide +kernel

private def box18116_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_13_gram1_left 0 0 0 6 (67636683768177) true).map Grid.toRows)
private def box18116_13_gram2_right : Option (Grid 12) := box18116_13_gram2_rightRows.map Grid.ofRows
private theorem box18116_13_gram2_right_eq : splitChild? row18116Orientation.signs box18116_13_gram1_left 0 0 0 6 (67636683768177) true = box18116_13_gram2_right := by decide +kernel

private theorem box18116_13_gram3_run : box18116_13_gram2_left.bind (run row18116Orientation.signs 0 0x0) = box18116_13_gram2_left :=
  run_from_zero row18116Orientation.signs 0 box18116_13_gram2_left

private def box18116_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_13_gram2_left 0 0 4 6 (-170052153092318) false).map Grid.toRows)
private def box18116_13_gram3_left : Option (Grid 12) := box18116_13_gram3_leftRows.map Grid.ofRows
private theorem box18116_13_gram3_left_eq : splitChild? row18116Orientation.signs box18116_13_gram2_left 0 0 4 6 (-170052153092318) false = box18116_13_gram3_left := by decide +kernel

private def box18116_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_13_gram2_left 0 0 4 6 (-170052153092318) true).map Grid.toRows)
private def box18116_13_gram3_right : Option (Grid 12) := box18116_13_gram3_rightRows.map Grid.ofRows
private theorem box18116_13_gram3_right_eq : splitChild? row18116Orientation.signs box18116_13_gram2_left 0 0 4 6 (-170052153092318) true = box18116_13_gram3_right := by decide +kernel

private def box18116_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_13_gram3_left.bind (run row18116Orientation.signs 5 0x60949084986490648064))).map Grid.toRows)
private def box18116_13_gram4_run0 : Option (Grid 12) := box18116_13_gram4_run0Rows.map Grid.ofRows
private theorem box18116_13_gram4_run0_eq : (box18116_13_gram3_left.bind (run row18116Orientation.signs 5 0x60949084986490648064)) = box18116_13_gram4_run0 := by decide +kernel

private theorem box18116_13_gram4_run : box18116_13_gram3_left.bind (run row18116Orientation.signs 5 0x60949084986490648064) = box18116_13_gram4_run0 :=
  box18116_13_gram4_run0_eq

def box18116_13_gram4 : Tree 12 := .close 5 0x60949084986490648064
private theorem box18116_13_gram4_checked : box18116_13_gram4.checkToFrom row18116Orientation.signs (fun _ => false) box18116_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box18116_13_gram4_run (by decide +kernel)

private def box18116_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_13_gram3_right.bind (run row18116Orientation.signs 3 0x706470437460))).map Grid.toRows)
private def box18116_13_gram5_run0 : Option (Grid 12) := box18116_13_gram5_run0Rows.map Grid.ofRows
private theorem box18116_13_gram5_run0_eq : (box18116_13_gram3_right.bind (run row18116Orientation.signs 3 0x706470437460)) = box18116_13_gram5_run0 := by decide +kernel

private theorem box18116_13_gram5_run : box18116_13_gram3_right.bind (run row18116Orientation.signs 3 0x706470437460) = box18116_13_gram5_run0 :=
  box18116_13_gram5_run0_eq

def box18116_13_gram5 : Tree 12 := .close 3 0x706470437460
private theorem box18116_13_gram5_checked : box18116_13_gram5.checkToFrom row18116Orientation.signs (fun _ => false) box18116_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box18116_13_gram5_run (by decide +kernel)

def box18116_13_gram3 : Tree 12 := .split 0 0x0 4 6 (-170052153092318) box18116_13_gram4 box18116_13_gram5
private theorem box18116_13_gram3_checked : box18116_13_gram3.checkToFrom row18116Orientation.signs (fun _ => false) box18116_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box18116_13_gram3_run box18116_13_gram3_left_eq box18116_13_gram3_right_eq box18116_13_gram4_checked box18116_13_gram5_checked

private def box18116_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_13_gram2_right.bind (run row18116Orientation.signs 3 0x653265206320))).map Grid.toRows)
private def box18116_13_gram6_run0 : Option (Grid 12) := box18116_13_gram6_run0Rows.map Grid.ofRows
private theorem box18116_13_gram6_run0_eq : (box18116_13_gram2_right.bind (run row18116Orientation.signs 3 0x653265206320)) = box18116_13_gram6_run0 := by decide +kernel

private theorem box18116_13_gram6_run : box18116_13_gram2_right.bind (run row18116Orientation.signs 3 0x653265206320) = box18116_13_gram6_run0 :=
  box18116_13_gram6_run0_eq

private def box18116_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_13_gram6_run0 0 0 4 6 (-170052153092318) false).map Grid.toRows)
private def box18116_13_gram6_left : Option (Grid 12) := box18116_13_gram6_leftRows.map Grid.ofRows
private theorem box18116_13_gram6_left_eq : splitChild? row18116Orientation.signs box18116_13_gram6_run0 0 0 4 6 (-170052153092318) false = box18116_13_gram6_left := by decide +kernel

private def box18116_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_13_gram6_run0 0 0 4 6 (-170052153092318) true).map Grid.toRows)
private def box18116_13_gram6_right : Option (Grid 12) := box18116_13_gram6_rightRows.map Grid.ofRows
private theorem box18116_13_gram6_right_eq : splitChild? row18116Orientation.signs box18116_13_gram6_run0 0 0 4 6 (-170052153092318) true = box18116_13_gram6_right := by decide +kernel

private theorem box18116_13_gram7_run : box18116_13_gram6_left.bind (run row18116Orientation.signs 0 0x0) = box18116_13_gram6_left :=
  run_from_zero row18116Orientation.signs 0 box18116_13_gram6_left

private def box18116_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_13_gram6_left 0 0 0 6 (87613879601102) false).map Grid.toRows)
private def box18116_13_gram7_left : Option (Grid 12) := box18116_13_gram7_leftRows.map Grid.ofRows
private theorem box18116_13_gram7_left_eq : splitChild? row18116Orientation.signs box18116_13_gram6_left 0 0 0 6 (87613879601102) false = box18116_13_gram7_left := by decide +kernel

private def box18116_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_13_gram6_left 0 0 0 6 (87613879601102) true).map Grid.toRows)
private def box18116_13_gram7_right : Option (Grid 12) := box18116_13_gram7_rightRows.map Grid.ofRows
private theorem box18116_13_gram7_right_eq : splitChild? row18116Orientation.signs box18116_13_gram6_left 0 0 0 6 (87613879601102) true = box18116_13_gram7_right := by decide +kernel

private def box18116_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_13_gram7_left.bind (run row18116Orientation.signs 4 0x8640809690648064))).map Grid.toRows)
private def box18116_13_gram8_run0 : Option (Grid 12) := box18116_13_gram8_run0Rows.map Grid.ofRows
private theorem box18116_13_gram8_run0_eq : (box18116_13_gram7_left.bind (run row18116Orientation.signs 4 0x8640809690648064)) = box18116_13_gram8_run0 := by decide +kernel

private theorem box18116_13_gram8_run : box18116_13_gram7_left.bind (run row18116Orientation.signs 4 0x8640809690648064) = box18116_13_gram8_run0 :=
  box18116_13_gram8_run0_eq

def box18116_13_gram8 : Tree 12 := .close 4 0x8640809690648064
private theorem box18116_13_gram8_checked : box18116_13_gram8.checkToFrom row18116Orientation.signs (fun _ => false) box18116_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box18116_13_gram8_run (by decide +kernel)

private def box18116_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_13_gram7_right.bind (run row18116Orientation.signs 3 0x653263206120))).map Grid.toRows)
private def box18116_13_gram9_run0 : Option (Grid 12) := box18116_13_gram9_run0Rows.map Grid.ofRows
private theorem box18116_13_gram9_run0_eq : (box18116_13_gram7_right.bind (run row18116Orientation.signs 3 0x653263206120)) = box18116_13_gram9_run0 := by decide +kernel

private theorem box18116_13_gram9_run : box18116_13_gram7_right.bind (run row18116Orientation.signs 3 0x653263206120) = box18116_13_gram9_run0 :=
  box18116_13_gram9_run0_eq

private def box18116_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_13_gram9_run0 0 0 4 6 (-189506069463946) false).map Grid.toRows)
private def box18116_13_gram9_left : Option (Grid 12) := box18116_13_gram9_leftRows.map Grid.ofRows
private theorem box18116_13_gram9_left_eq : splitChild? row18116Orientation.signs box18116_13_gram9_run0 0 0 4 6 (-189506069463946) false = box18116_13_gram9_left := by decide +kernel

private def box18116_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_13_gram9_run0 0 0 4 6 (-189506069463946) true).map Grid.toRows)
private def box18116_13_gram9_right : Option (Grid 12) := box18116_13_gram9_rightRows.map Grid.ofRows
private theorem box18116_13_gram9_right_eq : splitChild? row18116Orientation.signs box18116_13_gram9_run0 0 0 4 6 (-189506069463946) true = box18116_13_gram9_right := by decide +kernel

private def box18116_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_13_gram9_left.bind (run row18116Orientation.signs 32 0x4096609490649042423132402130428692634231829032402130631042104286619482939263906321538062913282903240213061206310421042866194926390632153806291328290324021306120631042104286619482939263906321538062913232406310428661949132829092639063806263108296839461949184986492636340))).map Grid.toRows)
private def box18116_13_gram10_run0 : Option (Grid 12) := box18116_13_gram10_run0Rows.map Grid.ofRows
private theorem box18116_13_gram10_run0_eq : (box18116_13_gram9_left.bind (run row18116Orientation.signs 32 0x4096609490649042423132402130428692634231829032402130631042104286619482939263906321538062913282903240213061206310421042866194926390632153806291328290324021306120631042104286619482939263906321538062913232406310428661949132829092639063806263108296839461949184986492636340)) = box18116_13_gram10_run0 := by decide +kernel

private def box18116_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_13_gram10_run0.bind (run row18116Orientation.signs 32 0x40966094906490424231324021304286926342318290324021306310421042866194829392639063215380629132829032402130612063104210428661949263906321538062))).map Grid.toRows)
private def box18116_13_gram10_run32 : Option (Grid 12) := box18116_13_gram10_run32Rows.map Grid.ofRows
private theorem box18116_13_gram10_run32_eq : (box18116_13_gram10_run0.bind (run row18116Orientation.signs 32 0x40966094906490424231324021304286926342318290324021306310421042866194829392639063215380629132829032402130612063104210428661949263906321538062)) = box18116_13_gram10_run32 := by decide +kernel

private def box18116_13_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_13_gram10_run32.bind (run row18116Orientation.signs 3 0x409660949064))).map Grid.toRows)
private def box18116_13_gram10_run64 : Option (Grid 12) := box18116_13_gram10_run64Rows.map Grid.ofRows
private theorem box18116_13_gram10_run64_eq : (box18116_13_gram10_run32.bind (run row18116Orientation.signs 3 0x409660949064)) = box18116_13_gram10_run64 := by decide +kernel

private theorem box18116_13_gram10_run : box18116_13_gram9_left.bind (run row18116Orientation.signs 67 0x4096609490649042423132402130428692634231829032402130631042104286619482939263906321538062913282903240213061206310421042866194926390632153806291328290324021306120631042104286619482939263906321538062913232406310428661949132829092639063806263108296839461949184986492636340) = box18116_13_gram10_run64 :=
  run_from_eq row18116Orientation.signs 32 35 0x4096609490649042423132402130428692634231829032402130631042104286619482939263906321538062913282903240213061206310421042866194926390632153806291328290324021306120631042104286619482939263906321538062913232406310428661949132829092639063806263108296839461949184986492636340 box18116_13_gram10_run0_eq (run_from_eq row18116Orientation.signs 32 3 0x40966094906490424231324021304286926342318290324021306310421042866194829392639063215380629132829032402130612063104210428661949263906321538062 box18116_13_gram10_run32_eq (box18116_13_gram10_run64_eq))

def box18116_13_gram10 : Tree 12 := .close 67 0x4096609490649042423132402130428692634231829032402130631042104286619482939263906321538062913282903240213061206310421042866194926390632153806291328290324021306120631042104286619482939263906321538062913232406310428661949132829092639063806263108296839461949184986492636340
private theorem box18116_13_gram10_checked : box18116_13_gram10.checkToFrom row18116Orientation.signs (fun _ => false) box18116_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box18116_13_gram10_run (by decide +kernel)

private def box18116_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_13_gram9_right.bind (run row18116Orientation.signs 4 0x5042504154604260))).map Grid.toRows)
private def box18116_13_gram11_run0 : Option (Grid 12) := box18116_13_gram11_run0Rows.map Grid.ofRows
private theorem box18116_13_gram11_run0_eq : (box18116_13_gram9_right.bind (run row18116Orientation.signs 4 0x5042504154604260)) = box18116_13_gram11_run0 := by decide +kernel

private theorem box18116_13_gram11_run : box18116_13_gram9_right.bind (run row18116Orientation.signs 4 0x5042504154604260) = box18116_13_gram11_run0 :=
  box18116_13_gram11_run0_eq

def box18116_13_gram11 : Tree 12 := .close 4 0x5042504154604260
private theorem box18116_13_gram11_checked : box18116_13_gram11.checkToFrom row18116Orientation.signs (fun _ => false) box18116_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box18116_13_gram11_run (by decide +kernel)

def box18116_13_gram9 : Tree 12 := .split 3 0x653263206120 4 6 (-189506069463946) box18116_13_gram10 box18116_13_gram11
private theorem box18116_13_gram9_checked : box18116_13_gram9.checkToFrom row18116Orientation.signs (fun _ => false) box18116_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box18116_13_gram9_run box18116_13_gram9_left_eq box18116_13_gram9_right_eq box18116_13_gram10_checked box18116_13_gram11_checked

def box18116_13_gram7 : Tree 12 := .split 0 0x0 0 6 (87613879601102) box18116_13_gram8 box18116_13_gram9
private theorem box18116_13_gram7_checked : box18116_13_gram7.checkToFrom row18116Orientation.signs (fun _ => false) box18116_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box18116_13_gram7_run box18116_13_gram7_left_eq box18116_13_gram7_right_eq box18116_13_gram8_checked box18116_13_gram9_checked

private def box18116_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_13_gram6_right.bind (run row18116Orientation.signs 10 0x6094908498649064806480626052504154606540))).map Grid.toRows)
private def box18116_13_gram12_run0 : Option (Grid 12) := box18116_13_gram12_run0Rows.map Grid.ofRows
private theorem box18116_13_gram12_run0_eq : (box18116_13_gram6_right.bind (run row18116Orientation.signs 10 0x6094908498649064806480626052504154606540)) = box18116_13_gram12_run0 := by decide +kernel

private theorem box18116_13_gram12_run : box18116_13_gram6_right.bind (run row18116Orientation.signs 10 0x6094908498649064806480626052504154606540) = box18116_13_gram12_run0 :=
  box18116_13_gram12_run0_eq

def box18116_13_gram12 : Tree 12 := .close 10 0x6094908498649064806480626052504154606540
private theorem box18116_13_gram12_checked : box18116_13_gram12.checkToFrom row18116Orientation.signs (fun _ => false) box18116_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box18116_13_gram12_run (by decide +kernel)

def box18116_13_gram6 : Tree 12 := .split 3 0x653265206320 4 6 (-170052153092318) box18116_13_gram7 box18116_13_gram12
private theorem box18116_13_gram6_checked : box18116_13_gram6.checkToFrom row18116Orientation.signs (fun _ => false) box18116_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box18116_13_gram6_run box18116_13_gram6_left_eq box18116_13_gram6_right_eq box18116_13_gram7_checked box18116_13_gram12_checked

def box18116_13_gram2 : Tree 12 := .split 0 0x0 0 6 (67636683768177) box18116_13_gram3 box18116_13_gram6
private theorem box18116_13_gram2_checked : box18116_13_gram2.checkToFrom row18116Orientation.signs (fun _ => false) box18116_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box18116_13_gram2_run box18116_13_gram2_left_eq box18116_13_gram2_right_eq box18116_13_gram3_checked box18116_13_gram6_checked

private def box18116_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_13_gram1_right.bind (run row18116Orientation.signs 12 0x932092869086807660a4a694986470646473635260526540))).map Grid.toRows)
private def box18116_13_gram13_run0 : Option (Grid 12) := box18116_13_gram13_run0Rows.map Grid.ofRows
private theorem box18116_13_gram13_run0_eq : (box18116_13_gram1_right.bind (run row18116Orientation.signs 12 0x932092869086807660a4a694986470646473635260526540)) = box18116_13_gram13_run0 := by decide +kernel

private theorem box18116_13_gram13_run : box18116_13_gram1_right.bind (run row18116Orientation.signs 12 0x932092869086807660a4a694986470646473635260526540) = box18116_13_gram13_run0 :=
  box18116_13_gram13_run0_eq

def box18116_13_gram13 : Tree 12 := .close 12 0x932092869086807660a4a694986470646473635260526540
private theorem box18116_13_gram13_checked : box18116_13_gram13.checkToFrom row18116Orientation.signs (fun _ => false) box18116_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box18116_13_gram13_run (by decide +kernel)

def box18116_13_gram1 : Tree 12 := .split 21 0xa0522130541042103210a254215350212130421032102153213032102153213032102153213063203210 4 6 (-131144320349063) box18116_13_gram2 box18116_13_gram13
private theorem box18116_13_gram1_checked : box18116_13_gram1.checkToFrom row18116Orientation.signs (fun _ => false) box18116_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box18116_13_gram1_run box18116_13_gram1_left_eq box18116_13_gram1_right_eq box18116_13_gram2_checked box18116_13_gram13_checked

private def box18116_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_13_gram0_right.bind (run row18116Orientation.signs 32 0x5021213042103210827692637263215361526052653250212130321063979763215321303210639797632153213032106397976321532130321063972153213063203210))).map Grid.toRows)
private def box18116_13_gram14_run0 : Option (Grid 12) := box18116_13_gram14_run0Rows.map Grid.ofRows
private theorem box18116_13_gram14_run0_eq : (box18116_13_gram0_right.bind (run row18116Orientation.signs 32 0x5021213042103210827692637263215361526052653250212130321063979763215321303210639797632153213032106397976321532130321063972153213063203210)) = box18116_13_gram14_run0 := by decide +kernel

private def box18116_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_13_gram14_run0.bind (run row18116Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box18116_13_gram14_run32 : Option (Grid 12) := box18116_13_gram14_run32Rows.map Grid.ofRows
private theorem box18116_13_gram14_run32_eq : (box18116_13_gram14_run0.bind (run row18116Orientation.signs 2 0x50212130)) = box18116_13_gram14_run32 := by decide +kernel

private theorem box18116_13_gram14_run : box18116_13_gram0_right.bind (run row18116Orientation.signs 34 0x5021213042103210827692637263215361526052653250212130321063979763215321303210639797632153213032106397976321532130321063972153213063203210) = box18116_13_gram14_run32 :=
  run_from_eq row18116Orientation.signs 32 2 0x5021213042103210827692637263215361526052653250212130321063979763215321303210639797632153213032106397976321532130321063972153213063203210 box18116_13_gram14_run0_eq (box18116_13_gram14_run32_eq)

private def box18116_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_13_gram14_run32 0 0 4 6 (-131144320349063) false).map Grid.toRows)
private def box18116_13_gram14_left : Option (Grid 12) := box18116_13_gram14_leftRows.map Grid.ofRows
private theorem box18116_13_gram14_left_eq : splitChild? row18116Orientation.signs box18116_13_gram14_run32 0 0 4 6 (-131144320349063) false = box18116_13_gram14_left := by decide +kernel

private def box18116_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_13_gram14_run32 0 0 4 6 (-131144320349063) true).map Grid.toRows)
private def box18116_13_gram14_right : Option (Grid 12) := box18116_13_gram14_rightRows.map Grid.ofRows
private theorem box18116_13_gram14_right_eq : splitChild? row18116Orientation.signs box18116_13_gram14_run32 0 0 4 6 (-131144320349063) true = box18116_13_gram14_right := by decide +kernel

private theorem box18116_13_gram15_run : box18116_13_gram14_left.bind (run row18116Orientation.signs 0 0x0) = box18116_13_gram14_left :=
  run_from_zero row18116Orientation.signs 0 box18116_13_gram14_left

private def box18116_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_13_gram14_left 0 0 0 6 (147544552810110) false).map Grid.toRows)
private def box18116_13_gram15_left : Option (Grid 12) := box18116_13_gram15_leftRows.map Grid.ofRows
private theorem box18116_13_gram15_left_eq : splitChild? row18116Orientation.signs box18116_13_gram14_left 0 0 0 6 (147544552810110) false = box18116_13_gram15_left := by decide +kernel

private def box18116_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_13_gram14_left 0 0 0 6 (147544552810110) true).map Grid.toRows)
private def box18116_13_gram15_right : Option (Grid 12) := box18116_13_gram15_rightRows.map Grid.ofRows
private theorem box18116_13_gram15_right_eq : splitChild? row18116Orientation.signs box18116_13_gram14_left 0 0 0 6 (147544552810110) true = box18116_13_gram15_right := by decide +kernel

private theorem box18116_13_gram16_run : box18116_13_gram15_left.bind (run row18116Orientation.signs 0 0x0) = box18116_13_gram15_left :=
  run_from_zero row18116Orientation.signs 0 box18116_13_gram15_left

private def box18116_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_13_gram15_left 0 0 4 6 (-170052153092318) false).map Grid.toRows)
private def box18116_13_gram16_left : Option (Grid 12) := box18116_13_gram16_leftRows.map Grid.ofRows
private theorem box18116_13_gram16_left_eq : splitChild? row18116Orientation.signs box18116_13_gram15_left 0 0 4 6 (-170052153092318) false = box18116_13_gram16_left := by decide +kernel

private def box18116_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_13_gram15_left 0 0 4 6 (-170052153092318) true).map Grid.toRows)
private def box18116_13_gram16_right : Option (Grid 12) := box18116_13_gram16_rightRows.map Grid.ofRows
private theorem box18116_13_gram16_right_eq : splitChild? row18116Orientation.signs box18116_13_gram15_left 0 0 4 6 (-170052153092318) true = box18116_13_gram16_right := by decide +kernel

private def box18116_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_13_gram16_left.bind (run row18116Orientation.signs 7 0x9132827683949864926372636340))).map Grid.toRows)
private def box18116_13_gram17_run0 : Option (Grid 12) := box18116_13_gram17_run0Rows.map Grid.ofRows
private theorem box18116_13_gram17_run0_eq : (box18116_13_gram16_left.bind (run row18116Orientation.signs 7 0x9132827683949864926372636340)) = box18116_13_gram17_run0 := by decide +kernel

private theorem box18116_13_gram17_run : box18116_13_gram16_left.bind (run row18116Orientation.signs 7 0x9132827683949864926372636340) = box18116_13_gram17_run0 :=
  box18116_13_gram17_run0_eq

private def box18116_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_13_gram17_run0 0 0 0 6 (127567814122068) false).map Grid.toRows)
private def box18116_13_gram17_left : Option (Grid 12) := box18116_13_gram17_leftRows.map Grid.ofRows
private theorem box18116_13_gram17_left_eq : splitChild? row18116Orientation.signs box18116_13_gram17_run0 0 0 0 6 (127567814122068) false = box18116_13_gram17_left := by decide +kernel

private def box18116_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_13_gram17_run0 0 0 0 6 (127567814122068) true).map Grid.toRows)
private def box18116_13_gram17_right : Option (Grid 12) := box18116_13_gram17_rightRows.map Grid.ofRows
private theorem box18116_13_gram17_right_eq : splitChild? row18116Orientation.signs box18116_13_gram17_run0 0 0 0 6 (127567814122068) true = box18116_13_gram17_right := by decide +kernel

private def box18116_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_13_gram17_left.bind (run row18116Orientation.signs 24 0x312021404210428621438290324021304286926382909840324042868062827180718290726092639063706380626340))).map Grid.toRows)
private def box18116_13_gram18_run0 : Option (Grid 12) := box18116_13_gram18_run0Rows.map Grid.ofRows
private theorem box18116_13_gram18_run0_eq : (box18116_13_gram17_left.bind (run row18116Orientation.signs 24 0x312021404210428621438290324021304286926382909840324042868062827180718290726092639063706380626340)) = box18116_13_gram18_run0 := by decide +kernel

private theorem box18116_13_gram18_run : box18116_13_gram17_left.bind (run row18116Orientation.signs 24 0x312021404210428621438290324021304286926382909840324042868062827180718290726092639063706380626340) = box18116_13_gram18_run0 :=
  box18116_13_gram18_run0_eq

def box18116_13_gram18 : Tree 12 := .close 24 0x312021404210428621438290324021304286926382909840324042868062827180718290726092639063706380626340
private theorem box18116_13_gram18_checked : box18116_13_gram18.checkToFrom row18116Orientation.signs (fun _ => false) box18116_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box18116_13_gram18_run (by decide +kernel)

private def box18116_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_13_gram17_right.bind (run row18116Orientation.signs 32 0x751075ba70a8a765716550a46194a074a054a6936473b563756371438062a35261526532502182907480a94032402130421075baa3874286a265a054b56392632153a7438062a352a052653282718071324091405410a3b7b697b397839642868276a265a7b49763746372639063706390625062653263406320))).map Grid.toRows)
private def box18116_13_gram19_run0 : Option (Grid 12) := box18116_13_gram19_run0Rows.map Grid.ofRows
private theorem box18116_13_gram19_run0_eq : (box18116_13_gram17_right.bind (run row18116Orientation.signs 32 0x751075ba70a8a765716550a46194a074a054a6936473b563756371438062a35261526532502182907480a94032402130421075baa3874286a265a054b56392632153a7438062a352a052653282718071324091405410a3b7b697b397839642868276a265a7b49763746372639063706390625062653263406320)) = box18116_13_gram19_run0 := by decide +kernel

private def box18116_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_13_gram19_run0.bind (run row18116Orientation.signs 29 0x751075ba70a8a765716550a46194a074a054a6936473b563756371438062a35261526532502182907480a94032402130421075baa3874286a265))).map Grid.toRows)
private def box18116_13_gram19_run32 : Option (Grid 12) := box18116_13_gram19_run32Rows.map Grid.ofRows
private theorem box18116_13_gram19_run32_eq : (box18116_13_gram19_run0.bind (run row18116Orientation.signs 29 0x751075ba70a8a765716550a46194a074a054a6936473b563756371438062a35261526532502182907480a94032402130421075baa3874286a265)) = box18116_13_gram19_run32 := by decide +kernel

private theorem box18116_13_gram19_run : box18116_13_gram17_right.bind (run row18116Orientation.signs 61 0x751075ba70a8a765716550a46194a074a054a6936473b563756371438062a35261526532502182907480a94032402130421075baa3874286a265a054b56392632153a7438062a352a052653282718071324091405410a3b7b697b397839642868276a265a7b49763746372639063706390625062653263406320) = box18116_13_gram19_run32 :=
  run_from_eq row18116Orientation.signs 32 29 0x751075ba70a8a765716550a46194a074a054a6936473b563756371438062a35261526532502182907480a94032402130421075baa3874286a265a054b56392632153a7438062a352a052653282718071324091405410a3b7b697b397839642868276a265a7b49763746372639063706390625062653263406320 box18116_13_gram19_run0_eq (box18116_13_gram19_run32_eq)

def box18116_13_gram19 : Tree 12 := .close 61 0x751075ba70a8a765716550a46194a074a054a6936473b563756371438062a35261526532502182907480a94032402130421075baa3874286a265a054b56392632153a7438062a352a052653282718071324091405410a3b7b697b397839642868276a265a7b49763746372639063706390625062653263406320
private theorem box18116_13_gram19_checked : box18116_13_gram19.checkToFrom row18116Orientation.signs (fun _ => false) box18116_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box18116_13_gram19_run (by decide +kernel)

def box18116_13_gram17 : Tree 12 := .split 7 0x9132827683949864926372636340 0 6 (127567814122068) box18116_13_gram18 box18116_13_gram19
private theorem box18116_13_gram17_checked : box18116_13_gram17.checkToFrom row18116Orientation.signs (fun _ => false) box18116_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box18116_13_gram17_run box18116_13_gram17_left_eq box18116_13_gram17_right_eq box18116_13_gram18_checked box18116_13_gram19_checked

private def box18116_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_13_gram16_right.bind (run row18116Orientation.signs 6 0x214042868294429698644260))).map Grid.toRows)
private def box18116_13_gram20_run0 : Option (Grid 12) := box18116_13_gram20_run0Rows.map Grid.ofRows
private theorem box18116_13_gram20_run0_eq : (box18116_13_gram16_right.bind (run row18116Orientation.signs 6 0x214042868294429698644260)) = box18116_13_gram20_run0 := by decide +kernel

private theorem box18116_13_gram20_run : box18116_13_gram16_right.bind (run row18116Orientation.signs 6 0x214042868294429698644260) = box18116_13_gram20_run0 :=
  box18116_13_gram20_run0_eq

def box18116_13_gram20 : Tree 12 := .close 6 0x214042868294429698644260
private theorem box18116_13_gram20_checked : box18116_13_gram20.checkToFrom row18116Orientation.signs (fun _ => false) box18116_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box18116_13_gram20_run (by decide +kernel)

def box18116_13_gram16 : Tree 12 := .split 0 0x0 4 6 (-170052153092318) box18116_13_gram17 box18116_13_gram20
private theorem box18116_13_gram16_checked : box18116_13_gram16.checkToFrom row18116Orientation.signs (fun _ => false) box18116_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box18116_13_gram16_run box18116_13_gram16_left_eq box18116_13_gram16_right_eq box18116_13_gram17_checked box18116_13_gram20_checked

private def box18116_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_13_gram15_right.bind (run row18116Orientation.signs 21 0xa3b7b3a5a354b563a743a35254105310a3b7b697b3976397b376a265a7b4b69397637463506265326320))).map Grid.toRows)
private def box18116_13_gram21_run0 : Option (Grid 12) := box18116_13_gram21_run0Rows.map Grid.ofRows
private theorem box18116_13_gram21_run0_eq : (box18116_13_gram15_right.bind (run row18116Orientation.signs 21 0xa3b7b3a5a354b563a743a35254105310a3b7b697b3976397b376a265a7b4b69397637463506265326320)) = box18116_13_gram21_run0 := by decide +kernel

private theorem box18116_13_gram21_run : box18116_13_gram15_right.bind (run row18116Orientation.signs 21 0xa3b7b3a5a354b563a743a35254105310a3b7b697b3976397b376a265a7b4b69397637463506265326320) = box18116_13_gram21_run0 :=
  box18116_13_gram21_run0_eq

def box18116_13_gram21 : Tree 12 := .close 21 0xa3b7b3a5a354b563a743a35254105310a3b7b697b3976397b376a265a7b4b69397637463506265326320
private theorem box18116_13_gram21_checked : box18116_13_gram21.checkToFrom row18116Orientation.signs (fun _ => false) box18116_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box18116_13_gram21_run (by decide +kernel)

def box18116_13_gram15 : Tree 12 := .split 0 0x0 0 6 (147544552810110) box18116_13_gram16 box18116_13_gram21
private theorem box18116_13_gram15_checked : box18116_13_gram15.checkToFrom row18116Orientation.signs (fun _ => false) box18116_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box18116_13_gram15_run box18116_13_gram15_left_eq box18116_13_gram15_right_eq box18116_13_gram16_checked box18116_13_gram21_checked

private def box18116_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_13_gram14_right.bind (run row18116Orientation.signs 7 0x4296928682949864926363416140))).map Grid.toRows)
private def box18116_13_gram22_run0 : Option (Grid 12) := box18116_13_gram22_run0Rows.map Grid.ofRows
private theorem box18116_13_gram22_run0_eq : (box18116_13_gram14_right.bind (run row18116Orientation.signs 7 0x4296928682949864926363416140)) = box18116_13_gram22_run0 := by decide +kernel

private theorem box18116_13_gram22_run : box18116_13_gram14_right.bind (run row18116Orientation.signs 7 0x4296928682949864926363416140) = box18116_13_gram22_run0 :=
  box18116_13_gram22_run0_eq

def box18116_13_gram22 : Tree 12 := .close 7 0x4296928682949864926363416140
private theorem box18116_13_gram22_checked : box18116_13_gram22.checkToFrom row18116Orientation.signs (fun _ => false) box18116_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box18116_13_gram22_run (by decide +kernel)

def box18116_13_gram14 : Tree 12 := .split 34 0x5021213042103210827692637263215361526052653250212130321063979763215321303210639797632153213032106397976321532130321063972153213063203210 4 6 (-131144320349063) box18116_13_gram15 box18116_13_gram22
private theorem box18116_13_gram14_checked : box18116_13_gram14.checkToFrom row18116Orientation.signs (fun _ => false) box18116_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box18116_13_gram14_run box18116_13_gram14_left_eq box18116_13_gram14_right_eq box18116_13_gram15_checked box18116_13_gram22_checked

def box18116_13_gram0 : Tree 12 := .split 24 0xa3b4215342312130321021533210b4a9215342302130321042532153904354a1748170813251a0418041723021303210 0 6 (107591075434027) box18116_13_gram1 box18116_13_gram14
private theorem box18116_13_gram0_checked : box18116_13_gram0.checkToFrom row18116Orientation.signs (fun _ => false) box18116_13_start = true :=
  Tree.checkToFrom_split_eq box18116_13_gram0_run box18116_13_gram0_left_eq box18116_13_gram0_right_eq box18116_13_gram1_checked box18116_13_gram14_checked

def box18116_13 : CoherenceTree 12 := .box box18116_13_gram0

theorem box18116_13_checked : box18116_13.withAngles row18116Pattern row18116Orientation.signs row18116Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18116Pattern) (s := row18116Orientation.signs) (cuts := row18116Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box18116_13_gram0)
    box18116_13_start_eq box18116_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
