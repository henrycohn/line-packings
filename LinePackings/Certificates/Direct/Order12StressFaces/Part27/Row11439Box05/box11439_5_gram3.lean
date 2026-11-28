module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box05.Bounds

/-! # Gram checks for row 11439 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram2_left.bind (run row11439Orientation.signs 1 0x4253))).map Grid.toRows)
private def box11439_5_gram3_run0 : Option (Grid 12) := box11439_5_gram3_run0Rows.map Grid.ofRows
private theorem box11439_5_gram3_run0_eq : (box11439_5_gram2_left.bind (run row11439Orientation.signs 1 0x4253)) = box11439_5_gram3_run0 := by decide +kernel

private theorem box11439_5_gram3_run : box11439_5_gram2_left.bind (run row11439Orientation.signs 1 0x4253) = box11439_5_gram3_run0 :=
  box11439_5_gram3_run0_eq

private def box11439_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram3_run0 0 0 0 5 (65738790323292) false).map Grid.toRows)
private def box11439_5_gram3_left : Option (Grid 12) := box11439_5_gram3_leftRows.map Grid.ofRows
private theorem box11439_5_gram3_left_eq : splitChild? row11439Orientation.signs box11439_5_gram3_run0 0 0 0 5 (65738790323292) false = box11439_5_gram3_left := by decide +kernel

private def box11439_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram3_run0 0 0 0 5 (65738790323292) true).map Grid.toRows)
private def box11439_5_gram3_right : Option (Grid 12) := box11439_5_gram3_rightRows.map Grid.ofRows
private theorem box11439_5_gram3_right_eq : splitChild? row11439Orientation.signs box11439_5_gram3_run0 0 0 0 5 (65738790323292) true = box11439_5_gram3_right := by decide +kernel

private def box11439_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram3_left.bind (run row11439Orientation.signs 20 0x21303210703240318230213043205120321040312130432032104031213032102130321021505310))).map Grid.toRows)
private def box11439_5_gram4_run0 : Option (Grid 12) := box11439_5_gram4_run0Rows.map Grid.ofRows
private theorem box11439_5_gram4_run0_eq : (box11439_5_gram3_left.bind (run row11439Orientation.signs 20 0x21303210703240318230213043205120321040312130432032104031213032102130321021505310)) = box11439_5_gram4_run0 := by decide +kernel

private theorem box11439_5_gram4_run : box11439_5_gram3_left.bind (run row11439Orientation.signs 20 0x21303210703240318230213043205120321040312130432032104031213032102130321021505310) = box11439_5_gram4_run0 :=
  box11439_5_gram4_run0_eq

private def box11439_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram4_run0 0 0 3 10 (-159249262494504) false).map Grid.toRows)
private def box11439_5_gram4_left : Option (Grid 12) := box11439_5_gram4_leftRows.map Grid.ofRows
private theorem box11439_5_gram4_left_eq : splitChild? row11439Orientation.signs box11439_5_gram4_run0 0 0 3 10 (-159249262494504) false = box11439_5_gram4_left := by decide +kernel

private def box11439_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram4_run0 0 0 3 10 (-159249262494504) true).map Grid.toRows)
private def box11439_5_gram4_right : Option (Grid 12) := box11439_5_gram4_rightRows.map Grid.ofRows
private theorem box11439_5_gram4_right_eq : splitChild? row11439Orientation.signs box11439_5_gram4_run0 0 0 3 10 (-159249262494504) true = box11439_5_gram4_right := by decide +kernel

private def box11439_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram4_left.bind (run row11439Orientation.signs 4 0xa783a183815085a3))).map Grid.toRows)
private def box11439_5_gram5_run0 : Option (Grid 12) := box11439_5_gram5_run0Rows.map Grid.ofRows
private theorem box11439_5_gram5_run0_eq : (box11439_5_gram4_left.bind (run row11439Orientation.signs 4 0xa783a183815085a3)) = box11439_5_gram5_run0 := by decide +kernel

private theorem box11439_5_gram5_run : box11439_5_gram4_left.bind (run row11439Orientation.signs 4 0xa783a183815085a3) = box11439_5_gram5_run0 :=
  box11439_5_gram5_run0_eq

private def box11439_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram5_run0 0 0 3 5 (-138512305581273) false).map Grid.toRows)
private def box11439_5_gram5_left : Option (Grid 12) := box11439_5_gram5_leftRows.map Grid.ofRows
private theorem box11439_5_gram5_left_eq : splitChild? row11439Orientation.signs box11439_5_gram5_run0 0 0 3 5 (-138512305581273) false = box11439_5_gram5_left := by decide +kernel

private def box11439_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram5_run0 0 0 3 5 (-138512305581273) true).map Grid.toRows)
private def box11439_5_gram5_right : Option (Grid 12) := box11439_5_gram5_rightRows.map Grid.ofRows
private theorem box11439_5_gram5_right_eq : splitChild? row11439Orientation.signs box11439_5_gram5_run0 0 0 3 5 (-138512305581273) true = box11439_5_gram5_right := by decide +kernel

private def box11439_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram5_left.bind (run row11439Orientation.signs 8 0x538787a585a3a7838753873282318530))).map Grid.toRows)
private def box11439_5_gram6_run0 : Option (Grid 12) := box11439_5_gram6_run0Rows.map Grid.ofRows
private theorem box11439_5_gram6_run0_eq : (box11439_5_gram5_left.bind (run row11439Orientation.signs 8 0x538787a585a3a7838753873282318530)) = box11439_5_gram6_run0 := by decide +kernel

private theorem box11439_5_gram6_run : box11439_5_gram5_left.bind (run row11439Orientation.signs 8 0x538787a585a3a7838753873282318530) = box11439_5_gram6_run0 :=
  box11439_5_gram6_run0_eq

def box11439_5_gram6 : Tree 12 := .close 8 0x538787a585a3a7838753873282318530
private theorem box11439_5_gram6_checked : box11439_5_gram6.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box11439_5_gram6_run (by decide +kernel)

private def box11439_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram5_right.bind (run row11439Orientation.signs 32 0x823121303210218782a572a5a785a783875387328532823185a0713021303210218782a572a5a783a08370838073875381728732853270328271a07185a021508130713082a572a5a7835183a083708380738753a152873285327032a2718271a07185a08130713072a5a783a083708380738753873285327032a071823185a0813072a5a783a08380738753a152873285327032a271a0718231813072a5a783a07380738753a152873285327032a2718231813072a5a783a183708380738753a1528732a2718231815085a38073a7538753))).map Grid.toRows)
private def box11439_5_gram7_run0 : Option (Grid 12) := box11439_5_gram7_run0Rows.map Grid.ofRows
private theorem box11439_5_gram7_run0_eq : (box11439_5_gram5_right.bind (run row11439Orientation.signs 32 0x823121303210218782a572a5a785a783875387328532823185a0713021303210218782a572a5a783a08370838073875381728732853270328271a07185a021508130713082a572a5a7835183a083708380738753a152873285327032a2718271a07185a08130713072a5a783a083708380738753873285327032a071823185a0813072a5a783a08380738753a152873285327032a271a0718231813072a5a783a07380738753a152873285327032a2718231813072a5a783a183708380738753a1528732a2718231815085a38073a7538753)) = box11439_5_gram7_run0 := by decide +kernel

private def box11439_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram7_run0.bind (run row11439Orientation.signs 32 0x823121303210218782a572a5a785a783875387328532823185a0713021303210218782a572a5a783a08370838073875381728732853270328271a07185a021508130713082a572a5a7835183a083708380738753a152873285327032a2718271a07185a08130713072a5a783a083708380738753873285327032a071823185a0813072a5a783a08380738753a15287328532))).map Grid.toRows)
private def box11439_5_gram7_run32 : Option (Grid 12) := box11439_5_gram7_run32Rows.map Grid.ofRows
private theorem box11439_5_gram7_run32_eq : (box11439_5_gram7_run0.bind (run row11439Orientation.signs 32 0x823121303210218782a572a5a785a783875387328532823185a0713021303210218782a572a5a783a08370838073875381728732853270328271a07185a021508130713082a572a5a7835183a083708380738753a152873285327032a2718271a07185a08130713072a5a783a083708380738753873285327032a071823185a0813072a5a783a08380738753a15287328532)) = box11439_5_gram7_run32 := by decide +kernel

private def box11439_5_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram7_run32.bind (run row11439Orientation.signs 32 0x823121303210218782a572a5a785a783875387328532823185a0713021303210218782a572a5a783a08370838073875381728732853270328271a07185a021508130713082a572a5a7835183a08370838073))).map Grid.toRows)
private def box11439_5_gram7_run64 : Option (Grid 12) := box11439_5_gram7_run64Rows.map Grid.ofRows
private theorem box11439_5_gram7_run64_eq : (box11439_5_gram7_run32.bind (run row11439Orientation.signs 32 0x823121303210218782a572a5a785a783875387328532823185a0713021303210218782a572a5a783a08370838073875381728732853270328271a07185a021508130713082a572a5a7835183a08370838073)) = box11439_5_gram7_run64 := by decide +kernel

private def box11439_5_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram7_run64.bind (run row11439Orientation.signs 9 0x823121303210218782a572a5a785a7838753))).map Grid.toRows)
private def box11439_5_gram7_run96 : Option (Grid 12) := box11439_5_gram7_run96Rows.map Grid.ofRows
private theorem box11439_5_gram7_run96_eq : (box11439_5_gram7_run64.bind (run row11439Orientation.signs 9 0x823121303210218782a572a5a785a7838753)) = box11439_5_gram7_run96 := by decide +kernel

private theorem box11439_5_gram7_run : box11439_5_gram5_right.bind (run row11439Orientation.signs 105 0x823121303210218782a572a5a785a783875387328532823185a0713021303210218782a572a5a783a08370838073875381728732853270328271a07185a021508130713082a572a5a7835183a083708380738753a152873285327032a2718271a07185a08130713072a5a783a083708380738753873285327032a071823185a0813072a5a783a08380738753a152873285327032a271a0718231813072a5a783a07380738753a152873285327032a2718231813072a5a783a183708380738753a1528732a2718231815085a38073a7538753) = box11439_5_gram7_run96 :=
  run_from_eq row11439Orientation.signs 32 73 0x823121303210218782a572a5a785a783875387328532823185a0713021303210218782a572a5a783a08370838073875381728732853270328271a07185a021508130713082a572a5a7835183a083708380738753a152873285327032a2718271a07185a08130713072a5a783a083708380738753873285327032a071823185a0813072a5a783a08380738753a152873285327032a271a0718231813072a5a783a07380738753a152873285327032a2718231813072a5a783a183708380738753a1528732a2718231815085a38073a7538753 box11439_5_gram7_run0_eq (run_from_eq row11439Orientation.signs 32 41 0x823121303210218782a572a5a785a783875387328532823185a0713021303210218782a572a5a783a08370838073875381728732853270328271a07185a021508130713082a572a5a7835183a083708380738753a152873285327032a2718271a07185a08130713072a5a783a083708380738753873285327032a071823185a0813072a5a783a08380738753a15287328532 box11439_5_gram7_run32_eq (run_from_eq row11439Orientation.signs 32 9 0x823121303210218782a572a5a785a783875387328532823185a0713021303210218782a572a5a783a08370838073875381728732853270328271a07185a021508130713082a572a5a7835183a08370838073 box11439_5_gram7_run64_eq (box11439_5_gram7_run96_eq)))

def box11439_5_gram7 : Tree 12 := .close 105 0x823121303210218782a572a5a785a783875387328532823185a0713021303210218782a572a5a783a08370838073875381728732853270328271a07185a021508130713082a572a5a7835183a083708380738753a152873285327032a2718271a07185a08130713072a5a783a083708380738753873285327032a071823185a0813072a5a783a08380738753a152873285327032a271a0718231813072a5a783a07380738753a152873285327032a2718231813072a5a783a183708380738753a1528732a2718231815085a38073a7538753
private theorem box11439_5_gram7_checked : box11439_5_gram7.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box11439_5_gram7_run (by decide +kernel)

def box11439_5_gram5 : Tree 12 := .split 4 0xa783a183815085a3 3 5 (-138512305581273) box11439_5_gram6 box11439_5_gram7
private theorem box11439_5_gram5_checked : box11439_5_gram5.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box11439_5_gram5_run box11439_5_gram5_left_eq box11439_5_gram5_right_eq box11439_5_gram6_checked box11439_5_gram7_checked

private def box11439_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram4_right.bind (run row11439Orientation.signs 32 0xa183a152a25121305120321021a5a37581a3a183a152a72181502130321072a521a585a3a183a375a721a183a152a751a25181505120a152a271a183a152815085a3a753a2434320))).map Grid.toRows)
private def box11439_5_gram8_run0 : Option (Grid 12) := box11439_5_gram8_run0Rows.map Grid.ofRows
private theorem box11439_5_gram8_run0_eq : (box11439_5_gram4_right.bind (run row11439Orientation.signs 32 0xa183a152a25121305120321021a5a37581a3a183a152a72181502130321072a521a585a3a183a375a721a183a152a751a25181505120a152a271a183a152815085a3a753a2434320)) = box11439_5_gram8_run0 := by decide +kernel

private def box11439_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram8_run0.bind (run row11439Orientation.signs 4 0xa183a152a2512130))).map Grid.toRows)
private def box11439_5_gram8_run32 : Option (Grid 12) := box11439_5_gram8_run32Rows.map Grid.ofRows
private theorem box11439_5_gram8_run32_eq : (box11439_5_gram8_run0.bind (run row11439Orientation.signs 4 0xa183a152a2512130)) = box11439_5_gram8_run32 := by decide +kernel

private theorem box11439_5_gram8_run : box11439_5_gram4_right.bind (run row11439Orientation.signs 36 0xa183a152a25121305120321021a5a37581a3a183a152a72181502130321072a521a585a3a183a375a721a183a152a751a25181505120a152a271a183a152815085a3a753a2434320) = box11439_5_gram8_run32 :=
  run_from_eq row11439Orientation.signs 32 4 0xa183a152a25121305120321021a5a37581a3a183a152a72181502130321072a521a585a3a183a375a721a183a152a751a25181505120a152a271a183a152815085a3a753a2434320 box11439_5_gram8_run0_eq (box11439_5_gram8_run32_eq)

def box11439_5_gram8 : Tree 12 := .close 36 0xa183a152a25121305120321021a5a37581a3a183a152a72181502130321072a521a585a3a183a375a721a183a152a751a25181505120a152a271a183a152815085a3a753a2434320
private theorem box11439_5_gram8_checked : box11439_5_gram8.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box11439_5_gram8_run (by decide +kernel)

def box11439_5_gram4 : Tree 12 := .split 20 0x21303210703240318230213043205120321040312130432032104031213032102130321021505310 3 10 (-159249262494504) box11439_5_gram5 box11439_5_gram8
private theorem box11439_5_gram4_checked : box11439_5_gram4.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box11439_5_gram4_run box11439_5_gram4_left_eq box11439_5_gram4_right_eq box11439_5_gram5_checked box11439_5_gram8_checked

private def box11439_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram3_right.bind (run row11439Orientation.signs 13 0xa054a24340313240431040314250431040314310405340318530))).map Grid.toRows)
private def box11439_5_gram9_run0 : Option (Grid 12) := box11439_5_gram9_run0Rows.map Grid.ofRows
private theorem box11439_5_gram9_run0_eq : (box11439_5_gram3_right.bind (run row11439Orientation.signs 13 0xa054a24340313240431040314250431040314310405340318530)) = box11439_5_gram9_run0 := by decide +kernel

private theorem box11439_5_gram9_run : box11439_5_gram3_right.bind (run row11439Orientation.signs 13 0xa054a24340313240431040314250431040314310405340318530) = box11439_5_gram9_run0 :=
  box11439_5_gram9_run0_eq

private def box11439_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram9_run0 0 0 3 10 (-159249262494504) false).map Grid.toRows)
private def box11439_5_gram9_left : Option (Grid 12) := box11439_5_gram9_leftRows.map Grid.ofRows
private theorem box11439_5_gram9_left_eq : splitChild? row11439Orientation.signs box11439_5_gram9_run0 0 0 3 10 (-159249262494504) false = box11439_5_gram9_left := by decide +kernel

private def box11439_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram9_run0 0 0 3 10 (-159249262494504) true).map Grid.toRows)
private def box11439_5_gram9_right : Option (Grid 12) := box11439_5_gram9_rightRows.map Grid.ofRows
private theorem box11439_5_gram9_right_eq : splitChild? row11439Orientation.signs box11439_5_gram9_run0 0 0 3 10 (-159249262494504) true = box11439_5_gram9_right := by decide +kernel

private def box11439_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram9_left.bind (run row11439Orientation.signs 3 0x53a885a35310))).map Grid.toRows)
private def box11439_5_gram10_run0 : Option (Grid 12) := box11439_5_gram10_run0Rows.map Grid.ofRows
private theorem box11439_5_gram10_run0_eq : (box11439_5_gram9_left.bind (run row11439Orientation.signs 3 0x53a885a35310)) = box11439_5_gram10_run0 := by decide +kernel

private theorem box11439_5_gram10_run : box11439_5_gram9_left.bind (run row11439Orientation.signs 3 0x53a885a35310) = box11439_5_gram10_run0 :=
  box11439_5_gram10_run0_eq

def box11439_5_gram10 : Tree 12 := .close 3 0x53a885a35310
private theorem box11439_5_gram10_checked : box11439_5_gram10.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box11439_5_gram10_run (by decide +kernel)

private def box11439_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram9_right.bind (run row11439Orientation.signs 8 0x50a880a585a3a043a052403153104310))).map Grid.toRows)
private def box11439_5_gram11_run0 : Option (Grid 12) := box11439_5_gram11_run0Rows.map Grid.ofRows
private theorem box11439_5_gram11_run0_eq : (box11439_5_gram9_right.bind (run row11439Orientation.signs 8 0x50a880a585a3a043a052403153104310)) = box11439_5_gram11_run0 := by decide +kernel

private theorem box11439_5_gram11_run : box11439_5_gram9_right.bind (run row11439Orientation.signs 8 0x50a880a585a3a043a052403153104310) = box11439_5_gram11_run0 :=
  box11439_5_gram11_run0_eq

def box11439_5_gram11 : Tree 12 := .close 8 0x50a880a585a3a043a052403153104310
private theorem box11439_5_gram11_checked : box11439_5_gram11.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box11439_5_gram11_run (by decide +kernel)

def box11439_5_gram9 : Tree 12 := .split 13 0xa054a24340313240431040314250431040314310405340318530 3 10 (-159249262494504) box11439_5_gram10 box11439_5_gram11
private theorem box11439_5_gram9_checked : box11439_5_gram9.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box11439_5_gram9_run box11439_5_gram9_left_eq box11439_5_gram9_right_eq box11439_5_gram10_checked box11439_5_gram11_checked

def box11439_5_gram3 : Tree 12 := .split 1 0x4253 0 5 (65738790323292) box11439_5_gram4 box11439_5_gram9
theorem box11439_5_gram3_checked : box11439_5_gram3.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box11439_5_gram3_run box11439_5_gram3_left_eq box11439_5_gram3_right_eq box11439_5_gram4_checked box11439_5_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
