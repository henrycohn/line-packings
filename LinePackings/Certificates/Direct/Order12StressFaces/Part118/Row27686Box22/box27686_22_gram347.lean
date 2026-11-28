module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_22_gram347_run : box27686_22_gram325_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram325_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram325_right

private def box27686_22_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram325_right 0 0 1 10 (93948630028776) false).map Grid.toRows)
private def box27686_22_gram347_left : Option (Grid 12) := box27686_22_gram347_leftRows.map Grid.ofRows
private theorem box27686_22_gram347_left_eq : splitChild? row27686Orientation.signs box27686_22_gram325_right 0 0 1 10 (93948630028776) false = box27686_22_gram347_left := by decide +kernel

private def box27686_22_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram325_right 0 0 1 10 (93948630028776) true).map Grid.toRows)
private def box27686_22_gram347_right : Option (Grid 12) := box27686_22_gram347_rightRows.map Grid.ofRows
private theorem box27686_22_gram347_right_eq : splitChild? row27686Orientation.signs box27686_22_gram325_right 0 0 1 10 (93948630028776) true = box27686_22_gram347_right := by decide +kernel

private theorem box27686_22_gram348_run : box27686_22_gram347_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram347_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram347_left

private def box27686_22_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram347_left 0 0 1 7 (-93948630028777) false).map Grid.toRows)
private def box27686_22_gram348_left : Option (Grid 12) := box27686_22_gram348_leftRows.map Grid.ofRows
private theorem box27686_22_gram348_left_eq : splitChild? row27686Orientation.signs box27686_22_gram347_left 0 0 1 7 (-93948630028777) false = box27686_22_gram348_left := by decide +kernel

private def box27686_22_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram347_left 0 0 1 7 (-93948630028777) true).map Grid.toRows)
private def box27686_22_gram348_right : Option (Grid 12) := box27686_22_gram348_rightRows.map Grid.ofRows
private theorem box27686_22_gram348_right_eq : splitChild? row27686Orientation.signs box27686_22_gram347_left 0 0 1 7 (-93948630028777) true = box27686_22_gram348_right := by decide +kernel

private def box27686_22_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram348_left.bind (run row27686Orientation.signs 24 0xa981a971a9419731819091809810917497839840981084a7807387a187a3a341849391434371437575a154a1a4717031))).map Grid.toRows)
private def box27686_22_gram349_run0 : Option (Grid 12) := box27686_22_gram349_run0Rows.map Grid.ofRows
private theorem box27686_22_gram349_run0_eq : (box27686_22_gram348_left.bind (run row27686Orientation.signs 24 0xa981a971a9419731819091809810917497839840981084a7807387a187a3a341849391434371437575a154a1a4717031)) = box27686_22_gram349_run0 := by decide +kernel

private theorem box27686_22_gram349_run : box27686_22_gram348_left.bind (run row27686Orientation.signs 24 0xa981a971a9419731819091809810917497839840981084a7807387a187a3a341849391434371437575a154a1a4717031) = box27686_22_gram349_run0 :=
  box27686_22_gram349_run0_eq

def box27686_22_gram349 : Tree 12 := .close 24 0xa981a971a9419731819091809810917497839840981084a7807387a187a3a341849391434371437575a154a1a4717031
private theorem box27686_22_gram349_checked : box27686_22_gram349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram348_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram349_run (by decide +kernel)

private def box27686_22_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram348_right.bind (run row27686Orientation.signs 32 0x91749783917397a187a17391a9819781a9719871973181307194917497839173807387a18091703181307194917497839173807387a1809191809810917497838173807387a198408173807387a184719731403184738173914387a14371437587a375a154a1a471a3717031))).map Grid.toRows)
private def box27686_22_gram350_run0 : Option (Grid 12) := box27686_22_gram350_run0Rows.map Grid.ofRows
private theorem box27686_22_gram350_run0_eq : (box27686_22_gram348_right.bind (run row27686Orientation.signs 32 0x91749783917397a187a17391a9819781a9719871973181307194917497839173807387a18091703181307194917497839173807387a1809191809810917497838173807387a198408173807387a184719731403184738173914387a14371437587a375a154a1a471a3717031)) = box27686_22_gram350_run0 := by decide +kernel

private def box27686_22_gram350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram350_run0.bind (run row27686Orientation.signs 22 0x91749783917397a187a17391a9819781a9719871973181307194917497839173807387a18091703181307194))).map Grid.toRows)
private def box27686_22_gram350_run32 : Option (Grid 12) := box27686_22_gram350_run32Rows.map Grid.ofRows
private theorem box27686_22_gram350_run32_eq : (box27686_22_gram350_run0.bind (run row27686Orientation.signs 22 0x91749783917397a187a17391a9819781a9719871973181307194917497839173807387a18091703181307194)) = box27686_22_gram350_run32 := by decide +kernel

private theorem box27686_22_gram350_run : box27686_22_gram348_right.bind (run row27686Orientation.signs 54 0x91749783917397a187a17391a9819781a9719871973181307194917497839173807387a18091703181307194917497839173807387a1809191809810917497838173807387a198408173807387a184719731403184738173914387a14371437587a375a154a1a471a3717031) = box27686_22_gram350_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x91749783917397a187a17391a9819781a9719871973181307194917497839173807387a18091703181307194917497839173807387a1809191809810917497838173807387a198408173807387a184719731403184738173914387a14371437587a375a154a1a471a3717031 box27686_22_gram350_run0_eq (box27686_22_gram350_run32_eq)

def box27686_22_gram350 : Tree 12 := .close 54 0x91749783917397a187a17391a9819781a9719871973181307194917497839173807387a18091703181307194917497839173807387a1809191809810917497838173807387a198408173807387a184719731403184738173914387a14371437587a375a154a1a471a3717031
private theorem box27686_22_gram350_checked : box27686_22_gram350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram348_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram350_run (by decide +kernel)

def box27686_22_gram348 : Tree 12 := .split 0 0x0 1 7 (-93948630028777) box27686_22_gram349 box27686_22_gram350
private theorem box27686_22_gram348_checked : box27686_22_gram348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram347_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram348_run box27686_22_gram348_left_eq box27686_22_gram348_right_eq box27686_22_gram349_checked box27686_22_gram350_checked

private def box27686_22_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram347_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_22_gram351_run0 : Option (Grid 12) := box27686_22_gram351_run0Rows.map Grid.ofRows
private theorem box27686_22_gram351_run0_eq : (box27686_22_gram347_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_22_gram351_run0 := by decide +kernel

private theorem box27686_22_gram351_run : box27686_22_gram347_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_22_gram351_run0 :=
  box27686_22_gram351_run0_eq

private def box27686_22_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram351_run0 0 0 1 7 (-93948630028777) false).map Grid.toRows)
private def box27686_22_gram351_left : Option (Grid 12) := box27686_22_gram351_leftRows.map Grid.ofRows
private theorem box27686_22_gram351_left_eq : splitChild? row27686Orientation.signs box27686_22_gram351_run0 0 0 1 7 (-93948630028777) false = box27686_22_gram351_left := by decide +kernel

private def box27686_22_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram351_run0 0 0 1 7 (-93948630028777) true).map Grid.toRows)
private def box27686_22_gram351_right : Option (Grid 12) := box27686_22_gram351_rightRows.map Grid.ofRows
private theorem box27686_22_gram351_right_eq : splitChild? row27686Orientation.signs box27686_22_gram351_run0 0 0 1 7 (-93948630028777) true = box27686_22_gram351_right := by decide +kernel

private def box27686_22_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram351_left.bind (run row27686Orientation.signs 2 0xa941a471))).map Grid.toRows)
private def box27686_22_gram352_run0 : Option (Grid 12) := box27686_22_gram352_run0Rows.map Grid.ofRows
private theorem box27686_22_gram352_run0_eq : (box27686_22_gram351_left.bind (run row27686Orientation.signs 2 0xa941a471)) = box27686_22_gram352_run0 := by decide +kernel

private theorem box27686_22_gram352_run : box27686_22_gram351_left.bind (run row27686Orientation.signs 2 0xa941a471) = box27686_22_gram352_run0 :=
  box27686_22_gram352_run0_eq

private def box27686_22_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram352_run0 0 0 3 7 (6571999275863) false).map Grid.toRows)
private def box27686_22_gram352_left : Option (Grid 12) := box27686_22_gram352_leftRows.map Grid.ofRows
private theorem box27686_22_gram352_left_eq : splitChild? row27686Orientation.signs box27686_22_gram352_run0 0 0 3 7 (6571999275863) false = box27686_22_gram352_left := by decide +kernel

private def box27686_22_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram352_run0 0 0 3 7 (6571999275863) true).map Grid.toRows)
private def box27686_22_gram352_right : Option (Grid 12) := box27686_22_gram352_rightRows.map Grid.ofRows
private theorem box27686_22_gram352_right_eq : splitChild? row27686Orientation.signs box27686_22_gram352_run0 0 0 3 7 (6571999275863) true = box27686_22_gram352_right := by decide +kernel

private def box27686_22_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram352_left.bind (run row27686Orientation.signs 5 0x87a39143a37143717031))).map Grid.toRows)
private def box27686_22_gram353_run0 : Option (Grid 12) := box27686_22_gram353_run0Rows.map Grid.ofRows
private theorem box27686_22_gram353_run0_eq : (box27686_22_gram352_left.bind (run row27686Orientation.signs 5 0x87a39143a37143717031)) = box27686_22_gram353_run0 := by decide +kernel

private theorem box27686_22_gram353_run : box27686_22_gram352_left.bind (run row27686Orientation.signs 5 0x87a39143a37143717031) = box27686_22_gram353_run0 :=
  box27686_22_gram353_run0_eq

private def box27686_22_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram353_run0 0 0 1 10 (105357406632722) false).map Grid.toRows)
private def box27686_22_gram353_left : Option (Grid 12) := box27686_22_gram353_leftRows.map Grid.ofRows
private theorem box27686_22_gram353_left_eq : splitChild? row27686Orientation.signs box27686_22_gram353_run0 0 0 1 10 (105357406632722) false = box27686_22_gram353_left := by decide +kernel

private def box27686_22_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram353_run0 0 0 1 10 (105357406632722) true).map Grid.toRows)
private def box27686_22_gram353_right : Option (Grid 12) := box27686_22_gram353_rightRows.map Grid.ofRows
private theorem box27686_22_gram353_right_eq : splitChild? row27686Orientation.signs box27686_22_gram353_run0 0 0 1 10 (105357406632722) true = box27686_22_gram353_right := by decide +kernel

private def box27686_22_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram353_left.bind (run row27686Orientation.signs 9 0x981091749783807387a198108173807387a1))).map Grid.toRows)
private def box27686_22_gram354_run0 : Option (Grid 12) := box27686_22_gram354_run0Rows.map Grid.ofRows
private theorem box27686_22_gram354_run0_eq : (box27686_22_gram353_left.bind (run row27686Orientation.signs 9 0x981091749783807387a198108173807387a1)) = box27686_22_gram354_run0 := by decide +kernel

private theorem box27686_22_gram354_run : box27686_22_gram353_left.bind (run row27686Orientation.signs 9 0x981091749783807387a198108173807387a1) = box27686_22_gram354_run0 :=
  box27686_22_gram354_run0_eq

def box27686_22_gram354 : Tree 12 := .close 9 0x981091749783807387a198108173807387a1
private theorem box27686_22_gram354_checked : box27686_22_gram354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram353_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram354_run (by decide +kernel)

private def box27686_22_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram353_right.bind (run row27686Orientation.signs 31 0x8031819081a771949174879397839173807387a180919731813091749783807387a18091917497838173874198408493847198108473807387a187a3a341))).map Grid.toRows)
private def box27686_22_gram355_run0 : Option (Grid 12) := box27686_22_gram355_run0Rows.map Grid.ofRows
private theorem box27686_22_gram355_run0_eq : (box27686_22_gram353_right.bind (run row27686Orientation.signs 31 0x8031819081a771949174879397839173807387a180919731813091749783807387a18091917497838173874198408493847198108473807387a187a3a341)) = box27686_22_gram355_run0 := by decide +kernel

private theorem box27686_22_gram355_run : box27686_22_gram353_right.bind (run row27686Orientation.signs 31 0x8031819081a771949174879397839173807387a180919731813091749783807387a18091917497838173874198408493847198108473807387a187a3a341) = box27686_22_gram355_run0 :=
  box27686_22_gram355_run0_eq

def box27686_22_gram355 : Tree 12 := .close 31 0x8031819081a771949174879397839173807387a180919731813091749783807387a18091917497838173874198408493847198108473807387a187a3a341
private theorem box27686_22_gram355_checked : box27686_22_gram355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram353_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram355_run (by decide +kernel)

def box27686_22_gram353 : Tree 12 := .split 5 0x87a39143a37143717031 1 10 (105357406632722) box27686_22_gram354 box27686_22_gram355
private theorem box27686_22_gram353_checked : box27686_22_gram353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram352_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram353_run box27686_22_gram353_left_eq box27686_22_gram353_right_eq box27686_22_gram354_checked box27686_22_gram355_checked

private def box27686_22_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram352_right.bind (run row27686Orientation.signs 8 0x87a3a341403184939143a37143717031))).map Grid.toRows)
private def box27686_22_gram356_run0 : Option (Grid 12) := box27686_22_gram356_run0Rows.map Grid.ofRows
private theorem box27686_22_gram356_run0_eq : (box27686_22_gram352_right.bind (run row27686Orientation.signs 8 0x87a3a341403184939143a37143717031)) = box27686_22_gram356_run0 := by decide +kernel

private theorem box27686_22_gram356_run : box27686_22_gram352_right.bind (run row27686Orientation.signs 8 0x87a3a341403184939143a37143717031) = box27686_22_gram356_run0 :=
  box27686_22_gram356_run0_eq

private def box27686_22_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram356_run0 0 0 1 10 (105357406632722) false).map Grid.toRows)
private def box27686_22_gram356_left : Option (Grid 12) := box27686_22_gram356_leftRows.map Grid.ofRows
private theorem box27686_22_gram356_left_eq : splitChild? row27686Orientation.signs box27686_22_gram356_run0 0 0 1 10 (105357406632722) false = box27686_22_gram356_left := by decide +kernel

private def box27686_22_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram356_run0 0 0 1 10 (105357406632722) true).map Grid.toRows)
private def box27686_22_gram356_right : Option (Grid 12) := box27686_22_gram356_rightRows.map Grid.ofRows
private theorem box27686_22_gram356_right_eq : splitChild? row27686Orientation.signs box27686_22_gram356_run0 0 0 1 10 (105357406632722) true = box27686_22_gram356_right := by decide +kernel

private def box27686_22_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram356_left.bind (run row27686Orientation.signs 10 0x91749783987387a19741918098108173807387a1))).map Grid.toRows)
private def box27686_22_gram357_run0 : Option (Grid 12) := box27686_22_gram357_run0Rows.map Grid.ofRows
private theorem box27686_22_gram357_run0_eq : (box27686_22_gram356_left.bind (run row27686Orientation.signs 10 0x91749783987387a19741918098108173807387a1)) = box27686_22_gram357_run0 := by decide +kernel

private theorem box27686_22_gram357_run : box27686_22_gram356_left.bind (run row27686Orientation.signs 10 0x91749783987387a19741918098108173807387a1) = box27686_22_gram357_run0 :=
  box27686_22_gram357_run0_eq

def box27686_22_gram357 : Tree 12 := .close 10 0x91749783987387a19741918098108173807387a1
private theorem box27686_22_gram357_checked : box27686_22_gram357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram356_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram357_run (by decide +kernel)

private def box27686_22_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram356_right.bind (run row27686Orientation.signs 32 0x91749783917397a187a191748193a983978398739173a3419731a490a94098109174a9839783a073a051a3419840981084a585738073507387a185a175a154a1a471))).map Grid.toRows)
private def box27686_22_gram358_run0 : Option (Grid 12) := box27686_22_gram358_run0Rows.map Grid.ofRows
private theorem box27686_22_gram358_run0_eq : (box27686_22_gram356_right.bind (run row27686Orientation.signs 32 0x91749783917397a187a191748193a983978398739173a3419731a490a94098109174a9839783a073a051a3419840981084a585738073507387a185a175a154a1a471)) = box27686_22_gram358_run0 := by decide +kernel

private def box27686_22_gram358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram358_run0.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27686_22_gram358_run32 : Option (Grid 12) := box27686_22_gram358_run32Rows.map Grid.ofRows
private theorem box27686_22_gram358_run32_eq : (box27686_22_gram358_run0.bind (run row27686Orientation.signs 1 0x9174)) = box27686_22_gram358_run32 := by decide +kernel

private theorem box27686_22_gram358_run : box27686_22_gram356_right.bind (run row27686Orientation.signs 33 0x91749783917397a187a191748193a983978398739173a3419731a490a94098109174a9839783a073a051a3419840981084a585738073507387a185a175a154a1a471) = box27686_22_gram358_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x91749783917397a187a191748193a983978398739173a3419731a490a94098109174a9839783a073a051a3419840981084a585738073507387a185a175a154a1a471 box27686_22_gram358_run0_eq (box27686_22_gram358_run32_eq)

def box27686_22_gram358 : Tree 12 := .close 33 0x91749783917397a187a191748193a983978398739173a3419731a490a94098109174a9839783a073a051a3419840981084a585738073507387a185a175a154a1a471
private theorem box27686_22_gram358_checked : box27686_22_gram358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram356_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram358_run (by decide +kernel)

def box27686_22_gram356 : Tree 12 := .split 8 0x87a3a341403184939143a37143717031 1 10 (105357406632722) box27686_22_gram357 box27686_22_gram358
private theorem box27686_22_gram356_checked : box27686_22_gram356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram352_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram356_run box27686_22_gram356_left_eq box27686_22_gram356_right_eq box27686_22_gram357_checked box27686_22_gram358_checked

def box27686_22_gram352 : Tree 12 := .split 2 0xa941a471 3 7 (6571999275863) box27686_22_gram353 box27686_22_gram356
private theorem box27686_22_gram352_checked : box27686_22_gram352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram351_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram352_run box27686_22_gram352_left_eq box27686_22_gram352_right_eq box27686_22_gram353_checked box27686_22_gram356_checked

private theorem box27686_22_gram359_run : box27686_22_gram351_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram351_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram351_right

private def box27686_22_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram351_right 0 0 3 7 (6571999275863) false).map Grid.toRows)
private def box27686_22_gram359_left : Option (Grid 12) := box27686_22_gram359_leftRows.map Grid.ofRows
private theorem box27686_22_gram359_left_eq : splitChild? row27686Orientation.signs box27686_22_gram351_right 0 0 3 7 (6571999275863) false = box27686_22_gram359_left := by decide +kernel

private def box27686_22_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram351_right 0 0 3 7 (6571999275863) true).map Grid.toRows)
private def box27686_22_gram359_right : Option (Grid 12) := box27686_22_gram359_rightRows.map Grid.ofRows
private theorem box27686_22_gram359_right_eq : splitChild? row27686Orientation.signs box27686_22_gram351_right 0 0 3 7 (6571999275863) true = box27686_22_gram359_right := by decide +kernel

private def box27686_22_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram359_left.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_22_gram360_run0 : Option (Grid 12) := box27686_22_gram360_run0Rows.map Grid.ofRows
private theorem box27686_22_gram360_run0_eq : (box27686_22_gram359_left.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_22_gram360_run0 := by decide +kernel

private theorem box27686_22_gram360_run : box27686_22_gram359_left.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_22_gram360_run0 :=
  box27686_22_gram360_run0_eq

private def box27686_22_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram360_run0 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram360_left : Option (Grid 12) := box27686_22_gram360_leftRows.map Grid.ofRows
private theorem box27686_22_gram360_left_eq : splitChild? row27686Orientation.signs box27686_22_gram360_run0 0 0 1 7 (-82539853424831) false = box27686_22_gram360_left := by decide +kernel

private def box27686_22_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram360_run0 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram360_right : Option (Grid 12) := box27686_22_gram360_rightRows.map Grid.ofRows
private theorem box27686_22_gram360_right_eq : splitChild? row27686Orientation.signs box27686_22_gram360_run0 0 0 1 7 (-82539853424831) true = box27686_22_gram360_right := by decide +kernel

private def box27686_22_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram360_left.bind (run row27686Orientation.signs 29 0x71a8879381939873917387a19731917497839873817387a1817387a1874184939783817384719731981087a384738073914387a1a37143717031))).map Grid.toRows)
private def box27686_22_gram361_run0 : Option (Grid 12) := box27686_22_gram361_run0Rows.map Grid.ofRows
private theorem box27686_22_gram361_run0_eq : (box27686_22_gram360_left.bind (run row27686Orientation.signs 29 0x71a8879381939873917387a19731917497839873817387a1817387a1874184939783817384719731981087a384738073914387a1a37143717031)) = box27686_22_gram361_run0 := by decide +kernel

private theorem box27686_22_gram361_run : box27686_22_gram360_left.bind (run row27686Orientation.signs 29 0x71a8879381939873917387a19731917497839873817387a1817387a1874184939783817384719731981087a384738073914387a1a37143717031) = box27686_22_gram361_run0 :=
  box27686_22_gram361_run0_eq

def box27686_22_gram361 : Tree 12 := .close 29 0x71a8879381939873917387a19731917497839873817387a1817387a1874184939783817384719731981087a384738073914387a1a37143717031
private theorem box27686_22_gram361_checked : box27686_22_gram361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram360_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram361_run (by decide +kernel)

private def box27686_22_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram360_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b781b398b198b7949174b1939783987387a19731b39891749783817387a187419840817387a1847187418173807387a187418493984081738073847153714031327087a3847387a175a1a37143717031))).map Grid.toRows)
private def box27686_22_gram362_run0 : Option (Grid 12) := box27686_22_gram362_run0Rows.map Grid.ofRows
private theorem box27686_22_gram362_run0_eq : (box27686_22_gram360_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b781b398b198b7949174b1939783987387a19731b39891749783817387a187419840817387a1847187418173807387a187418493984081738073847153714031327087a3847387a175a1a37143717031)) = box27686_22_gram362_run0 := by decide +kernel

private def box27686_22_gram362_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram362_run0.bind (run row27686Orientation.signs 13 0x52b6b573b2735273b753b781b398b198b7949174b19397839873))).map Grid.toRows)
private def box27686_22_gram362_run32 : Option (Grid 12) := box27686_22_gram362_run32Rows.map Grid.ofRows
private theorem box27686_22_gram362_run32_eq : (box27686_22_gram362_run0.bind (run row27686Orientation.signs 13 0x52b6b573b2735273b753b781b398b198b7949174b19397839873)) = box27686_22_gram362_run32 := by decide +kernel

private theorem box27686_22_gram362_run : box27686_22_gram360_right.bind (run row27686Orientation.signs 45 0x52b6b573b2735273b753b781b398b198b7949174b1939783987387a19731b39891749783817387a187419840817387a1847187418173807387a187418493984081738073847153714031327087a3847387a175a1a37143717031) = box27686_22_gram362_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x52b6b573b2735273b753b781b398b198b7949174b1939783987387a19731b39891749783817387a187419840817387a1847187418173807387a187418493984081738073847153714031327087a3847387a175a1a37143717031 box27686_22_gram362_run0_eq (box27686_22_gram362_run32_eq)

def box27686_22_gram362 : Tree 12 := .close 45 0x52b6b573b2735273b753b781b398b198b7949174b1939783987387a19731b39891749783817387a187419840817387a1847187418173807387a187418493984081738073847153714031327087a3847387a175a1a37143717031
private theorem box27686_22_gram362_checked : box27686_22_gram362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram360_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram362_run (by decide +kernel)

def box27686_22_gram360 : Tree 12 := .split 2 0x87a3a371 1 7 (-82539853424831) box27686_22_gram361 box27686_22_gram362
private theorem box27686_22_gram360_checked : box27686_22_gram360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram359_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram360_run box27686_22_gram360_left_eq box27686_22_gram360_right_eq box27686_22_gram361_checked box27686_22_gram362_checked

private def box27686_22_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram359_right.bind (run row27686Orientation.signs 17 0x849398408493984084939840849398108473807387a1403187a39143a37143717031))).map Grid.toRows)
private def box27686_22_gram363_run0 : Option (Grid 12) := box27686_22_gram363_run0Rows.map Grid.ofRows
private theorem box27686_22_gram363_run0_eq : (box27686_22_gram359_right.bind (run row27686Orientation.signs 17 0x849398408493984084939840849398108473807387a1403187a39143a37143717031)) = box27686_22_gram363_run0 := by decide +kernel

private theorem box27686_22_gram363_run : box27686_22_gram359_right.bind (run row27686Orientation.signs 17 0x849398408493984084939840849398108473807387a1403187a39143a37143717031) = box27686_22_gram363_run0 :=
  box27686_22_gram363_run0_eq

private def box27686_22_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram363_run0 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram363_left : Option (Grid 12) := box27686_22_gram363_leftRows.map Grid.ofRows
private theorem box27686_22_gram363_left_eq : splitChild? row27686Orientation.signs box27686_22_gram363_run0 0 0 1 7 (-82539853424831) false = box27686_22_gram363_left := by decide +kernel

private def box27686_22_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram363_run0 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram363_right : Option (Grid 12) := box27686_22_gram363_rightRows.map Grid.ofRows
private theorem box27686_22_gram363_right_eq : splitChild? row27686Orientation.signs box27686_22_gram363_run0 0 0 1 7 (-82539853424831) true = box27686_22_gram363_right := by decide +kernel

private def box27686_22_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram363_left.bind (run row27686Orientation.signs 32 0x908180318190981081a79174978390839873807387a18091874191749783817387a18471874187a38493817384718741a341973184a0981087a384938173a0738073914387a1a471a371437170319840))).map Grid.toRows)
private def box27686_22_gram364_run0 : Option (Grid 12) := box27686_22_gram364_run0Rows.map Grid.ofRows
private theorem box27686_22_gram364_run0_eq : (box27686_22_gram363_left.bind (run row27686Orientation.signs 32 0x908180318190981081a79174978390839873807387a18091874191749783817387a18471874187a38493817384718741a341973184a0981087a384938173a0738073914387a1a471a371437170319840)) = box27686_22_gram364_run0 := by decide +kernel

private def box27686_22_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram364_run0.bind (run row27686Orientation.signs 8 0x908180318190981081a7917497839083))).map Grid.toRows)
private def box27686_22_gram364_run32 : Option (Grid 12) := box27686_22_gram364_run32Rows.map Grid.ofRows
private theorem box27686_22_gram364_run32_eq : (box27686_22_gram364_run0.bind (run row27686Orientation.signs 8 0x908180318190981081a7917497839083)) = box27686_22_gram364_run32 := by decide +kernel

private theorem box27686_22_gram364_run : box27686_22_gram363_left.bind (run row27686Orientation.signs 40 0x908180318190981081a79174978390839873807387a18091874191749783817387a18471874187a38493817384718741a341973184a0981087a384938173a0738073914387a1a471a371437170319840) = box27686_22_gram364_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x908180318190981081a79174978390839873807387a18091874191749783817387a18471874187a38493817384718741a341973184a0981087a384938173a0738073914387a1a471a371437170319840 box27686_22_gram364_run0_eq (box27686_22_gram364_run32_eq)

def box27686_22_gram364 : Tree 12 := .close 40 0x908180318190981081a79174978390839873807387a18091874191749783817387a18471874187a38493817384718741a341973184a0981087a384938173a0738073914387a1a471a371437170319840
private theorem box27686_22_gram364_checked : box27686_22_gram364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram363_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram364_run (by decide +kernel)

private def box27686_22_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram363_right.bind (run row27686Orientation.signs 32 0x52b6b284b573b273827387a1b781b481428184718741b398b198b794b1849174b193978398738273817387a1847187419731b39891749783817387a18741984084938173807387a187414231984084935273817321738471537140313270981087a384738073914387a175a1a37143717031))).map Grid.toRows)
private def box27686_22_gram365_run0 : Option (Grid 12) := box27686_22_gram365_run0Rows.map Grid.ofRows
private theorem box27686_22_gram365_run0_eq : (box27686_22_gram363_right.bind (run row27686Orientation.signs 32 0x52b6b284b573b273827387a1b781b481428184718741b398b198b794b1849174b193978398738273817387a1847187419731b39891749783817387a18741984084938173807387a187414231984084935273817321738471537140313270981087a384738073914387a175a1a37143717031)) = box27686_22_gram365_run0 := by decide +kernel

private def box27686_22_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram365_run0.bind (run row27686Orientation.signs 25 0x52b6b284b573b273827387a1b781b481428184718741b398b198b794b1849174b193978398738273817387a1847187419731))).map Grid.toRows)
private def box27686_22_gram365_run32 : Option (Grid 12) := box27686_22_gram365_run32Rows.map Grid.ofRows
private theorem box27686_22_gram365_run32_eq : (box27686_22_gram365_run0.bind (run row27686Orientation.signs 25 0x52b6b284b573b273827387a1b781b481428184718741b398b198b794b1849174b193978398738273817387a1847187419731)) = box27686_22_gram365_run32 := by decide +kernel

private theorem box27686_22_gram365_run : box27686_22_gram363_right.bind (run row27686Orientation.signs 57 0x52b6b284b573b273827387a1b781b481428184718741b398b198b794b1849174b193978398738273817387a1847187419731b39891749783817387a18741984084938173807387a187414231984084935273817321738471537140313270981087a384738073914387a175a1a37143717031) = box27686_22_gram365_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x52b6b284b573b273827387a1b781b481428184718741b398b198b794b1849174b193978398738273817387a1847187419731b39891749783817387a18741984084938173807387a187414231984084935273817321738471537140313270981087a384738073914387a175a1a37143717031 box27686_22_gram365_run0_eq (box27686_22_gram365_run32_eq)

def box27686_22_gram365 : Tree 12 := .close 57 0x52b6b284b573b273827387a1b781b481428184718741b398b198b794b1849174b193978398738273817387a1847187419731b39891749783817387a18741984084938173807387a187414231984084935273817321738471537140313270981087a384738073914387a175a1a37143717031
private theorem box27686_22_gram365_checked : box27686_22_gram365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram363_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram365_run (by decide +kernel)

def box27686_22_gram363 : Tree 12 := .split 17 0x849398408493984084939840849398108473807387a1403187a39143a37143717031 1 7 (-82539853424831) box27686_22_gram364 box27686_22_gram365
private theorem box27686_22_gram363_checked : box27686_22_gram363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram359_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram363_run box27686_22_gram363_left_eq box27686_22_gram363_right_eq box27686_22_gram364_checked box27686_22_gram365_checked

def box27686_22_gram359 : Tree 12 := .split 0 0x0 3 7 (6571999275863) box27686_22_gram360 box27686_22_gram363
private theorem box27686_22_gram359_checked : box27686_22_gram359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram351_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram359_run box27686_22_gram359_left_eq box27686_22_gram359_right_eq box27686_22_gram360_checked box27686_22_gram363_checked

def box27686_22_gram351 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-93948630028777) box27686_22_gram352 box27686_22_gram359
private theorem box27686_22_gram351_checked : box27686_22_gram351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram347_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram351_run box27686_22_gram351_left_eq box27686_22_gram351_right_eq box27686_22_gram352_checked box27686_22_gram359_checked

def box27686_22_gram347 : Tree 12 := .split 0 0x0 1 10 (93948630028776) box27686_22_gram348 box27686_22_gram351
theorem box27686_22_gram347_checked : box27686_22_gram347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram325_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram347_run box27686_22_gram347_left_eq box27686_22_gram347_right_eq box27686_22_gram348_checked box27686_22_gram351_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
