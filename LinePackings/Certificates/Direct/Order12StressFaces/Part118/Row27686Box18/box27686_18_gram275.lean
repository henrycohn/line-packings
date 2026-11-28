module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram259_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_18_gram275_run0 : Option (Grid 12) := box27686_18_gram275_run0Rows.map Grid.ofRows
private theorem box27686_18_gram275_run0_eq : (box27686_18_gram259_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_18_gram275_run0 := by decide +kernel

private theorem box27686_18_gram275_run : box27686_18_gram259_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_18_gram275_run0 :=
  box27686_18_gram275_run0_eq

private def box27686_18_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram275_run0 0 0 3 7 (-7061931244108) false).map Grid.toRows)
private def box27686_18_gram275_left : Option (Grid 12) := box27686_18_gram275_leftRows.map Grid.ofRows
private theorem box27686_18_gram275_left_eq : splitChild? row27686Orientation.signs box27686_18_gram275_run0 0 0 3 7 (-7061931244108) false = box27686_18_gram275_left := by decide +kernel

private def box27686_18_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram275_run0 0 0 3 7 (-7061931244108) true).map Grid.toRows)
private def box27686_18_gram275_right : Option (Grid 12) := box27686_18_gram275_rightRows.map Grid.ofRows
private theorem box27686_18_gram275_right_eq : splitChild? row27686Orientation.signs box27686_18_gram275_run0 0 0 3 7 (-7061931244108) true = box27686_18_gram275_right := by decide +kernel

private theorem box27686_18_gram276_run : box27686_18_gram275_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram275_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram275_left

private def box27686_18_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram275_left 0 0 1 7 (-92309950884087) false).map Grid.toRows)
private def box27686_18_gram276_left : Option (Grid 12) := box27686_18_gram276_leftRows.map Grid.ofRows
private theorem box27686_18_gram276_left_eq : splitChild? row27686Orientation.signs box27686_18_gram275_left 0 0 1 7 (-92309950884087) false = box27686_18_gram276_left := by decide +kernel

private def box27686_18_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram275_left 0 0 1 7 (-92309950884087) true).map Grid.toRows)
private def box27686_18_gram276_right : Option (Grid 12) := box27686_18_gram276_rightRows.map Grid.ofRows
private theorem box27686_18_gram276_right_eq : splitChild? row27686Orientation.signs box27686_18_gram275_left 0 0 1 7 (-92309950884087) true = box27686_18_gram276_right := by decide +kernel

private def box27686_18_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram276_left.bind (run row27686Orientation.signs 6 0x91434371437575a154717031))).map Grid.toRows)
private def box27686_18_gram277_run0 : Option (Grid 12) := box27686_18_gram277_run0Rows.map Grid.ofRows
private theorem box27686_18_gram277_run0_eq : (box27686_18_gram276_left.bind (run row27686Orientation.signs 6 0x91434371437575a154717031)) = box27686_18_gram277_run0 := by decide +kernel

private theorem box27686_18_gram277_run : box27686_18_gram276_left.bind (run row27686Orientation.signs 6 0x91434371437575a154717031) = box27686_18_gram277_run0 :=
  box27686_18_gram277_run0_eq

private def box27686_18_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram277_run0 0 0 1 10 (92309950884086) false).map Grid.toRows)
private def box27686_18_gram277_left : Option (Grid 12) := box27686_18_gram277_leftRows.map Grid.ofRows
private theorem box27686_18_gram277_left_eq : splitChild? row27686Orientation.signs box27686_18_gram277_run0 0 0 1 10 (92309950884086) false = box27686_18_gram277_left := by decide +kernel

private def box27686_18_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram277_run0 0 0 1 10 (92309950884086) true).map Grid.toRows)
private def box27686_18_gram277_right : Option (Grid 12) := box27686_18_gram277_rightRows.map Grid.ofRows
private theorem box27686_18_gram277_right_eq : splitChild? row27686Orientation.signs box27686_18_gram277_run0 0 0 1 10 (92309950884086) true = box27686_18_gram277_right := by decide +kernel

private def box27686_18_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram277_left.bind (run row27686Orientation.signs 9 0x8174849387a198108173807387a187a3a371))).map Grid.toRows)
private def box27686_18_gram278_run0 : Option (Grid 12) := box27686_18_gram278_run0Rows.map Grid.ofRows
private theorem box27686_18_gram278_run0_eq : (box27686_18_gram277_left.bind (run row27686Orientation.signs 9 0x8174849387a198108173807387a187a3a371)) = box27686_18_gram278_run0 := by decide +kernel

private theorem box27686_18_gram278_run : box27686_18_gram277_left.bind (run row27686Orientation.signs 9 0x8174849387a198108173807387a187a3a371) = box27686_18_gram278_run0 :=
  box27686_18_gram278_run0_eq

def box27686_18_gram278 : Tree 12 := .close 9 0x8174849387a198108173807387a187a3a371
private theorem box27686_18_gram278_checked : box27686_18_gram278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram277_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram278_run (by decide +kernel)

private theorem box27686_18_gram279_run : box27686_18_gram277_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram277_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram277_right

private def box27686_18_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram277_right 0 0 3 7 (-18970789882913) false).map Grid.toRows)
private def box27686_18_gram279_left : Option (Grid 12) := box27686_18_gram279_leftRows.map Grid.ofRows
private theorem box27686_18_gram279_left_eq : splitChild? row27686Orientation.signs box27686_18_gram277_right 0 0 3 7 (-18970789882913) false = box27686_18_gram279_left := by decide +kernel

private def box27686_18_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram277_right 0 0 3 7 (-18970789882913) true).map Grid.toRows)
private def box27686_18_gram279_right : Option (Grid 12) := box27686_18_gram279_rightRows.map Grid.ofRows
private theorem box27686_18_gram279_right_eq : splitChild? row27686Orientation.signs box27686_18_gram277_right 0 0 3 7 (-18970789882913) true = box27686_18_gram279_right := by decide +kernel

private def box27686_18_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram279_left.bind (run row27686Orientation.signs 22 0x71a881a77184817487a18741817387a184718793849398719740817387a19741403187a39143a37143717031))).map Grid.toRows)
private def box27686_18_gram280_run0 : Option (Grid 12) := box27686_18_gram280_run0Rows.map Grid.ofRows
private theorem box27686_18_gram280_run0_eq : (box27686_18_gram279_left.bind (run row27686Orientation.signs 22 0x71a881a77184817487a18741817387a184718793849398719740817387a19741403187a39143a37143717031)) = box27686_18_gram280_run0 := by decide +kernel

private theorem box27686_18_gram280_run : box27686_18_gram279_left.bind (run row27686Orientation.signs 22 0x71a881a77184817487a18741817387a184718793849398719740817387a19741403187a39143a37143717031) = box27686_18_gram280_run0 :=
  box27686_18_gram280_run0_eq

def box27686_18_gram280 : Tree 12 := .close 22 0x71a881a77184817487a18741817387a184718793849398719740817387a19741403187a39143a37143717031
private theorem box27686_18_gram280_checked : box27686_18_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram279_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram280_run (by decide +kernel)

private def box27686_18_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram279_right.bind (run row27686Orientation.signs 32 0x87318190981071a881a7719491749783908391738173807387a1809187419731917484939783817387a18471874198408493817387a18471981084738173807387a187a3a3717031))).map Grid.toRows)
private def box27686_18_gram281_run0 : Option (Grid 12) := box27686_18_gram281_run0Rows.map Grid.ofRows
private theorem box27686_18_gram281_run0_eq : (box27686_18_gram279_right.bind (run row27686Orientation.signs 32 0x87318190981071a881a7719491749783908391738173807387a1809187419731917484939783817387a18471874198408493817387a18471981084738173807387a187a3a3717031)) = box27686_18_gram281_run0 := by decide +kernel

private def box27686_18_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram281_run0.bind (run row27686Orientation.signs 4 0x87318190981071a8))).map Grid.toRows)
private def box27686_18_gram281_run32 : Option (Grid 12) := box27686_18_gram281_run32Rows.map Grid.ofRows
private theorem box27686_18_gram281_run32_eq : (box27686_18_gram281_run0.bind (run row27686Orientation.signs 4 0x87318190981071a8)) = box27686_18_gram281_run32 := by decide +kernel

private theorem box27686_18_gram281_run : box27686_18_gram279_right.bind (run row27686Orientation.signs 36 0x87318190981071a881a7719491749783908391738173807387a1809187419731917484939783817387a18471874198408493817387a18471981084738173807387a187a3a3717031) = box27686_18_gram281_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x87318190981071a881a7719491749783908391738173807387a1809187419731917484939783817387a18471874198408493817387a18471981084738173807387a187a3a3717031 box27686_18_gram281_run0_eq (box27686_18_gram281_run32_eq)

def box27686_18_gram281 : Tree 12 := .close 36 0x87318190981071a881a7719491749783908391738173807387a1809187419731917484939783817387a18471874198408493817387a18471981084738173807387a187a3a3717031
private theorem box27686_18_gram281_checked : box27686_18_gram281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram279_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram281_run (by decide +kernel)

def box27686_18_gram279 : Tree 12 := .split 0 0x0 3 7 (-18970789882913) box27686_18_gram280 box27686_18_gram281
private theorem box27686_18_gram279_checked : box27686_18_gram279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram277_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram279_run box27686_18_gram279_left_eq box27686_18_gram279_right_eq box27686_18_gram280_checked box27686_18_gram281_checked

def box27686_18_gram277 : Tree 12 := .split 6 0x91434371437575a154717031 1 10 (92309950884086) box27686_18_gram278 box27686_18_gram279
private theorem box27686_18_gram277_checked : box27686_18_gram277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram276_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram277_run box27686_18_gram277_left_eq box27686_18_gram277_right_eq box27686_18_gram278_checked box27686_18_gram279_checked

private def box27686_18_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram276_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031))).map Grid.toRows)
private def box27686_18_gram282_run0 : Option (Grid 12) := box27686_18_gram282_run0Rows.map Grid.ofRows
private theorem box27686_18_gram282_run0_eq : (box27686_18_gram276_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031)) = box27686_18_gram282_run0 := by decide +kernel

private theorem box27686_18_gram282_run : box27686_18_gram276_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031) = box27686_18_gram282_run0 :=
  box27686_18_gram282_run0_eq

private def box27686_18_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram282_run0 0 0 1 10 (92309950884086) false).map Grid.toRows)
private def box27686_18_gram282_left : Option (Grid 12) := box27686_18_gram282_leftRows.map Grid.ofRows
private theorem box27686_18_gram282_left_eq : splitChild? row27686Orientation.signs box27686_18_gram282_run0 0 0 1 10 (92309950884086) false = box27686_18_gram282_left := by decide +kernel

private def box27686_18_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram282_run0 0 0 1 10 (92309950884086) true).map Grid.toRows)
private def box27686_18_gram282_right : Option (Grid 12) := box27686_18_gram282_rightRows.map Grid.ofRows
private theorem box27686_18_gram282_right_eq : splitChild? row27686Orientation.signs box27686_18_gram282_run0 0 0 1 10 (92309950884086) true = box27686_18_gram282_right := by decide +kernel

private def box27686_18_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram282_left.bind (run row27686Orientation.signs 31 0x8174849387a14371a18771848174849387a14371874171848174849387a184719840981081738073914387a18471437184a74375817387a175a154a1a471))).map Grid.toRows)
private def box27686_18_gram283_run0 : Option (Grid 12) := box27686_18_gram283_run0Rows.map Grid.ofRows
private theorem box27686_18_gram283_run0_eq : (box27686_18_gram282_left.bind (run row27686Orientation.signs 31 0x8174849387a14371a18771848174849387a14371874171848174849387a184719840981081738073914387a18471437184a74375817387a175a154a1a471)) = box27686_18_gram283_run0 := by decide +kernel

private theorem box27686_18_gram283_run : box27686_18_gram282_left.bind (run row27686Orientation.signs 31 0x8174849387a14371a18771848174849387a14371874171848174849387a184719840981081738073914387a18471437184a74375817387a175a154a1a471) = box27686_18_gram283_run0 :=
  box27686_18_gram283_run0_eq

def box27686_18_gram283 : Tree 12 := .close 31 0x8174849387a14371a18771848174849387a14371874171848174849387a184719840981081738073914387a18471437184a74375817387a175a154a1a471
private theorem box27686_18_gram283_checked : box27686_18_gram283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram282_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram283_run (by decide +kernel)

private def box27686_18_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram282_right.bind (run row27686Orientation.signs 10 0x9831914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_18_gram284_run0 : Option (Grid 12) := box27686_18_gram284_run0Rows.map Grid.ofRows
private theorem box27686_18_gram284_run0_eq : (box27686_18_gram282_right.bind (run row27686Orientation.signs 10 0x9831914387a14371437587a375a154a1a471a371)) = box27686_18_gram284_run0 := by decide +kernel

private theorem box27686_18_gram284_run : box27686_18_gram282_right.bind (run row27686Orientation.signs 10 0x9831914387a14371437587a375a154a1a471a371) = box27686_18_gram284_run0 :=
  box27686_18_gram284_run0_eq

private def box27686_18_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram284_run0 0 0 3 7 (-18970789882913) false).map Grid.toRows)
private def box27686_18_gram284_left : Option (Grid 12) := box27686_18_gram284_leftRows.map Grid.ofRows
private theorem box27686_18_gram284_left_eq : splitChild? row27686Orientation.signs box27686_18_gram284_run0 0 0 3 7 (-18970789882913) false = box27686_18_gram284_left := by decide +kernel

private def box27686_18_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram284_run0 0 0 3 7 (-18970789882913) true).map Grid.toRows)
private def box27686_18_gram284_right : Option (Grid 12) := box27686_18_gram284_rightRows.map Grid.ofRows
private theorem box27686_18_gram284_right_eq : splitChild? row27686Orientation.signs box27686_18_gram284_run0 0 0 3 7 (-18970789882913) true = box27686_18_gram284_right := by decide +kernel

private def box27686_18_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram284_left.bind (run row27686Orientation.signs 24 0x217332102130321021732130321021732130321021732130321091402130321021734031321084732173914343712130))).map Grid.toRows)
private def box27686_18_gram285_run0 : Option (Grid 12) := box27686_18_gram285_run0Rows.map Grid.ofRows
private theorem box27686_18_gram285_run0_eq : (box27686_18_gram284_left.bind (run row27686Orientation.signs 24 0x217332102130321021732130321021732130321021732130321091402130321021734031321084732173914343712130)) = box27686_18_gram285_run0 := by decide +kernel

private theorem box27686_18_gram285_run : box27686_18_gram284_left.bind (run row27686Orientation.signs 24 0x217332102130321021732130321021732130321021732130321091402130321021734031321084732173914343712130) = box27686_18_gram285_run0 :=
  box27686_18_gram285_run0_eq

private def box27686_18_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram285_run0 0 0 1 7 (-80811193547058) false).map Grid.toRows)
private def box27686_18_gram285_left : Option (Grid 12) := box27686_18_gram285_leftRows.map Grid.ofRows
private theorem box27686_18_gram285_left_eq : splitChild? row27686Orientation.signs box27686_18_gram285_run0 0 0 1 7 (-80811193547058) false = box27686_18_gram285_left := by decide +kernel

private def box27686_18_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram285_run0 0 0 1 7 (-80811193547058) true).map Grid.toRows)
private def box27686_18_gram285_right : Option (Grid 12) := box27686_18_gram285_rightRows.map Grid.ofRows
private theorem box27686_18_gram285_right_eq : splitChild? row27686Orientation.signs box27686_18_gram285_run0 0 0 1 7 (-80811193547058) true = box27686_18_gram285_right := by decide +kernel

private def box27686_18_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram285_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b7818741321073a8b398b198b7949174b19397839873817387a187419740b39884939873817384715371974187414031984087a375a38493914375a198718471a3714371974197317031))).map Grid.toRows)
private def box27686_18_gram286_run0 : Option (Grid 12) := box27686_18_gram286_run0Rows.map Grid.ofRows
private theorem box27686_18_gram286_run0_eq : (box27686_18_gram285_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b7818741321073a8b398b198b7949174b19397839873817387a187419740b39884939873817384715371974187414031984087a375a38493914375a198718471a3714371974197317031)) = box27686_18_gram286_run0 := by decide +kernel

private def box27686_18_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram286_run0.bind (run row27686Orientation.signs 10 0xb265b573b2735273b753b7818741321073a8b398))).map Grid.toRows)
private def box27686_18_gram286_run32 : Option (Grid 12) := box27686_18_gram286_run32Rows.map Grid.ofRows
private theorem box27686_18_gram286_run32_eq : (box27686_18_gram286_run0.bind (run row27686Orientation.signs 10 0xb265b573b2735273b753b7818741321073a8b398)) = box27686_18_gram286_run32 := by decide +kernel

private theorem box27686_18_gram286_run : box27686_18_gram285_left.bind (run row27686Orientation.signs 42 0xb265b573b2735273b753b7818741321073a8b398b198b7949174b19397839873817387a187419740b39884939873817384715371974187414031984087a375a38493914375a198718471a3714371974197317031) = box27686_18_gram286_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xb265b573b2735273b753b7818741321073a8b398b198b7949174b19397839873817387a187419740b39884939873817384715371974187414031984087a375a38493914375a198718471a3714371974197317031 box27686_18_gram286_run0_eq (box27686_18_gram286_run32_eq)

def box27686_18_gram286 : Tree 12 := .close 42 0xb265b573b2735273b753b7818741321073a8b398b198b7949174b19397839873817387a187419740b39884939873817384715371974187414031984087a375a38493914375a198718471a3714371974197317031
private theorem box27686_18_gram286_checked : box27686_18_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram285_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram286_run (by decide +kernel)

private def box27686_18_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram285_right.bind (run row27686Orientation.signs 32 0x96839873637287a176919681974186216321619091402130321086b996b897839083987382738173217380739672607261527632703287a197418741804197318621914021309210321092a382a3928390839873a273827352738173217380736352615287a18471974187418041a94091402130632032108493a98352738173217390436052703284715371a041403198402130321087a375a38493527381732173a07380735073914387a175a19871a4718471a371537143719741703121303210))).map Grid.toRows)
private def box27686_18_gram287_run0 : Option (Grid 12) := box27686_18_gram287_run0Rows.map Grid.ofRows
private theorem box27686_18_gram287_run0_eq : (box27686_18_gram285_right.bind (run row27686Orientation.signs 32 0x96839873637287a176919681974186216321619091402130321086b996b897839083987382738173217380739672607261527632703287a197418741804197318621914021309210321092a382a3928390839873a273827352738173217380736352615287a18471974187418041a94091402130632032108493a98352738173217390436052703284715371a041403198402130321087a375a38493527381732173a07380735073914387a175a19871a4718471a371537143719741703121303210)) = box27686_18_gram287_run0 := by decide +kernel

private def box27686_18_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram287_run0.bind (run row27686Orientation.signs 32 0x96839873637287a176919681974186216321619091402130321086b996b897839083987382738173217380739672607261527632703287a197418741804197318621914021309210321092a382a3928390839873a273827352738173217380736352615287a18471974187418041a94091402130632032108493a983527381732173))).map Grid.toRows)
private def box27686_18_gram287_run32 : Option (Grid 12) := box27686_18_gram287_run32Rows.map Grid.ofRows
private theorem box27686_18_gram287_run32_eq : (box27686_18_gram287_run0.bind (run row27686Orientation.signs 32 0x96839873637287a176919681974186216321619091402130321086b996b897839083987382738173217380739672607261527632703287a197418741804197318621914021309210321092a382a3928390839873a273827352738173217380736352615287a18471974187418041a94091402130632032108493a983527381732173)) = box27686_18_gram287_run32 := by decide +kernel

private def box27686_18_gram287_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram287_run32.bind (run row27686Orientation.signs 32 0x96839873637287a176919681974186216321619091402130321086b996b897839083987382738173217380739672607261527632703287a197418741804197318621))).map Grid.toRows)
private def box27686_18_gram287_run64 : Option (Grid 12) := box27686_18_gram287_run64Rows.map Grid.ofRows
private theorem box27686_18_gram287_run64_eq : (box27686_18_gram287_run32.bind (run row27686Orientation.signs 32 0x96839873637287a176919681974186216321619091402130321086b996b897839083987382738173217380739672607261527632703287a197418741804197318621)) = box27686_18_gram287_run64 := by decide +kernel

private def box27686_18_gram287_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram287_run64.bind (run row27686Orientation.signs 1 0x9683))).map Grid.toRows)
private def box27686_18_gram287_run96 : Option (Grid 12) := box27686_18_gram287_run96Rows.map Grid.ofRows
private theorem box27686_18_gram287_run96_eq : (box27686_18_gram287_run64.bind (run row27686Orientation.signs 1 0x9683)) = box27686_18_gram287_run96 := by decide +kernel

private theorem box27686_18_gram287_run : box27686_18_gram285_right.bind (run row27686Orientation.signs 97 0x96839873637287a176919681974186216321619091402130321086b996b897839083987382738173217380739672607261527632703287a197418741804197318621914021309210321092a382a3928390839873a273827352738173217380736352615287a18471974187418041a94091402130632032108493a98352738173217390436052703284715371a041403198402130321087a375a38493527381732173a07380735073914387a175a19871a4718471a371537143719741703121303210) = box27686_18_gram287_run96 :=
  run_from_eq row27686Orientation.signs 32 65 0x96839873637287a176919681974186216321619091402130321086b996b897839083987382738173217380739672607261527632703287a197418741804197318621914021309210321092a382a3928390839873a273827352738173217380736352615287a18471974187418041a94091402130632032108493a98352738173217390436052703284715371a041403198402130321087a375a38493527381732173a07380735073914387a175a19871a4718471a371537143719741703121303210 box27686_18_gram287_run0_eq (run_from_eq row27686Orientation.signs 32 33 0x96839873637287a176919681974186216321619091402130321086b996b897839083987382738173217380739672607261527632703287a197418741804197318621914021309210321092a382a3928390839873a273827352738173217380736352615287a18471974187418041a94091402130632032108493a983527381732173 box27686_18_gram287_run32_eq (run_from_eq row27686Orientation.signs 32 1 0x96839873637287a176919681974186216321619091402130321086b996b897839083987382738173217380739672607261527632703287a197418741804197318621 box27686_18_gram287_run64_eq (box27686_18_gram287_run96_eq)))

def box27686_18_gram287 : Tree 12 := .close 97 0x96839873637287a176919681974186216321619091402130321086b996b897839083987382738173217380739672607261527632703287a197418741804197318621914021309210321092a382a3928390839873a273827352738173217380736352615287a18471974187418041a94091402130632032108493a98352738173217390436052703284715371a041403198402130321087a375a38493527381732173a07380735073914387a175a19871a4718471a371537143719741703121303210
private theorem box27686_18_gram287_checked : box27686_18_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram285_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram287_run (by decide +kernel)

def box27686_18_gram285 : Tree 12 := .split 24 0x217332102130321021732130321021732130321021732130321091402130321021734031321084732173914343712130 1 7 (-80811193547058) box27686_18_gram286 box27686_18_gram287
private theorem box27686_18_gram285_checked : box27686_18_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram284_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram285_run box27686_18_gram285_left_eq box27686_18_gram285_right_eq box27686_18_gram286_checked box27686_18_gram287_checked

private def box27686_18_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram284_right.bind (run row27686Orientation.signs 32 0xb398b1989174b19397839873817387a18741b398b7949873817387a18741973191749783817387a187419731817387a1817387a184718741817387a184718741817387a1847187418493817387a19840849381738073703287a184719840849384738173807387a18173))).map Grid.toRows)
private def box27686_18_gram288_run0 : Option (Grid 12) := box27686_18_gram288_run0Rows.map Grid.ofRows
private theorem box27686_18_gram288_run0_eq : (box27686_18_gram284_right.bind (run row27686Orientation.signs 32 0xb398b1989174b19397839873817387a18741b398b7949873817387a18741973191749783817387a187419731817387a1817387a184718741817387a184718741817387a1847187418493817387a19840849381738073703287a184719840849384738173807387a18173)) = box27686_18_gram288_run0 := by decide +kernel

private def box27686_18_gram288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram288_run0.bind (run row27686Orientation.signs 21 0xb398b1989174b19397839873817387a18741b398b7949873817387a18741973191749783817387a18741))).map Grid.toRows)
private def box27686_18_gram288_run32 : Option (Grid 12) := box27686_18_gram288_run32Rows.map Grid.ofRows
private theorem box27686_18_gram288_run32_eq : (box27686_18_gram288_run0.bind (run row27686Orientation.signs 21 0xb398b1989174b19397839873817387a18741b398b7949873817387a18741973191749783817387a18741)) = box27686_18_gram288_run32 := by decide +kernel

private theorem box27686_18_gram288_run : box27686_18_gram284_right.bind (run row27686Orientation.signs 53 0xb398b1989174b19397839873817387a18741b398b7949873817387a18741973191749783817387a187419731817387a1817387a184718741817387a184718741817387a1847187418493817387a19840849381738073703287a184719840849384738173807387a18173) = box27686_18_gram288_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xb398b1989174b19397839873817387a18741b398b7949873817387a18741973191749783817387a187419731817387a1817387a184718741817387a184718741817387a1847187418493817387a19840849381738073703287a184719840849384738173807387a18173 box27686_18_gram288_run0_eq (box27686_18_gram288_run32_eq)

private def box27686_18_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram288_run32 0 0 1 7 (-80811193547058) false).map Grid.toRows)
private def box27686_18_gram288_left : Option (Grid 12) := box27686_18_gram288_leftRows.map Grid.ofRows
private theorem box27686_18_gram288_left_eq : splitChild? row27686Orientation.signs box27686_18_gram288_run32 0 0 1 7 (-80811193547058) false = box27686_18_gram288_left := by decide +kernel

private def box27686_18_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram288_run32 0 0 1 7 (-80811193547058) true).map Grid.toRows)
private def box27686_18_gram288_right : Option (Grid 12) := box27686_18_gram288_rightRows.map Grid.ofRows
private theorem box27686_18_gram288_right_eq : splitChild? row27686Orientation.signs box27686_18_gram288_run32 0 0 1 7 (-80811193547058) true = box27686_18_gram288_right := by decide +kernel

private def box27686_18_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram288_left.bind (run row27686Orientation.signs 21 0x80a4a0848493a083a073807387a1439180914091a387917497839173817387a1a4718471a37187417031))).map Grid.toRows)
private def box27686_18_gram289_run0 : Option (Grid 12) := box27686_18_gram289_run0Rows.map Grid.ofRows
private theorem box27686_18_gram289_run0_eq : (box27686_18_gram288_left.bind (run row27686Orientation.signs 21 0x80a4a0848493a083a073807387a1439180914091a387917497839173817387a1a4718471a37187417031)) = box27686_18_gram289_run0 := by decide +kernel

private theorem box27686_18_gram289_run : box27686_18_gram288_left.bind (run row27686Orientation.signs 21 0x80a4a0848493a083a073807387a1439180914091a387917497839173817387a1a4718471a37187417031) = box27686_18_gram289_run0 :=
  box27686_18_gram289_run0_eq

def box27686_18_gram289 : Tree 12 := .close 21 0x80a4a0848493a083a073807387a1439180914091a387917497839173817387a1a4718471a37187417031
private theorem box27686_18_gram289_checked : box27686_18_gram289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram288_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram289_run (by decide +kernel)

private def box27686_18_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram288_right.bind (run row27686Orientation.signs 28 0x52b6b573b2735273b753b781537187413210b398b198b79475a3849397839873b5738173217387a175a1b781a37153714371874197312130))).map Grid.toRows)
private def box27686_18_gram290_run0 : Option (Grid 12) := box27686_18_gram290_run0Rows.map Grid.ofRows
private theorem box27686_18_gram290_run0_eq : (box27686_18_gram288_right.bind (run row27686Orientation.signs 28 0x52b6b573b2735273b753b781537187413210b398b198b79475a3849397839873b5738173217387a175a1b781a37153714371874197312130)) = box27686_18_gram290_run0 := by decide +kernel

private theorem box27686_18_gram290_run : box27686_18_gram288_right.bind (run row27686Orientation.signs 28 0x52b6b573b2735273b753b781537187413210b398b198b79475a3849397839873b5738173217387a175a1b781a37153714371874197312130) = box27686_18_gram290_run0 :=
  box27686_18_gram290_run0_eq

def box27686_18_gram290 : Tree 12 := .close 28 0x52b6b573b2735273b753b781537187413210b398b198b79475a3849397839873b5738173217387a175a1b781a37153714371874197312130
private theorem box27686_18_gram290_checked : box27686_18_gram290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram288_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram290_run (by decide +kernel)

def box27686_18_gram288 : Tree 12 := .split 53 0xb398b1989174b19397839873817387a18741b398b7949873817387a18741973191749783817387a187419731817387a1817387a184718741817387a184718741817387a1847187418493817387a19840849381738073703287a184719840849384738173807387a18173 1 7 (-80811193547058) box27686_18_gram289 box27686_18_gram290
private theorem box27686_18_gram288_checked : box27686_18_gram288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram284_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram288_run box27686_18_gram288_left_eq box27686_18_gram288_right_eq box27686_18_gram289_checked box27686_18_gram290_checked

def box27686_18_gram284 : Tree 12 := .split 10 0x9831914387a14371437587a375a154a1a471a371 3 7 (-18970789882913) box27686_18_gram285 box27686_18_gram288
private theorem box27686_18_gram284_checked : box27686_18_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram282_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram284_run box27686_18_gram284_left_eq box27686_18_gram284_right_eq box27686_18_gram285_checked box27686_18_gram288_checked

def box27686_18_gram282 : Tree 12 := .split 4 0x327087a3a3717031 1 10 (92309950884086) box27686_18_gram283 box27686_18_gram284
private theorem box27686_18_gram282_checked : box27686_18_gram282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram276_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram282_run box27686_18_gram282_left_eq box27686_18_gram282_right_eq box27686_18_gram283_checked box27686_18_gram284_checked

def box27686_18_gram276 : Tree 12 := .split 0 0x0 1 7 (-92309950884087) box27686_18_gram277 box27686_18_gram282
private theorem box27686_18_gram276_checked : box27686_18_gram276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram275_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram276_run box27686_18_gram276_left_eq box27686_18_gram276_right_eq box27686_18_gram277_checked box27686_18_gram282_checked

private theorem box27686_18_gram291_run : box27686_18_gram275_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram275_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram275_right

private def box27686_18_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram275_right 0 0 1 7 (-92309950884087) false).map Grid.toRows)
private def box27686_18_gram291_left : Option (Grid 12) := box27686_18_gram291_leftRows.map Grid.ofRows
private theorem box27686_18_gram291_left_eq : splitChild? row27686Orientation.signs box27686_18_gram275_right 0 0 1 7 (-92309950884087) false = box27686_18_gram291_left := by decide +kernel

private def box27686_18_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram275_right 0 0 1 7 (-92309950884087) true).map Grid.toRows)
private def box27686_18_gram291_right : Option (Grid 12) := box27686_18_gram291_rightRows.map Grid.ofRows
private theorem box27686_18_gram291_right_eq : splitChild? row27686Orientation.signs box27686_18_gram275_right 0 0 1 7 (-92309950884087) true = box27686_18_gram291_right := by decide +kernel

private def box27686_18_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram291_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_18_gram292_run0 : Option (Grid 12) := box27686_18_gram292_run0Rows.map Grid.ofRows
private theorem box27686_18_gram292_run0_eq : (box27686_18_gram291_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_18_gram292_run0 := by decide +kernel

private theorem box27686_18_gram292_run : box27686_18_gram291_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_18_gram292_run0 :=
  box27686_18_gram292_run0_eq

private def box27686_18_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram292_run0 0 0 1 10 (92309950884086) false).map Grid.toRows)
private def box27686_18_gram292_left : Option (Grid 12) := box27686_18_gram292_leftRows.map Grid.ofRows
private theorem box27686_18_gram292_left_eq : splitChild? row27686Orientation.signs box27686_18_gram292_run0 0 0 1 10 (92309950884086) false = box27686_18_gram292_left := by decide +kernel

private def box27686_18_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram292_run0 0 0 1 10 (92309950884086) true).map Grid.toRows)
private def box27686_18_gram292_right : Option (Grid 12) := box27686_18_gram292_rightRows.map Grid.ofRows
private theorem box27686_18_gram292_right_eq : splitChild? row27686Orientation.signs box27686_18_gram292_run0 0 0 1 10 (92309950884086) true = box27686_18_gram292_right := by decide +kernel

private def box27686_18_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram292_left.bind (run row27686Orientation.signs 21 0x98108094917484939783807387a18471981084a781738073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_18_gram293_run0 : Option (Grid 12) := box27686_18_gram293_run0Rows.map Grid.ofRows
private theorem box27686_18_gram293_run0_eq : (box27686_18_gram292_left.bind (run row27686Orientation.signs 21 0x98108094917484939783807387a18471981084a781738073914387a14371437587a375a154a1a471a371)) = box27686_18_gram293_run0 := by decide +kernel

private theorem box27686_18_gram293_run : box27686_18_gram292_left.bind (run row27686Orientation.signs 21 0x98108094917484939783807387a18471981084a781738073914387a14371437587a375a154a1a471a371) = box27686_18_gram293_run0 :=
  box27686_18_gram293_run0_eq

def box27686_18_gram293 : Tree 12 := .close 21 0x98108094917484939783807387a18471981084a781738073914387a14371437587a375a154a1a471a371
private theorem box27686_18_gram293_checked : box27686_18_gram293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram292_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram293_run (by decide +kernel)

private def box27686_18_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram292_right.bind (run row27686Orientation.signs 7 0x91434371a341437575a154a1a471))).map Grid.toRows)
private def box27686_18_gram294_run0 : Option (Grid 12) := box27686_18_gram294_run0Rows.map Grid.ofRows
private theorem box27686_18_gram294_run0_eq : (box27686_18_gram292_right.bind (run row27686Orientation.signs 7 0x91434371a341437575a154a1a471)) = box27686_18_gram294_run0 := by decide +kernel

private theorem box27686_18_gram294_run : box27686_18_gram292_right.bind (run row27686Orientation.signs 7 0x91434371a341437575a154a1a471) = box27686_18_gram294_run0 :=
  box27686_18_gram294_run0_eq

private def box27686_18_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram294_run0 0 0 3 7 (4846927394696) false).map Grid.toRows)
private def box27686_18_gram294_left : Option (Grid 12) := box27686_18_gram294_leftRows.map Grid.ofRows
private theorem box27686_18_gram294_left_eq : splitChild? row27686Orientation.signs box27686_18_gram294_run0 0 0 3 7 (4846927394696) false = box27686_18_gram294_left := by decide +kernel

private def box27686_18_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram294_run0 0 0 3 7 (4846927394696) true).map Grid.toRows)
private def box27686_18_gram294_right : Option (Grid 12) := box27686_18_gram294_rightRows.map Grid.ofRows
private theorem box27686_18_gram294_right_eq : splitChild? row27686Orientation.signs box27686_18_gram294_run0 0 0 3 7 (4846927394696) true = box27686_18_gram294_right := by decide +kernel

private def box27686_18_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram294_left.bind (run row27686Orientation.signs 24 0x91749783917387a1813097839873807387a18091973191749783817387a198108173807387a187a39143a37143717031))).map Grid.toRows)
private def box27686_18_gram295_run0 : Option (Grid 12) := box27686_18_gram295_run0Rows.map Grid.ofRows
private theorem box27686_18_gram295_run0_eq : (box27686_18_gram294_left.bind (run row27686Orientation.signs 24 0x91749783917387a1813097839873807387a18091973191749783817387a198108173807387a187a39143a37143717031)) = box27686_18_gram295_run0 := by decide +kernel

private theorem box27686_18_gram295_run : box27686_18_gram294_left.bind (run row27686Orientation.signs 24 0x91749783917387a1813097839873807387a18091973191749783817387a198108173807387a187a39143a37143717031) = box27686_18_gram295_run0 :=
  box27686_18_gram295_run0_eq

def box27686_18_gram295 : Tree 12 := .close 24 0x91749783917387a1813097839873807387a18091973191749783817387a198108173807387a187a39143a37143717031
private theorem box27686_18_gram295_checked : box27686_18_gram295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram294_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram295_run (by decide +kernel)

private def box27686_18_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram294_right.bind (run row27686Orientation.signs 30 0xa8718741873184908190981071a881a771949174879381939783908398739173807387a18091973181909810917497839810807387a187a3a3717031))).map Grid.toRows)
private def box27686_18_gram296_run0 : Option (Grid 12) := box27686_18_gram296_run0Rows.map Grid.ofRows
private theorem box27686_18_gram296_run0_eq : (box27686_18_gram294_right.bind (run row27686Orientation.signs 30 0xa8718741873184908190981071a881a771949174879381939783908398739173807387a18091973181909810917497839810807387a187a3a3717031)) = box27686_18_gram296_run0 := by decide +kernel

private theorem box27686_18_gram296_run : box27686_18_gram294_right.bind (run row27686Orientation.signs 30 0xa8718741873184908190981071a881a771949174879381939783908398739173807387a18091973181909810917497839810807387a187a3a3717031) = box27686_18_gram296_run0 :=
  box27686_18_gram296_run0_eq

def box27686_18_gram296 : Tree 12 := .close 30 0xa8718741873184908190981071a881a771949174879381939783908398739173807387a18091973181909810917497839810807387a187a3a3717031
private theorem box27686_18_gram296_checked : box27686_18_gram296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram294_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram296_run (by decide +kernel)

def box27686_18_gram294 : Tree 12 := .split 7 0x91434371a341437575a154a1a471 3 7 (4846927394696) box27686_18_gram295 box27686_18_gram296
private theorem box27686_18_gram294_checked : box27686_18_gram294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram292_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram294_run box27686_18_gram294_left_eq box27686_18_gram294_right_eq box27686_18_gram295_checked box27686_18_gram296_checked

def box27686_18_gram292 : Tree 12 := .split 1 0x7031 1 10 (92309950884086) box27686_18_gram293 box27686_18_gram294
private theorem box27686_18_gram292_checked : box27686_18_gram292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram291_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram292_run box27686_18_gram292_left_eq box27686_18_gram292_right_eq box27686_18_gram293_checked box27686_18_gram294_checked

private def box27686_18_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram291_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_18_gram297_run0 : Option (Grid 12) := box27686_18_gram297_run0Rows.map Grid.ofRows
private theorem box27686_18_gram297_run0_eq : (box27686_18_gram291_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_18_gram297_run0 := by decide +kernel

private theorem box27686_18_gram297_run : box27686_18_gram291_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_18_gram297_run0 :=
  box27686_18_gram297_run0_eq

private def box27686_18_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram297_run0 0 0 1 10 (92309950884086) false).map Grid.toRows)
private def box27686_18_gram297_left : Option (Grid 12) := box27686_18_gram297_leftRows.map Grid.ofRows
private theorem box27686_18_gram297_left_eq : splitChild? row27686Orientation.signs box27686_18_gram297_run0 0 0 1 10 (92309950884086) false = box27686_18_gram297_left := by decide +kernel

private def box27686_18_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram297_run0 0 0 1 10 (92309950884086) true).map Grid.toRows)
private def box27686_18_gram297_right : Option (Grid 12) := box27686_18_gram297_rightRows.map Grid.ofRows
private theorem box27686_18_gram297_right_eq : splitChild? row27686Orientation.signs box27686_18_gram297_run0 0 0 1 10 (92309950884086) true = box27686_18_gram297_right := by decide +kernel

private def box27686_18_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram297_left.bind (run row27686Orientation.signs 31 0x87a18791973171949174819397839873917387a1973191749783817387a197419840981081738073914387a18471437184a74375817387a175a154a1a471))).map Grid.toRows)
private def box27686_18_gram298_run0 : Option (Grid 12) := box27686_18_gram298_run0Rows.map Grid.ofRows
private theorem box27686_18_gram298_run0_eq : (box27686_18_gram297_left.bind (run row27686Orientation.signs 31 0x87a18791973171949174819397839873917387a1973191749783817387a197419840981081738073914387a18471437184a74375817387a175a154a1a471)) = box27686_18_gram298_run0 := by decide +kernel

private theorem box27686_18_gram298_run : box27686_18_gram297_left.bind (run row27686Orientation.signs 31 0x87a18791973171949174819397839873917387a1973191749783817387a197419840981081738073914387a18471437184a74375817387a175a154a1a471) = box27686_18_gram298_run0 :=
  box27686_18_gram298_run0_eq

def box27686_18_gram298 : Tree 12 := .close 31 0x87a18791973171949174819397839873917387a1973191749783817387a197419840981081738073914387a18471437184a74375817387a175a154a1a471
private theorem box27686_18_gram298_checked : box27686_18_gram298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram297_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram298_run (by decide +kernel)

private def box27686_18_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram297_right.bind (run row27686Orientation.signs 8 0x87a187a3a3414371437575a154a1a471))).map Grid.toRows)
private def box27686_18_gram299_run0 : Option (Grid 12) := box27686_18_gram299_run0Rows.map Grid.ofRows
private theorem box27686_18_gram299_run0_eq : (box27686_18_gram297_right.bind (run row27686Orientation.signs 8 0x87a187a3a3414371437575a154a1a471)) = box27686_18_gram299_run0 := by decide +kernel

private theorem box27686_18_gram299_run : box27686_18_gram297_right.bind (run row27686Orientation.signs 8 0x87a187a3a3414371437575a154a1a471) = box27686_18_gram299_run0 :=
  box27686_18_gram299_run0_eq

private def box27686_18_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram299_run0 0 0 3 7 (4846927394696) false).map Grid.toRows)
private def box27686_18_gram299_left : Option (Grid 12) := box27686_18_gram299_leftRows.map Grid.ofRows
private theorem box27686_18_gram299_left_eq : splitChild? row27686Orientation.signs box27686_18_gram299_run0 0 0 3 7 (4846927394696) false = box27686_18_gram299_left := by decide +kernel

private def box27686_18_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram299_run0 0 0 3 7 (4846927394696) true).map Grid.toRows)
private def box27686_18_gram299_right : Option (Grid 12) := box27686_18_gram299_rightRows.map Grid.ofRows
private theorem box27686_18_gram299_right_eq : splitChild? row27686Orientation.signs box27686_18_gram299_run0 0 0 3 7 (4846927394696) true = box27686_18_gram299_right := by decide +kernel

private def box27686_18_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram299_left.bind (run row27686Orientation.signs 32 0xb398b19852b6b2659873b573b2735273b75387a1b781874197313210b398b19852b6917497839873b573b2738173217387a1b781973121303210b398b198b79491749783987391738173217387a18741973121303210917497838173217387a1817387a1817387a1874121303210b1938173217387a1874121303210b3989174978398738173217387a1847187419731917484939783817387a18471984021308493817387a184718473817387a132709810817380739143537143717031))).map Grid.toRows)
private def box27686_18_gram300_run0 : Option (Grid 12) := box27686_18_gram300_run0Rows.map Grid.ofRows
private theorem box27686_18_gram300_run0_eq : (box27686_18_gram299_left.bind (run row27686Orientation.signs 32 0xb398b19852b6b2659873b573b2735273b75387a1b781874197313210b398b19852b6917497839873b573b2738173217387a1b781973121303210b398b198b79491749783987391738173217387a18741973121303210917497838173217387a1817387a1817387a1874121303210b1938173217387a1874121303210b3989174978398738173217387a1847187419731917484939783817387a18471984021308493817387a184718473817387a132709810817380739143537143717031)) = box27686_18_gram300_run0 := by decide +kernel

private def box27686_18_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram300_run0.bind (run row27686Orientation.signs 32 0xb398b19852b6b2659873b573b2735273b75387a1b781874197313210b398b19852b6917497839873b573b2738173217387a1b781973121303210b398b198b79491749783987391738173217387a18741973121303210917497838173217387a1817387a1817387a1874121303210b1938173217387a1874121303210b398))).map Grid.toRows)
private def box27686_18_gram300_run32 : Option (Grid 12) := box27686_18_gram300_run32Rows.map Grid.ofRows
private theorem box27686_18_gram300_run32_eq : (box27686_18_gram300_run0.bind (run row27686Orientation.signs 32 0xb398b19852b6b2659873b573b2735273b75387a1b781874197313210b398b19852b6917497839873b573b2738173217387a1b781973121303210b398b198b79491749783987391738173217387a18741973121303210917497838173217387a1817387a1817387a1874121303210b1938173217387a1874121303210b398)) = box27686_18_gram300_run32 := by decide +kernel

private def box27686_18_gram300_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram300_run32.bind (run row27686Orientation.signs 31 0xb398b19852b6b2659873b573b2735273b75387a1b781874197313210b398b19852b6917497839873b573b2738173217387a1b781973121303210b398b198))).map Grid.toRows)
private def box27686_18_gram300_run64 : Option (Grid 12) := box27686_18_gram300_run64Rows.map Grid.ofRows
private theorem box27686_18_gram300_run64_eq : (box27686_18_gram300_run32.bind (run row27686Orientation.signs 31 0xb398b19852b6b2659873b573b2735273b75387a1b781874197313210b398b19852b6917497839873b573b2738173217387a1b781973121303210b398b198)) = box27686_18_gram300_run64 := by decide +kernel

private theorem box27686_18_gram300_run : box27686_18_gram299_left.bind (run row27686Orientation.signs 95 0xb398b19852b6b2659873b573b2735273b75387a1b781874197313210b398b19852b6917497839873b573b2738173217387a1b781973121303210b398b198b79491749783987391738173217387a18741973121303210917497838173217387a1817387a1817387a1874121303210b1938173217387a1874121303210b3989174978398738173217387a1847187419731917484939783817387a18471984021308493817387a184718473817387a132709810817380739143537143717031) = box27686_18_gram300_run64 :=
  run_from_eq row27686Orientation.signs 32 63 0xb398b19852b6b2659873b573b2735273b75387a1b781874197313210b398b19852b6917497839873b573b2738173217387a1b781973121303210b398b198b79491749783987391738173217387a18741973121303210917497838173217387a1817387a1817387a1874121303210b1938173217387a1874121303210b3989174978398738173217387a1847187419731917484939783817387a18471984021308493817387a184718473817387a132709810817380739143537143717031 box27686_18_gram300_run0_eq (run_from_eq row27686Orientation.signs 32 31 0xb398b19852b6b2659873b573b2735273b75387a1b781874197313210b398b19852b6917497839873b573b2738173217387a1b781973121303210b398b198b79491749783987391738173217387a18741973121303210917497838173217387a1817387a1817387a1874121303210b1938173217387a1874121303210b398 box27686_18_gram300_run32_eq (box27686_18_gram300_run64_eq))

private def box27686_18_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram300_run64 0 0 1 7 (-80811193547058) false).map Grid.toRows)
private def box27686_18_gram300_left : Option (Grid 12) := box27686_18_gram300_leftRows.map Grid.ofRows
private theorem box27686_18_gram300_left_eq : splitChild? row27686Orientation.signs box27686_18_gram300_run64 0 0 1 7 (-80811193547058) false = box27686_18_gram300_left := by decide +kernel

private def box27686_18_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram300_run64 0 0 1 7 (-80811193547058) true).map Grid.toRows)
private def box27686_18_gram300_right : Option (Grid 12) := box27686_18_gram300_rightRows.map Grid.ofRows
private theorem box27686_18_gram300_right_eq : splitChild? row27686Orientation.signs box27686_18_gram300_run64 0 0 1 7 (-80811193547058) true = box27686_18_gram300_right := by decide +kernel

private def box27686_18_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram300_left.bind (run row27686Orientation.signs 10 0xb265b573b2735273b753b56275a1b78153718741))).map Grid.toRows)
private def box27686_18_gram301_run0 : Option (Grid 12) := box27686_18_gram301_run0Rows.map Grid.ofRows
private theorem box27686_18_gram301_run0_eq : (box27686_18_gram300_left.bind (run row27686Orientation.signs 10 0xb265b573b2735273b753b56275a1b78153718741)) = box27686_18_gram301_run0 := by decide +kernel

private theorem box27686_18_gram301_run : box27686_18_gram300_left.bind (run row27686Orientation.signs 10 0xb265b573b2735273b753b56275a1b78153718741) = box27686_18_gram301_run0 :=
  box27686_18_gram301_run0_eq

def box27686_18_gram301 : Tree 12 := .close 10 0xb265b573b2735273b753b56275a1b78153718741
private theorem box27686_18_gram301_checked : box27686_18_gram301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram300_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram301_run (by decide +kernel)

private def box27686_18_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram300_right.bind (run row27686Orientation.signs 8 0xb265b573b2735273b753b56275a15371))).map Grid.toRows)
private def box27686_18_gram302_run0 : Option (Grid 12) := box27686_18_gram302_run0Rows.map Grid.ofRows
private theorem box27686_18_gram302_run0_eq : (box27686_18_gram300_right.bind (run row27686Orientation.signs 8 0xb265b573b2735273b753b56275a15371)) = box27686_18_gram302_run0 := by decide +kernel

private theorem box27686_18_gram302_run : box27686_18_gram300_right.bind (run row27686Orientation.signs 8 0xb265b573b2735273b753b56275a15371) = box27686_18_gram302_run0 :=
  box27686_18_gram302_run0_eq

def box27686_18_gram302 : Tree 12 := .close 8 0xb265b573b2735273b753b56275a15371
private theorem box27686_18_gram302_checked : box27686_18_gram302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram300_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram302_run (by decide +kernel)

def box27686_18_gram300 : Tree 12 := .split 95 0xb398b19852b6b2659873b573b2735273b75387a1b781874197313210b398b19852b6917497839873b573b2738173217387a1b781973121303210b398b198b79491749783987391738173217387a18741973121303210917497838173217387a1817387a1817387a1874121303210b1938173217387a1874121303210b3989174978398738173217387a1847187419731917484939783817387a18471984021308493817387a184718473817387a132709810817380739143537143717031 1 7 (-80811193547058) box27686_18_gram301 box27686_18_gram302
private theorem box27686_18_gram300_checked : box27686_18_gram300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram299_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram300_run box27686_18_gram300_left_eq box27686_18_gram300_right_eq box27686_18_gram301_checked box27686_18_gram302_checked

private def box27686_18_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram299_right.bind (run row27686Orientation.signs 32 0xb398b198b79471948793978370839873917387a18091973191749783817387a18793817387a197319174879397839173817387a19731917487939783817387a1973191748793b1939783817387a187419731b398917497839873817387a1817387a1847187419731917484939783817387a184719810917497838173807387a19840849384738173807387a1981081738073914343717031))).map Grid.toRows)
private def box27686_18_gram303_run0 : Option (Grid 12) := box27686_18_gram303_run0Rows.map Grid.ofRows
private theorem box27686_18_gram303_run0_eq : (box27686_18_gram299_right.bind (run row27686Orientation.signs 32 0xb398b198b79471948793978370839873917387a18091973191749783817387a18793817387a197319174879397839173817387a19731917487939783817387a1973191748793b1939783817387a187419731b398917497839873817387a1817387a1847187419731917484939783817387a184719810917497838173807387a19840849384738173807387a1981081738073914343717031)) = box27686_18_gram303_run0 := by decide +kernel

private def box27686_18_gram303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram303_run0.bind (run row27686Orientation.signs 32 0xb398b198b79471948793978370839873917387a18091973191749783817387a18793817387a197319174879397839173817387a19731917487939783817387a1973191748793b1939783817387a187419731b39891749783))).map Grid.toRows)
private def box27686_18_gram303_run32 : Option (Grid 12) := box27686_18_gram303_run32Rows.map Grid.ofRows
private theorem box27686_18_gram303_run32_eq : (box27686_18_gram303_run0.bind (run row27686Orientation.signs 32 0xb398b198b79471948793978370839873917387a18091973191749783817387a18793817387a197319174879397839173817387a19731917487939783817387a1973191748793b1939783817387a187419731b39891749783)) = box27686_18_gram303_run32 := by decide +kernel

private def box27686_18_gram303_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram303_run32.bind (run row27686Orientation.signs 12 0xb398b198b79471948793978370839873917387a180919731))).map Grid.toRows)
private def box27686_18_gram303_run64 : Option (Grid 12) := box27686_18_gram303_run64Rows.map Grid.ofRows
private theorem box27686_18_gram303_run64_eq : (box27686_18_gram303_run32.bind (run row27686Orientation.signs 12 0xb398b198b79471948793978370839873917387a180919731)) = box27686_18_gram303_run64 := by decide +kernel

private theorem box27686_18_gram303_run : box27686_18_gram299_right.bind (run row27686Orientation.signs 76 0xb398b198b79471948793978370839873917387a18091973191749783817387a18793817387a197319174879397839173817387a19731917487939783817387a1973191748793b1939783817387a187419731b398917497839873817387a1817387a1847187419731917484939783817387a184719810917497838173807387a19840849384738173807387a1981081738073914343717031) = box27686_18_gram303_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0xb398b198b79471948793978370839873917387a18091973191749783817387a18793817387a197319174879397839173817387a19731917487939783817387a1973191748793b1939783817387a187419731b398917497839873817387a1817387a1847187419731917484939783817387a184719810917497838173807387a19840849384738173807387a1981081738073914343717031 box27686_18_gram303_run0_eq (run_from_eq row27686Orientation.signs 32 12 0xb398b198b79471948793978370839873917387a18091973191749783817387a18793817387a197319174879397839173817387a19731917487939783817387a1973191748793b1939783817387a187419731b39891749783 box27686_18_gram303_run32_eq (box27686_18_gram303_run64_eq))

private def box27686_18_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram303_run64 0 0 1 10 (103808708221115) false).map Grid.toRows)
private def box27686_18_gram303_left : Option (Grid 12) := box27686_18_gram303_leftRows.map Grid.ofRows
private theorem box27686_18_gram303_left_eq : splitChild? row27686Orientation.signs box27686_18_gram303_run64 0 0 1 10 (103808708221115) false = box27686_18_gram303_left := by decide +kernel

private def box27686_18_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram303_run64 0 0 1 10 (103808708221115) true).map Grid.toRows)
private def box27686_18_gram303_right : Option (Grid 12) := box27686_18_gram303_rightRows.map Grid.ofRows
private theorem box27686_18_gram303_right_eq : splitChild? row27686Orientation.signs box27686_18_gram303_run64 0 0 1 10 (103808708221115) true = box27686_18_gram303_right := by decide +kernel

private def box27686_18_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram303_left.bind (run row27686Orientation.signs 9 0x52b6b573b2735273b75375a1b78153713270))).map Grid.toRows)
private def box27686_18_gram304_run0 : Option (Grid 12) := box27686_18_gram304_run0Rows.map Grid.ofRows
private theorem box27686_18_gram304_run0_eq : (box27686_18_gram303_left.bind (run row27686Orientation.signs 9 0x52b6b573b2735273b75375a1b78153713270)) = box27686_18_gram304_run0 := by decide +kernel

private theorem box27686_18_gram304_run : box27686_18_gram303_left.bind (run row27686Orientation.signs 9 0x52b6b573b2735273b75375a1b78153713270) = box27686_18_gram304_run0 :=
  box27686_18_gram304_run0_eq

def box27686_18_gram304 : Tree 12 := .close 9 0x52b6b573b2735273b75375a1b78153713270
private theorem box27686_18_gram304_checked : box27686_18_gram304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram303_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram304_run (by decide +kernel)

private def box27686_18_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram303_right.bind (run row27686Orientation.signs 9 0x52b6b573b2735273b75375a1b78153713270))).map Grid.toRows)
private def box27686_18_gram305_run0 : Option (Grid 12) := box27686_18_gram305_run0Rows.map Grid.ofRows
private theorem box27686_18_gram305_run0_eq : (box27686_18_gram303_right.bind (run row27686Orientation.signs 9 0x52b6b573b2735273b75375a1b78153713270)) = box27686_18_gram305_run0 := by decide +kernel

private theorem box27686_18_gram305_run : box27686_18_gram303_right.bind (run row27686Orientation.signs 9 0x52b6b573b2735273b75375a1b78153713270) = box27686_18_gram305_run0 :=
  box27686_18_gram305_run0_eq

def box27686_18_gram305 : Tree 12 := .close 9 0x52b6b573b2735273b75375a1b78153713270
private theorem box27686_18_gram305_checked : box27686_18_gram305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram303_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram305_run (by decide +kernel)

def box27686_18_gram303 : Tree 12 := .split 76 0xb398b198b79471948793978370839873917387a18091973191749783817387a18793817387a197319174879397839173817387a19731917487939783817387a1973191748793b1939783817387a187419731b398917497839873817387a1817387a1847187419731917484939783817387a184719810917497838173807387a19840849384738173807387a1981081738073914343717031 1 10 (103808708221115) box27686_18_gram304 box27686_18_gram305
private theorem box27686_18_gram303_checked : box27686_18_gram303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram299_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram303_run box27686_18_gram303_left_eq box27686_18_gram303_right_eq box27686_18_gram304_checked box27686_18_gram305_checked

def box27686_18_gram299 : Tree 12 := .split 8 0x87a187a3a3414371437575a154a1a471 3 7 (4846927394696) box27686_18_gram300 box27686_18_gram303
private theorem box27686_18_gram299_checked : box27686_18_gram299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram297_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram299_run box27686_18_gram299_left_eq box27686_18_gram299_right_eq box27686_18_gram300_checked box27686_18_gram303_checked

def box27686_18_gram297 : Tree 12 := .split 2 0x87a3a371 1 10 (92309950884086) box27686_18_gram298 box27686_18_gram299
private theorem box27686_18_gram297_checked : box27686_18_gram297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram291_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram297_run box27686_18_gram297_left_eq box27686_18_gram297_right_eq box27686_18_gram298_checked box27686_18_gram299_checked

def box27686_18_gram291 : Tree 12 := .split 0 0x0 1 7 (-92309950884087) box27686_18_gram292 box27686_18_gram297
private theorem box27686_18_gram291_checked : box27686_18_gram291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram275_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram291_run box27686_18_gram291_left_eq box27686_18_gram291_right_eq box27686_18_gram292_checked box27686_18_gram297_checked

def box27686_18_gram275 : Tree 12 := .split 1 0x75a1 3 7 (-7061931244108) box27686_18_gram276 box27686_18_gram291
theorem box27686_18_gram275_checked : box27686_18_gram275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram259_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram275_run box27686_18_gram275_left_eq box27686_18_gram275_right_eq box27686_18_gram276_checked box27686_18_gram291_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
