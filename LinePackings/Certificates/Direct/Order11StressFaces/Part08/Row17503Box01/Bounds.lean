module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17503_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17503Pattern row17503Cuts (194647598996347, 195077464062342)))).map Grid.toRows)
def box17503_1_start : Option (Grid 11) := box17503_1_startRows.map Grid.ofRows
theorem box17503_1_start_eq : (some (angleStart row17503Pattern row17503Cuts (194647598996347, 195077464062342))) = box17503_1_start := by decide +kernel

def box17503_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_start.bind (run row17503Orientation.signs 8 0x612021303210213032102130321021303210403121303210))).map Grid.toRows)
def box17503_1_gram0_run0 : Option (Grid 11) := box17503_1_gram0_run0Rows.map Grid.ofRows
theorem box17503_1_gram0_run0_eq : (box17503_1_start.bind (run row17503Orientation.signs 8 0x612021303210213032102130321021303210403121303210)) = box17503_1_gram0_run0 := by decide +kernel

def box17503_1_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram0_run0.bind (run row17503Orientation.signs 4 0x6120213032102130))).map Grid.toRows)
def box17503_1_gram0_run8 : Option (Grid 11) := box17503_1_gram0_run8Rows.map Grid.ofRows
theorem box17503_1_gram0_run8_eq : (box17503_1_gram0_run0.bind (run row17503Orientation.signs 4 0x6120213032102130)) = box17503_1_gram0_run8 := by decide +kernel

theorem box17503_1_gram0_run : box17503_1_start.bind (run row17503Orientation.signs 12 0x612021303210213032102130321021303210403121303210) = box17503_1_gram0_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x612021303210213032102130321021303210403121303210 box17503_1_gram0_run0_eq (box17503_1_gram0_run8_eq)

def box17503_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram0_run8 0 0 1 10 (91405350363414) false).map Grid.toRows)
def box17503_1_gram0_left : Option (Grid 11) := box17503_1_gram0_leftRows.map Grid.ofRows
theorem box17503_1_gram0_left_eq : splitChild? row17503Orientation.signs box17503_1_gram0_run8 0 0 1 10 (91405350363414) false = box17503_1_gram0_left := by decide +kernel

def box17503_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram0_run8 0 0 1 10 (91405350363414) true).map Grid.toRows)
def box17503_1_gram0_right : Option (Grid 11) := box17503_1_gram0_rightRows.map Grid.ofRows
theorem box17503_1_gram0_right_eq : splitChild? row17503Orientation.signs box17503_1_gram0_run8 0 0 1 10 (91405350363414) true = box17503_1_gram0_right := by decide +kernel

theorem box17503_1_gram1_run : box17503_1_gram0_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram0_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram0_left

def box17503_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram0_left 0 0 8 10 (-91405350363414) false).map Grid.toRows)
def box17503_1_gram1_left : Option (Grid 11) := box17503_1_gram1_leftRows.map Grid.ofRows
theorem box17503_1_gram1_left_eq : splitChild? row17503Orientation.signs box17503_1_gram0_left 0 0 8 10 (-91405350363414) false = box17503_1_gram1_left := by decide +kernel

def box17503_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram0_left 0 0 8 10 (-91405350363414) true).map Grid.toRows)
def box17503_1_gram1_right : Option (Grid 11) := box17503_1_gram1_rightRows.map Grid.ofRows
theorem box17503_1_gram1_right_eq : splitChild? row17503Orientation.signs box17503_1_gram0_left 0 0 8 10 (-91405350363414) true = box17503_1_gram1_right := by decide +kernel

def box17503_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram1_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
def box17503_1_gram2_run0 : Option (Grid 11) := box17503_1_gram2_run0Rows.map Grid.ofRows
theorem box17503_1_gram2_run0_eq : (box17503_1_gram1_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_1_gram2_run0 := by decide +kernel

theorem box17503_1_gram2_run : box17503_1_gram1_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_1_gram2_run0 :=
  box17503_1_gram2_run0_eq

def box17503_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram2_run0 0 0 1 8 (94845968407414) false).map Grid.toRows)
def box17503_1_gram2_left : Option (Grid 11) := box17503_1_gram2_leftRows.map Grid.ofRows
theorem box17503_1_gram2_left_eq : splitChild? row17503Orientation.signs box17503_1_gram2_run0 0 0 1 8 (94845968407414) false = box17503_1_gram2_left := by decide +kernel

def box17503_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram2_run0 0 0 1 8 (94845968407414) true).map Grid.toRows)
def box17503_1_gram2_right : Option (Grid 11) := box17503_1_gram2_rightRows.map Grid.ofRows
theorem box17503_1_gram2_right_eq : splitChild? row17503Orientation.signs box17503_1_gram2_run0 0 0 1 8 (94845968407414) true = box17503_1_gram2_right := by decide +kernel

theorem box17503_1_gram20_run : box17503_1_gram2_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram2_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram2_right

def box17503_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram2_right 0 0 1 10 (39569293513950) false).map Grid.toRows)
def box17503_1_gram20_left : Option (Grid 11) := box17503_1_gram20_leftRows.map Grid.ofRows
theorem box17503_1_gram20_left_eq : splitChild? row17503Orientation.signs box17503_1_gram2_right 0 0 1 10 (39569293513950) false = box17503_1_gram20_left := by decide +kernel

def box17503_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram2_right 0 0 1 10 (39569293513950) true).map Grid.toRows)
def box17503_1_gram20_right : Option (Grid 11) := box17503_1_gram20_rightRows.map Grid.ofRows
theorem box17503_1_gram20_right_eq : splitChild? row17503Orientation.signs box17503_1_gram2_right 0 0 1 10 (39569293513950) true = box17503_1_gram20_right := by decide +kernel

theorem box17503_1_gram70_run : box17503_1_gram20_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram20_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram20_right

def box17503_1_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram20_right 0 0 8 10 (-143241407212878) false).map Grid.toRows)
def box17503_1_gram70_left : Option (Grid 11) := box17503_1_gram70_leftRows.map Grid.ofRows
theorem box17503_1_gram70_left_eq : splitChild? row17503Orientation.signs box17503_1_gram20_right 0 0 8 10 (-143241407212878) false = box17503_1_gram70_left := by decide +kernel

def box17503_1_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram20_right 0 0 8 10 (-143241407212878) true).map Grid.toRows)
def box17503_1_gram70_right : Option (Grid 11) := box17503_1_gram70_rightRows.map Grid.ofRows
theorem box17503_1_gram70_right_eq : splitChild? row17503Orientation.signs box17503_1_gram20_right 0 0 8 10 (-143241407212878) true = box17503_1_gram70_right := by decide +kernel

def box17503_1_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram70_left.bind (run row17503Orientation.signs 7 0xa28582a5a28582a5a28582a5a285))).map Grid.toRows)
def box17503_1_gram71_run0 : Option (Grid 11) := box17503_1_gram71_run0Rows.map Grid.ofRows
theorem box17503_1_gram71_run0_eq : (box17503_1_gram70_left.bind (run row17503Orientation.signs 7 0xa28582a5a28582a5a28582a5a285)) = box17503_1_gram71_run0 := by decide +kernel

theorem box17503_1_gram71_run : box17503_1_gram70_left.bind (run row17503Orientation.signs 7 0xa28582a5a28582a5a28582a5a285) = box17503_1_gram71_run0 :=
  box17503_1_gram71_run0_eq

def box17503_1_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram71_run0 0 0 1 8 (144961716234878) false).map Grid.toRows)
def box17503_1_gram71_left : Option (Grid 11) := box17503_1_gram71_leftRows.map Grid.ofRows
theorem box17503_1_gram71_left_eq : splitChild? row17503Orientation.signs box17503_1_gram71_run0 0 0 1 8 (144961716234878) false = box17503_1_gram71_left := by decide +kernel

def box17503_1_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram71_run0 0 0 1 8 (144961716234878) true).map Grid.toRows)
def box17503_1_gram71_right : Option (Grid 11) := box17503_1_gram71_rightRows.map Grid.ofRows
theorem box17503_1_gram71_right_eq : splitChild? row17503Orientation.signs box17503_1_gram71_run0 0 0 1 8 (144961716234878) true = box17503_1_gram71_right := by decide +kernel

theorem box17503_1_gram140_run : box17503_1_gram70_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram70_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram70_right

def box17503_1_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram70_right 0 0 1 8 (144961716234878) false).map Grid.toRows)
def box17503_1_gram140_left : Option (Grid 11) := box17503_1_gram140_leftRows.map Grid.ofRows
theorem box17503_1_gram140_left_eq : splitChild? row17503Orientation.signs box17503_1_gram70_right 0 0 1 8 (144961716234878) false = box17503_1_gram140_left := by decide +kernel

def box17503_1_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram70_right 0 0 1 8 (144961716234878) true).map Grid.toRows)
def box17503_1_gram140_right : Option (Grid 11) := box17503_1_gram140_rightRows.map Grid.ofRows
theorem box17503_1_gram140_right_eq : splitChild? row17503Orientation.signs box17503_1_gram70_right 0 0 1 8 (144961716234878) true = box17503_1_gram140_right := by decide +kernel

def box17503_1_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram140_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_1_gram156_run0 : Option (Grid 11) := box17503_1_gram156_run0Rows.map Grid.ofRows
theorem box17503_1_gram156_run0_eq : (box17503_1_gram140_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_1_gram156_run0 := by decide +kernel

theorem box17503_1_gram156_run : box17503_1_gram140_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_1_gram156_run0 :=
  box17503_1_gram156_run0_eq

def box17503_1_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram156_run0 0 0 1 10 (65487321938682) false).map Grid.toRows)
def box17503_1_gram156_left : Option (Grid 11) := box17503_1_gram156_leftRows.map Grid.ofRows
theorem box17503_1_gram156_left_eq : splitChild? row17503Orientation.signs box17503_1_gram156_run0 0 0 1 10 (65487321938682) false = box17503_1_gram156_left := by decide +kernel

def box17503_1_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram156_run0 0 0 1 10 (65487321938682) true).map Grid.toRows)
def box17503_1_gram156_right : Option (Grid 11) := box17503_1_gram156_rightRows.map Grid.ofRows
theorem box17503_1_gram156_right_eq : splitChild? row17503Orientation.signs box17503_1_gram156_run0 0 0 1 10 (65487321938682) true = box17503_1_gram156_right := by decide +kernel

def box17503_1_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_1_gram268_run0 : Option (Grid 11) := box17503_1_gram268_run0Rows.map Grid.ofRows
theorem box17503_1_gram268_run0_eq : (box17503_1_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_1_gram268_run0 := by decide +kernel

theorem box17503_1_gram268_run : box17503_1_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_1_gram268_run0 :=
  box17503_1_gram268_run0_eq

def box17503_1_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram268_run0 0 0 8 10 (-91405350363414) false).map Grid.toRows)
def box17503_1_gram268_left : Option (Grid 11) := box17503_1_gram268_leftRows.map Grid.ofRows
theorem box17503_1_gram268_left_eq : splitChild? row17503Orientation.signs box17503_1_gram268_run0 0 0 8 10 (-91405350363414) false = box17503_1_gram268_left := by decide +kernel

def box17503_1_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram268_run0 0 0 8 10 (-91405350363414) true).map Grid.toRows)
def box17503_1_gram268_right : Option (Grid 11) := box17503_1_gram268_rightRows.map Grid.ofRows
theorem box17503_1_gram268_right_eq : splitChild? row17503Orientation.signs box17503_1_gram268_run0 0 0 8 10 (-91405350363414) true = box17503_1_gram268_right := by decide +kernel

def box17503_1_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram268_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
def box17503_1_gram269_run0 : Option (Grid 11) := box17503_1_gram269_run0Rows.map Grid.ofRows
theorem box17503_1_gram269_run0_eq : (box17503_1_gram268_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_1_gram269_run0 := by decide +kernel

theorem box17503_1_gram269_run : box17503_1_gram268_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_1_gram269_run0 :=
  box17503_1_gram269_run0_eq

def box17503_1_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram269_run0 0 0 1 8 (94845968407414) false).map Grid.toRows)
def box17503_1_gram269_left : Option (Grid 11) := box17503_1_gram269_leftRows.map Grid.ofRows
theorem box17503_1_gram269_left_eq : splitChild? row17503Orientation.signs box17503_1_gram269_run0 0 0 1 8 (94845968407414) false = box17503_1_gram269_left := by decide +kernel

def box17503_1_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram269_run0 0 0 1 8 (94845968407414) true).map Grid.toRows)
def box17503_1_gram269_right : Option (Grid 11) := box17503_1_gram269_rightRows.map Grid.ofRows
theorem box17503_1_gram269_right_eq : splitChild? row17503Orientation.signs box17503_1_gram269_run0 0 0 1 8 (94845968407414) true = box17503_1_gram269_right := by decide +kernel

theorem box17503_1_gram270_run : box17503_1_gram269_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram269_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram269_left

def box17503_1_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram269_left 0 0 1 10 (143241407212878) false).map Grid.toRows)
def box17503_1_gram270_left : Option (Grid 11) := box17503_1_gram270_leftRows.map Grid.ofRows
theorem box17503_1_gram270_left_eq : splitChild? row17503Orientation.signs box17503_1_gram269_left 0 0 1 10 (143241407212878) false = box17503_1_gram270_left := by decide +kernel

def box17503_1_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram269_left 0 0 1 10 (143241407212878) true).map Grid.toRows)
def box17503_1_gram270_right : Option (Grid 11) := box17503_1_gram270_rightRows.map Grid.ofRows
theorem box17503_1_gram270_right_eq : splitChild? row17503Orientation.signs box17503_1_gram269_left 0 0 1 10 (143241407212878) true = box17503_1_gram270_right := by decide +kernel

def box17503_1_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram270_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_1_gram314_run0 : Option (Grid 11) := box17503_1_gram314_run0Rows.map Grid.ofRows
theorem box17503_1_gram314_run0_eq : (box17503_1_gram270_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_1_gram314_run0 := by decide +kernel

theorem box17503_1_gram314_run : box17503_1_gram270_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_1_gram314_run0 :=
  box17503_1_gram314_run0_eq

def box17503_1_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram314_run0 0 0 8 10 (-143241407212878) false).map Grid.toRows)
def box17503_1_gram314_left : Option (Grid 11) := box17503_1_gram314_leftRows.map Grid.ofRows
theorem box17503_1_gram314_left_eq : splitChild? row17503Orientation.signs box17503_1_gram314_run0 0 0 8 10 (-143241407212878) false = box17503_1_gram314_left := by decide +kernel

def box17503_1_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram314_run0 0 0 8 10 (-143241407212878) true).map Grid.toRows)
def box17503_1_gram314_right : Option (Grid 11) := box17503_1_gram314_rightRows.map Grid.ofRows
theorem box17503_1_gram314_right_eq : splitChild? row17503Orientation.signs box17503_1_gram314_run0 0 0 8 10 (-143241407212878) true = box17503_1_gram314_right := by decide +kernel

theorem box17503_1_gram367_run : box17503_1_gram269_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram269_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram269_right

def box17503_1_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram269_right 0 0 1 10 (143241407212878) false).map Grid.toRows)
def box17503_1_gram367_left : Option (Grid 11) := box17503_1_gram367_leftRows.map Grid.ofRows
theorem box17503_1_gram367_left_eq : splitChild? row17503Orientation.signs box17503_1_gram269_right 0 0 1 10 (143241407212878) false = box17503_1_gram367_left := by decide +kernel

def box17503_1_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram269_right 0 0 1 10 (143241407212878) true).map Grid.toRows)
def box17503_1_gram367_right : Option (Grid 11) := box17503_1_gram367_rightRows.map Grid.ofRows
theorem box17503_1_gram367_right_eq : splitChild? row17503Orientation.signs box17503_1_gram269_right 0 0 1 10 (143241407212878) true = box17503_1_gram367_right := by decide +kernel

theorem box17503_1_gram368_run : box17503_1_gram367_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram367_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram367_left

def box17503_1_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram367_left 0 0 8 10 (-143241407212878) false).map Grid.toRows)
def box17503_1_gram368_left : Option (Grid 11) := box17503_1_gram368_leftRows.map Grid.ofRows
theorem box17503_1_gram368_left_eq : splitChild? row17503Orientation.signs box17503_1_gram367_left 0 0 8 10 (-143241407212878) false = box17503_1_gram368_left := by decide +kernel

def box17503_1_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram367_left 0 0 8 10 (-143241407212878) true).map Grid.toRows)
def box17503_1_gram368_right : Option (Grid 11) := box17503_1_gram368_rightRows.map Grid.ofRows
theorem box17503_1_gram368_right_eq : splitChild? row17503Orientation.signs box17503_1_gram367_left 0 0 8 10 (-143241407212878) true = box17503_1_gram368_right := by decide +kernel

theorem box17503_1_gram406_run : box17503_1_gram368_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram368_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram368_right

def box17503_1_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram368_right 0 0 1 8 (144961716234878) false).map Grid.toRows)
def box17503_1_gram406_left : Option (Grid 11) := box17503_1_gram406_leftRows.map Grid.ofRows
theorem box17503_1_gram406_left_eq : splitChild? row17503Orientation.signs box17503_1_gram368_right 0 0 1 8 (144961716234878) false = box17503_1_gram406_left := by decide +kernel

def box17503_1_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram368_right 0 0 1 8 (144961716234878) true).map Grid.toRows)
def box17503_1_gram406_right : Option (Grid 11) := box17503_1_gram406_rightRows.map Grid.ofRows
theorem box17503_1_gram406_right_eq : splitChild? row17503Orientation.signs box17503_1_gram368_right 0 0 1 8 (144961716234878) true = box17503_1_gram406_right := by decide +kernel

theorem box17503_1_gram407_run : box17503_1_gram406_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram406_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram406_left

def box17503_1_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram406_left 0 0 1 10 (117323378788146) false).map Grid.toRows)
def box17503_1_gram407_left : Option (Grid 11) := box17503_1_gram407_leftRows.map Grid.ofRows
theorem box17503_1_gram407_left_eq : splitChild? row17503Orientation.signs box17503_1_gram406_left 0 0 1 10 (117323378788146) false = box17503_1_gram407_left := by decide +kernel

def box17503_1_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram406_left 0 0 1 10 (117323378788146) true).map Grid.toRows)
def box17503_1_gram407_right : Option (Grid 11) := box17503_1_gram407_rightRows.map Grid.ofRows
theorem box17503_1_gram407_right_eq : splitChild? row17503Orientation.signs box17503_1_gram406_left 0 0 1 10 (117323378788146) true = box17503_1_gram407_right := by decide +kernel

def box17503_1_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram406_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_1_gram464_run0 : Option (Grid 11) := box17503_1_gram464_run0Rows.map Grid.ofRows
theorem box17503_1_gram464_run0_eq : (box17503_1_gram406_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_1_gram464_run0 := by decide +kernel

theorem box17503_1_gram464_run : box17503_1_gram406_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_1_gram464_run0 :=
  box17503_1_gram464_run0_eq

def box17503_1_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram464_run0 0 0 1 10 (117323378788146) false).map Grid.toRows)
def box17503_1_gram464_left : Option (Grid 11) := box17503_1_gram464_leftRows.map Grid.ofRows
theorem box17503_1_gram464_left_eq : splitChild? row17503Orientation.signs box17503_1_gram464_run0 0 0 1 10 (117323378788146) false = box17503_1_gram464_left := by decide +kernel

def box17503_1_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram464_run0 0 0 1 10 (117323378788146) true).map Grid.toRows)
def box17503_1_gram464_right : Option (Grid 11) := box17503_1_gram464_rightRows.map Grid.ofRows
theorem box17503_1_gram464_right_eq : splitChild? row17503Orientation.signs box17503_1_gram464_run0 0 0 1 10 (117323378788146) true = box17503_1_gram464_right := by decide +kernel

theorem box17503_1_gram465_run : box17503_1_gram464_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram464_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram464_left

def box17503_1_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram464_left 0 0 8 10 (-117323378788146) false).map Grid.toRows)
def box17503_1_gram465_left : Option (Grid 11) := box17503_1_gram465_leftRows.map Grid.ofRows
theorem box17503_1_gram465_left_eq : splitChild? row17503Orientation.signs box17503_1_gram464_left 0 0 8 10 (-117323378788146) false = box17503_1_gram465_left := by decide +kernel

def box17503_1_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram464_left 0 0 8 10 (-117323378788146) true).map Grid.toRows)
def box17503_1_gram465_right : Option (Grid 11) := box17503_1_gram465_rightRows.map Grid.ofRows
theorem box17503_1_gram465_right_eq : splitChild? row17503Orientation.signs box17503_1_gram464_left 0 0 8 10 (-117323378788146) true = box17503_1_gram465_right := by decide +kernel

def box17503_1_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram367_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_1_gram531_run0 : Option (Grid 11) := box17503_1_gram531_run0Rows.map Grid.ofRows
theorem box17503_1_gram531_run0_eq : (box17503_1_gram367_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_1_gram531_run0 := by decide +kernel

theorem box17503_1_gram531_run : box17503_1_gram367_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_1_gram531_run0 :=
  box17503_1_gram531_run0_eq

def box17503_1_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram531_run0 0 0 8 10 (-143241407212878) false).map Grid.toRows)
def box17503_1_gram531_left : Option (Grid 11) := box17503_1_gram531_leftRows.map Grid.ofRows
theorem box17503_1_gram531_left_eq : splitChild? row17503Orientation.signs box17503_1_gram531_run0 0 0 8 10 (-143241407212878) false = box17503_1_gram531_left := by decide +kernel

def box17503_1_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram531_run0 0 0 8 10 (-143241407212878) true).map Grid.toRows)
def box17503_1_gram531_right : Option (Grid 11) := box17503_1_gram531_rightRows.map Grid.ofRows
theorem box17503_1_gram531_right_eq : splitChild? row17503Orientation.signs box17503_1_gram531_run0 0 0 8 10 (-143241407212878) true = box17503_1_gram531_right := by decide +kernel

theorem box17503_1_gram541_run : box17503_1_gram531_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram531_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram531_right

def box17503_1_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram531_right 0 0 1 8 (144961716234878) false).map Grid.toRows)
def box17503_1_gram541_left : Option (Grid 11) := box17503_1_gram541_leftRows.map Grid.ofRows
theorem box17503_1_gram541_left_eq : splitChild? row17503Orientation.signs box17503_1_gram531_right 0 0 1 8 (144961716234878) false = box17503_1_gram541_left := by decide +kernel

def box17503_1_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram531_right 0 0 1 8 (144961716234878) true).map Grid.toRows)
def box17503_1_gram541_right : Option (Grid 11) := box17503_1_gram541_rightRows.map Grid.ofRows
theorem box17503_1_gram541_right_eq : splitChild? row17503Orientation.signs box17503_1_gram531_right 0 0 1 8 (144961716234878) true = box17503_1_gram541_right := by decide +kernel

theorem box17503_1_gram542_run : box17503_1_gram541_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram541_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram541_left

def box17503_1_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram541_left 0 0 1 10 (169159435637610) false).map Grid.toRows)
def box17503_1_gram542_left : Option (Grid 11) := box17503_1_gram542_leftRows.map Grid.ofRows
theorem box17503_1_gram542_left_eq : splitChild? row17503Orientation.signs box17503_1_gram541_left 0 0 1 10 (169159435637610) false = box17503_1_gram542_left := by decide +kernel

def box17503_1_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram541_left 0 0 1 10 (169159435637610) true).map Grid.toRows)
def box17503_1_gram542_right : Option (Grid 11) := box17503_1_gram542_rightRows.map Grid.ofRows
theorem box17503_1_gram542_right_eq : splitChild? row17503Orientation.signs box17503_1_gram541_left 0 0 1 10 (169159435637610) true = box17503_1_gram542_right := by decide +kernel

theorem box17503_1_gram596_run : box17503_1_gram268_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram268_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram268_right

def box17503_1_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram268_right 0 0 1 8 (94845968407414) false).map Grid.toRows)
def box17503_1_gram596_left : Option (Grid 11) := box17503_1_gram596_leftRows.map Grid.ofRows
theorem box17503_1_gram596_left_eq : splitChild? row17503Orientation.signs box17503_1_gram268_right 0 0 1 8 (94845968407414) false = box17503_1_gram596_left := by decide +kernel

def box17503_1_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram268_right 0 0 1 8 (94845968407414) true).map Grid.toRows)
def box17503_1_gram596_right : Option (Grid 11) := box17503_1_gram596_rightRows.map Grid.ofRows
theorem box17503_1_gram596_right_eq : splitChild? row17503Orientation.signs box17503_1_gram268_right 0 0 1 8 (94845968407414) true = box17503_1_gram596_right := by decide +kernel

theorem box17503_1_gram626_run : box17503_1_gram596_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram596_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram596_right

def box17503_1_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram596_right 0 0 1 10 (143241407212878) false).map Grid.toRows)
def box17503_1_gram626_left : Option (Grid 11) := box17503_1_gram626_leftRows.map Grid.ofRows
theorem box17503_1_gram626_left_eq : splitChild? row17503Orientation.signs box17503_1_gram596_right 0 0 1 10 (143241407212878) false = box17503_1_gram626_left := by decide +kernel

def box17503_1_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram596_right 0 0 1 10 (143241407212878) true).map Grid.toRows)
def box17503_1_gram626_right : Option (Grid 11) := box17503_1_gram626_rightRows.map Grid.ofRows
theorem box17503_1_gram626_right_eq : splitChild? row17503Orientation.signs box17503_1_gram596_right 0 0 1 10 (143241407212878) true = box17503_1_gram626_right := by decide +kernel

theorem box17503_1_gram627_run : box17503_1_gram626_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram626_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram626_left

def box17503_1_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram626_left 0 0 8 10 (-39569293513950) false).map Grid.toRows)
def box17503_1_gram627_left : Option (Grid 11) := box17503_1_gram627_leftRows.map Grid.ofRows
theorem box17503_1_gram627_left_eq : splitChild? row17503Orientation.signs box17503_1_gram626_left 0 0 8 10 (-39569293513950) false = box17503_1_gram627_left := by decide +kernel

def box17503_1_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram626_left 0 0 8 10 (-39569293513950) true).map Grid.toRows)
def box17503_1_gram627_right : Option (Grid 11) := box17503_1_gram627_rightRows.map Grid.ofRows
theorem box17503_1_gram627_right_eq : splitChild? row17503Orientation.signs box17503_1_gram626_left 0 0 8 10 (-39569293513950) true = box17503_1_gram627_right := by decide +kernel

theorem box17503_1_gram628_run : box17503_1_gram627_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram627_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram627_left

def box17503_1_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram627_left 0 0 1 8 (144961716234878) false).map Grid.toRows)
def box17503_1_gram628_left : Option (Grid 11) := box17503_1_gram628_leftRows.map Grid.ofRows
theorem box17503_1_gram628_left_eq : splitChild? row17503Orientation.signs box17503_1_gram627_left 0 0 1 8 (144961716234878) false = box17503_1_gram628_left := by decide +kernel

def box17503_1_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram627_left 0 0 1 8 (144961716234878) true).map Grid.toRows)
def box17503_1_gram628_right : Option (Grid 11) := box17503_1_gram628_rightRows.map Grid.ofRows
theorem box17503_1_gram628_right_eq : splitChild? row17503Orientation.signs box17503_1_gram627_left 0 0 1 8 (144961716234878) true = box17503_1_gram628_right := by decide +kernel

def box17503_1_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram628_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_1_gram652_run0 : Option (Grid 11) := box17503_1_gram652_run0Rows.map Grid.ofRows
theorem box17503_1_gram652_run0_eq : (box17503_1_gram628_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_1_gram652_run0 := by decide +kernel

theorem box17503_1_gram652_run : box17503_1_gram628_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_1_gram652_run0 :=
  box17503_1_gram652_run0_eq

def box17503_1_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram652_run0 0 0 1 10 (117323378788146) false).map Grid.toRows)
def box17503_1_gram652_left : Option (Grid 11) := box17503_1_gram652_leftRows.map Grid.ofRows
theorem box17503_1_gram652_left_eq : splitChild? row17503Orientation.signs box17503_1_gram652_run0 0 0 1 10 (117323378788146) false = box17503_1_gram652_left := by decide +kernel

def box17503_1_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram652_run0 0 0 1 10 (117323378788146) true).map Grid.toRows)
def box17503_1_gram652_right : Option (Grid 11) := box17503_1_gram652_rightRows.map Grid.ofRows
theorem box17503_1_gram652_right_eq : splitChild? row17503Orientation.signs box17503_1_gram652_run0 0 0 1 10 (117323378788146) true = box17503_1_gram652_right := by decide +kernel

def box17503_1_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram652_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_1_gram672_run0 : Option (Grid 11) := box17503_1_gram672_run0Rows.map Grid.ofRows
theorem box17503_1_gram672_run0_eq : (box17503_1_gram652_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_1_gram672_run0 := by decide +kernel

theorem box17503_1_gram672_run : box17503_1_gram652_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_1_gram672_run0 :=
  box17503_1_gram672_run0_eq

def box17503_1_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram672_run0 0 0 8 10 (-65487321938682) false).map Grid.toRows)
def box17503_1_gram672_left : Option (Grid 11) := box17503_1_gram672_leftRows.map Grid.ofRows
theorem box17503_1_gram672_left_eq : splitChild? row17503Orientation.signs box17503_1_gram672_run0 0 0 8 10 (-65487321938682) false = box17503_1_gram672_left := by decide +kernel

def box17503_1_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram672_run0 0 0 8 10 (-65487321938682) true).map Grid.toRows)
def box17503_1_gram672_right : Option (Grid 11) := box17503_1_gram672_rightRows.map Grid.ofRows
theorem box17503_1_gram672_right_eq : splitChild? row17503Orientation.signs box17503_1_gram672_run0 0 0 8 10 (-65487321938682) true = box17503_1_gram672_right := by decide +kernel

def box17503_1_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram626_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_1_gram750_run0 : Option (Grid 11) := box17503_1_gram750_run0Rows.map Grid.ofRows
theorem box17503_1_gram750_run0_eq : (box17503_1_gram626_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_1_gram750_run0 := by decide +kernel

theorem box17503_1_gram750_run : box17503_1_gram626_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_1_gram750_run0 :=
  box17503_1_gram750_run0_eq

def box17503_1_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram750_run0 0 0 8 10 (-39569293513950) false).map Grid.toRows)
def box17503_1_gram750_left : Option (Grid 11) := box17503_1_gram750_leftRows.map Grid.ofRows
theorem box17503_1_gram750_left_eq : splitChild? row17503Orientation.signs box17503_1_gram750_run0 0 0 8 10 (-39569293513950) false = box17503_1_gram750_left := by decide +kernel

def box17503_1_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram750_run0 0 0 8 10 (-39569293513950) true).map Grid.toRows)
def box17503_1_gram750_right : Option (Grid 11) := box17503_1_gram750_rightRows.map Grid.ofRows
theorem box17503_1_gram750_right_eq : splitChild? row17503Orientation.signs box17503_1_gram750_run0 0 0 8 10 (-39569293513950) true = box17503_1_gram750_right := by decide +kernel

theorem box17503_1_gram751_run : box17503_1_gram750_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram750_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram750_left

def box17503_1_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram750_left 0 0 1 8 (144961716234878) false).map Grid.toRows)
def box17503_1_gram751_left : Option (Grid 11) := box17503_1_gram751_leftRows.map Grid.ofRows
theorem box17503_1_gram751_left_eq : splitChild? row17503Orientation.signs box17503_1_gram750_left 0 0 1 8 (144961716234878) false = box17503_1_gram751_left := by decide +kernel

def box17503_1_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram750_left 0 0 1 8 (144961716234878) true).map Grid.toRows)
def box17503_1_gram751_right : Option (Grid 11) := box17503_1_gram751_rightRows.map Grid.ofRows
theorem box17503_1_gram751_right_eq : splitChild? row17503Orientation.signs box17503_1_gram750_left 0 0 1 8 (144961716234878) true = box17503_1_gram751_right := by decide +kernel

theorem box17503_1_gram752_run : box17503_1_gram751_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram751_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram751_left

def box17503_1_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram751_left 0 0 1 10 (169159435637610) false).map Grid.toRows)
def box17503_1_gram752_left : Option (Grid 11) := box17503_1_gram752_leftRows.map Grid.ofRows
theorem box17503_1_gram752_left_eq : splitChild? row17503Orientation.signs box17503_1_gram751_left 0 0 1 10 (169159435637610) false = box17503_1_gram752_left := by decide +kernel

def box17503_1_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram751_left 0 0 1 10 (169159435637610) true).map Grid.toRows)
def box17503_1_gram752_right : Option (Grid 11) := box17503_1_gram752_rightRows.map Grid.ofRows
theorem box17503_1_gram752_right_eq : splitChild? row17503Orientation.signs box17503_1_gram751_left 0 0 1 10 (169159435637610) true = box17503_1_gram752_right := by decide +kernel

def box17503_1_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram751_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_1_gram819_run0 : Option (Grid 11) := box17503_1_gram819_run0Rows.map Grid.ofRows
theorem box17503_1_gram819_run0_eq : (box17503_1_gram751_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_1_gram819_run0 := by decide +kernel

theorem box17503_1_gram819_run : box17503_1_gram751_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_1_gram819_run0 :=
  box17503_1_gram819_run0_eq

def box17503_1_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram819_run0 0 0 1 10 (169159435637610) false).map Grid.toRows)
def box17503_1_gram819_left : Option (Grid 11) := box17503_1_gram819_leftRows.map Grid.ofRows
theorem box17503_1_gram819_left_eq : splitChild? row17503Orientation.signs box17503_1_gram819_run0 0 0 1 10 (169159435637610) false = box17503_1_gram819_left := by decide +kernel

def box17503_1_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram819_run0 0 0 1 10 (169159435637610) true).map Grid.toRows)
def box17503_1_gram819_right : Option (Grid 11) := box17503_1_gram819_rightRows.map Grid.ofRows
theorem box17503_1_gram819_right_eq : splitChild? row17503Orientation.signs box17503_1_gram819_run0 0 0 1 10 (169159435637610) true = box17503_1_gram819_right := by decide +kernel

theorem box17503_1_gram860_run : box17503_1_gram750_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram750_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram750_right

def box17503_1_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram750_right 0 0 1 8 (144961716234878) false).map Grid.toRows)
def box17503_1_gram860_left : Option (Grid 11) := box17503_1_gram860_leftRows.map Grid.ofRows
theorem box17503_1_gram860_left_eq : splitChild? row17503Orientation.signs box17503_1_gram750_right 0 0 1 8 (144961716234878) false = box17503_1_gram860_left := by decide +kernel

def box17503_1_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram750_right 0 0 1 8 (144961716234878) true).map Grid.toRows)
def box17503_1_gram860_right : Option (Grid 11) := box17503_1_gram860_rightRows.map Grid.ofRows
theorem box17503_1_gram860_right_eq : splitChild? row17503Orientation.signs box17503_1_gram750_right 0 0 1 8 (144961716234878) true = box17503_1_gram860_right := by decide +kernel

theorem box17503_1_gram894_run : box17503_1_gram860_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram860_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram860_right

def box17503_1_gram894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram860_right 0 0 1 10 (169159435637610) false).map Grid.toRows)
def box17503_1_gram894_left : Option (Grid 11) := box17503_1_gram894_leftRows.map Grid.ofRows
theorem box17503_1_gram894_left_eq : splitChild? row17503Orientation.signs box17503_1_gram860_right 0 0 1 10 (169159435637610) false = box17503_1_gram894_left := by decide +kernel

def box17503_1_gram894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram860_right 0 0 1 10 (169159435637610) true).map Grid.toRows)
def box17503_1_gram894_right : Option (Grid 11) := box17503_1_gram894_rightRows.map Grid.ofRows
theorem box17503_1_gram894_right_eq : splitChild? row17503Orientation.signs box17503_1_gram860_right 0 0 1 10 (169159435637610) true = box17503_1_gram894_right := by decide +kernel

def box17503_1_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram894_left.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
def box17503_1_gram895_run0 : Option (Grid 11) := box17503_1_gram895_run0Rows.map Grid.ofRows
theorem box17503_1_gram895_run0_eq : (box17503_1_gram894_left.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_1_gram895_run0 := by decide +kernel

theorem box17503_1_gram895_run : box17503_1_gram894_left.bind (run row17503Orientation.signs 1 0x91a4) = box17503_1_gram895_run0 :=
  box17503_1_gram895_run0_eq

def box17503_1_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram895_run0 0 0 8 10 (-13651265089218) false).map Grid.toRows)
def box17503_1_gram895_left : Option (Grid 11) := box17503_1_gram895_leftRows.map Grid.ofRows
theorem box17503_1_gram895_left_eq : splitChild? row17503Orientation.signs box17503_1_gram895_run0 0 0 8 10 (-13651265089218) false = box17503_1_gram895_left := by decide +kernel

def box17503_1_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram895_run0 0 0 8 10 (-13651265089218) true).map Grid.toRows)
def box17503_1_gram895_right : Option (Grid 11) := box17503_1_gram895_rightRows.map Grid.ofRows
theorem box17503_1_gram895_right_eq : splitChild? row17503Orientation.signs box17503_1_gram895_run0 0 0 8 10 (-13651265089218) true = box17503_1_gram895_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
