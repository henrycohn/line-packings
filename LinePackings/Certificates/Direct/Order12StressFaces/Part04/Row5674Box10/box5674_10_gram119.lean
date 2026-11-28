module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.Bounds

/-! # Gram checks for row 5674 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_10_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram71_right.bind (run row5674Orientation.signs 8 0x53203210603221303210213032105062603293212130321021303296))).map Grid.toRows)
private def box5674_10_gram119_run0 : Option (Grid 12) := box5674_10_gram119_run0Rows.map Grid.ofRows
private theorem box5674_10_gram119_run0_eq : (box5674_10_gram71_right.bind (run row5674Orientation.signs 8 0x53203210603221303210213032105062603293212130321021303296)) = box5674_10_gram119_run0 := by decide +kernel

private def box5674_10_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram119_run0.bind (run row5674Orientation.signs 6 0x532032106032213032102130))).map Grid.toRows)
private def box5674_10_gram119_run8 : Option (Grid 12) := box5674_10_gram119_run8Rows.map Grid.ofRows
private theorem box5674_10_gram119_run8_eq : (box5674_10_gram119_run0.bind (run row5674Orientation.signs 6 0x532032106032213032102130)) = box5674_10_gram119_run8 := by decide +kernel

private theorem box5674_10_gram119_run : box5674_10_gram71_right.bind (run row5674Orientation.signs 14 0x53203210603221303210213032105062603293212130321021303296) = box5674_10_gram119_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x53203210603221303210213032105062603293212130321021303296 box5674_10_gram119_run0_eq (box5674_10_gram119_run8_eq)

private def box5674_10_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram119_run8 0 0 7 9 (-70267208676881) false).map Grid.toRows)
private def box5674_10_gram119_left : Option (Grid 12) := box5674_10_gram119_leftRows.map Grid.ofRows
private theorem box5674_10_gram119_left_eq : splitChild? row5674Orientation.signs box5674_10_gram119_run8 0 0 7 9 (-70267208676881) false = box5674_10_gram119_left := by decide +kernel

private def box5674_10_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram119_run8 0 0 7 9 (-70267208676881) true).map Grid.toRows)
private def box5674_10_gram119_right : Option (Grid 12) := box5674_10_gram119_rightRows.map Grid.ofRows
private theorem box5674_10_gram119_right_eq : splitChild? row5674Orientation.signs box5674_10_gram119_run8 0 0 7 9 (-70267208676881) true = box5674_10_gram119_right := by decide +kernel

private theorem box5674_10_gram120_run : box5674_10_gram119_left.bind (run row5674Orientation.signs 0 0x0) = box5674_10_gram119_left :=
  run_from_zero row5674Orientation.signs 0 box5674_10_gram119_left

private def box5674_10_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram119_left 0 0 1 9 (70981238046636) false).map Grid.toRows)
private def box5674_10_gram120_left : Option (Grid 12) := box5674_10_gram120_leftRows.map Grid.ofRows
private theorem box5674_10_gram120_left_eq : splitChild? row5674Orientation.signs box5674_10_gram119_left 0 0 1 9 (70981238046636) false = box5674_10_gram120_left := by decide +kernel

private def box5674_10_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram119_left 0 0 1 9 (70981238046636) true).map Grid.toRows)
private def box5674_10_gram120_right : Option (Grid 12) := box5674_10_gram120_rightRows.map Grid.ofRows
private theorem box5674_10_gram120_right_eq : splitChild? row5674Orientation.signs box5674_10_gram119_left 0 0 1 9 (70981238046636) true = box5674_10_gram120_right := by decide +kernel

private def box5674_10_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram120_left.bind (run row5674Orientation.signs 8 0xa2b3ba937590a39795b6b39672939063b9329321b29391329321))).map Grid.toRows)
private def box5674_10_gram121_run0 : Option (Grid 12) := box5674_10_gram121_run0Rows.map Grid.ofRows
private theorem box5674_10_gram121_run0_eq : (box5674_10_gram120_left.bind (run row5674Orientation.signs 8 0xa2b3ba937590a39795b6b39672939063b9329321b29391329321)) = box5674_10_gram121_run0 := by decide +kernel

private def box5674_10_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram121_run0.bind (run row5674Orientation.signs 5 0xa2b3ba937590a39795b6))).map Grid.toRows)
private def box5674_10_gram121_run8 : Option (Grid 12) := box5674_10_gram121_run8Rows.map Grid.ofRows
private theorem box5674_10_gram121_run8_eq : (box5674_10_gram121_run0.bind (run row5674Orientation.signs 5 0xa2b3ba937590a39795b6)) = box5674_10_gram121_run8 := by decide +kernel

private theorem box5674_10_gram121_run : box5674_10_gram120_left.bind (run row5674Orientation.signs 13 0xa2b3ba937590a39795b6b39672939063b9329321b29391329321) = box5674_10_gram121_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0xa2b3ba937590a39795b6b39672939063b9329321b29391329321 box5674_10_gram121_run0_eq (box5674_10_gram121_run8_eq)

private def box5674_10_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram121_run8 0 0 7 9 (-93197953583197) false).map Grid.toRows)
private def box5674_10_gram121_left : Option (Grid 12) := box5674_10_gram121_leftRows.map Grid.ofRows
private theorem box5674_10_gram121_left_eq : splitChild? row5674Orientation.signs box5674_10_gram121_run8 0 0 7 9 (-93197953583197) false = box5674_10_gram121_left := by decide +kernel

private def box5674_10_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram121_run8 0 0 7 9 (-93197953583197) true).map Grid.toRows)
private def box5674_10_gram121_right : Option (Grid 12) := box5674_10_gram121_rightRows.map Grid.ofRows
private theorem box5674_10_gram121_right_eq : splitChild? row5674Orientation.signs box5674_10_gram121_run8 0 0 7 9 (-93197953583197) true = box5674_10_gram121_right := by decide +kernel

private def box5674_10_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram121_left.bind (run row5674Orientation.signs 8 0x2193927393723210329772a5a29595b3a2b3ba93b293b93293217590213053a7329772a59072759072a5a29595b3a2b3ba9353a7a397))).map Grid.toRows)
private def box5674_10_gram122_run0 : Option (Grid 12) := box5674_10_gram122_run0Rows.map Grid.ofRows
private theorem box5674_10_gram122_run0_eq : (box5674_10_gram121_left.bind (run row5674Orientation.signs 8 0x2193927393723210329772a5a29595b3a2b3ba93b293b93293217590213053a7329772a59072759072a5a29595b3a2b3ba9353a7a397)) = box5674_10_gram122_run0 := by decide +kernel

private def box5674_10_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram122_run0.bind (run row5674Orientation.signs 8 0x2193927393723210329772a5a29595b3a2b3ba93b293b93293217590213053a7329772a59072))).map Grid.toRows)
private def box5674_10_gram122_run8 : Option (Grid 12) := box5674_10_gram122_run8Rows.map Grid.ofRows
private theorem box5674_10_gram122_run8_eq : (box5674_10_gram122_run0.bind (run row5674Orientation.signs 8 0x2193927393723210329772a5a29595b3a2b3ba93b293b93293217590213053a7329772a59072)) = box5674_10_gram122_run8 := by decide +kernel

private def box5674_10_gram122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram122_run8.bind (run row5674Orientation.signs 8 0x2193927393723210329772a5a29595b3a2b3ba93b293))).map Grid.toRows)
private def box5674_10_gram122_run16 : Option (Grid 12) := box5674_10_gram122_run16Rows.map Grid.ofRows
private theorem box5674_10_gram122_run16_eq : (box5674_10_gram122_run8.bind (run row5674Orientation.signs 8 0x2193927393723210329772a5a29595b3a2b3ba93b293)) = box5674_10_gram122_run16 := by decide +kernel

private def box5674_10_gram122_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram122_run16.bind (run row5674Orientation.signs 3 0x219392739372))).map Grid.toRows)
private def box5674_10_gram122_run24 : Option (Grid 12) := box5674_10_gram122_run24Rows.map Grid.ofRows
private theorem box5674_10_gram122_run24_eq : (box5674_10_gram122_run16.bind (run row5674Orientation.signs 3 0x219392739372)) = box5674_10_gram122_run24 := by decide +kernel

private theorem box5674_10_gram122_run : box5674_10_gram121_left.bind (run row5674Orientation.signs 27 0x2193927393723210329772a5a29595b3a2b3ba93b293b93293217590213053a7329772a59072759072a5a29595b3a2b3ba9353a7a397) = box5674_10_gram122_run24 :=
  run_from_eq row5674Orientation.signs 8 19 0x2193927393723210329772a5a29595b3a2b3ba93b293b93293217590213053a7329772a59072759072a5a29595b3a2b3ba9353a7a397 box5674_10_gram122_run0_eq (run_from_eq row5674Orientation.signs 8 11 0x2193927393723210329772a5a29595b3a2b3ba93b293b93293217590213053a7329772a59072 box5674_10_gram122_run8_eq (run_from_eq row5674Orientation.signs 8 3 0x2193927393723210329772a5a29595b3a2b3ba93b293 box5674_10_gram122_run16_eq (box5674_10_gram122_run24_eq)))

def box5674_10_gram122 : Tree 12 := .close 27 0x2193927393723210329772a5a29595b3a2b3ba93b293b93293217590213053a7329772a59072759072a5a29595b3a2b3ba9353a7a397
private theorem box5674_10_gram122_checked : box5674_10_gram122.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram121_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram122_run (by decide +kernel)

private def box5674_10_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram121_right.bind (run row5674Orientation.signs 8 0x973293212130329772a5a29595b3759353b25320a297509772a5a29595b3b2937293532053a7a39750977590))).map Grid.toRows)
private def box5674_10_gram123_run0 : Option (Grid 12) := box5674_10_gram123_run0Rows.map Grid.ofRows
private theorem box5674_10_gram123_run0_eq : (box5674_10_gram121_right.bind (run row5674Orientation.signs 8 0x973293212130329772a5a29595b3759353b25320a297509772a5a29595b3b2937293532053a7a39750977590)) = box5674_10_gram123_run0 := by decide +kernel

private def box5674_10_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram123_run0.bind (run row5674Orientation.signs 8 0x973293212130329772a5a29595b3759353b25320a297509772a5a295))).map Grid.toRows)
private def box5674_10_gram123_run8 : Option (Grid 12) := box5674_10_gram123_run8Rows.map Grid.ofRows
private theorem box5674_10_gram123_run8_eq : (box5674_10_gram123_run0.bind (run row5674Orientation.signs 8 0x973293212130329772a5a29595b3759353b25320a297509772a5a295)) = box5674_10_gram123_run8 := by decide +kernel

private def box5674_10_gram123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram123_run8.bind (run row5674Orientation.signs 6 0x973293212130329772a5a295))).map Grid.toRows)
private def box5674_10_gram123_run16 : Option (Grid 12) := box5674_10_gram123_run16Rows.map Grid.ofRows
private theorem box5674_10_gram123_run16_eq : (box5674_10_gram123_run8.bind (run row5674Orientation.signs 6 0x973293212130329772a5a295)) = box5674_10_gram123_run16 := by decide +kernel

private theorem box5674_10_gram123_run : box5674_10_gram121_right.bind (run row5674Orientation.signs 22 0x973293212130329772a5a29595b3759353b25320a297509772a5a29595b3b2937293532053a7a39750977590) = box5674_10_gram123_run16 :=
  run_from_eq row5674Orientation.signs 8 14 0x973293212130329772a5a29595b3759353b25320a297509772a5a29595b3b2937293532053a7a39750977590 box5674_10_gram123_run0_eq (run_from_eq row5674Orientation.signs 8 6 0x973293212130329772a5a29595b3759353b25320a297509772a5a295 box5674_10_gram123_run8_eq (box5674_10_gram123_run16_eq))

def box5674_10_gram123 : Tree 12 := .close 22 0x973293212130329772a5a29595b3759353b25320a297509772a5a29595b3b2937293532053a7a39750977590
private theorem box5674_10_gram123_checked : box5674_10_gram123.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram121_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram123_run (by decide +kernel)

def box5674_10_gram121 : Tree 12 := .split 13 0xa2b3ba937590a39795b6b39672939063b9329321b29391329321 7 9 (-93197953583197) box5674_10_gram122 box5674_10_gram123
private theorem box5674_10_gram121_checked : box5674_10_gram121.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram120_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram121_run box5674_10_gram121_left_eq box5674_10_gram121_right_eq box5674_10_gram122_checked box5674_10_gram123_checked

private def box5674_10_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram120_right.bind (run row5674Orientation.signs 1 0xa194))).map Grid.toRows)
private def box5674_10_gram124_run0 : Option (Grid 12) := box5674_10_gram124_run0Rows.map Grid.ofRows
private theorem box5674_10_gram124_run0_eq : (box5674_10_gram120_right.bind (run row5674Orientation.signs 1 0xa194)) = box5674_10_gram124_run0 := by decide +kernel

private theorem box5674_10_gram124_run : box5674_10_gram120_right.bind (run row5674Orientation.signs 1 0xa194) = box5674_10_gram124_run0 :=
  box5674_10_gram124_run0_eq

private def box5674_10_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram124_run0 0 0 3 9 (-96819333192554) false).map Grid.toRows)
private def box5674_10_gram124_left : Option (Grid 12) := box5674_10_gram124_leftRows.map Grid.ofRows
private theorem box5674_10_gram124_left_eq : splitChild? row5674Orientation.signs box5674_10_gram124_run0 0 0 3 9 (-96819333192554) false = box5674_10_gram124_left := by decide +kernel

private def box5674_10_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram124_run0 0 0 3 9 (-96819333192554) true).map Grid.toRows)
private def box5674_10_gram124_right : Option (Grid 12) := box5674_10_gram124_rightRows.map Grid.ofRows
private theorem box5674_10_gram124_right_eq : splitChild? row5674Orientation.signs box5674_10_gram124_run0 0 0 3 9 (-96819333192554) true = box5674_10_gram124_right := by decide +kernel

private def box5674_10_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram124_left.bind (run row5674Orientation.signs 8 0x4290b43095b6b396a295a2b3ba93b162b062b9324091a39795b6b396b2939063b9324391))).map Grid.toRows)
private def box5674_10_gram125_run0 : Option (Grid 12) := box5674_10_gram125_run0Rows.map Grid.ofRows
private theorem box5674_10_gram125_run0_eq : (box5674_10_gram124_left.bind (run row5674Orientation.signs 8 0x4290b43095b6b396a295a2b3ba93b162b062b9324091a39795b6b396b2939063b9324391)) = box5674_10_gram125_run0 := by decide +kernel

private def box5674_10_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram125_run0.bind (run row5674Orientation.signs 8 0x4290b43095b6b396a295a2b3ba93b162b062b932))).map Grid.toRows)
private def box5674_10_gram125_run8 : Option (Grid 12) := box5674_10_gram125_run8Rows.map Grid.ofRows
private theorem box5674_10_gram125_run8_eq : (box5674_10_gram125_run0.bind (run row5674Orientation.signs 8 0x4290b43095b6b396a295a2b3ba93b162b062b932)) = box5674_10_gram125_run8 := by decide +kernel

private def box5674_10_gram125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram125_run8.bind (run row5674Orientation.signs 2 0x4290b430))).map Grid.toRows)
private def box5674_10_gram125_run16 : Option (Grid 12) := box5674_10_gram125_run16Rows.map Grid.ofRows
private theorem box5674_10_gram125_run16_eq : (box5674_10_gram125_run8.bind (run row5674Orientation.signs 2 0x4290b430)) = box5674_10_gram125_run16 := by decide +kernel

private theorem box5674_10_gram125_run : box5674_10_gram124_left.bind (run row5674Orientation.signs 18 0x4290b43095b6b396a295a2b3ba93b162b062b9324091a39795b6b396b2939063b9324391) = box5674_10_gram125_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x4290b43095b6b396a295a2b3ba93b162b062b9324091a39795b6b396b2939063b9324391 box5674_10_gram125_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x4290b43095b6b396a295a2b3ba93b162b062b932 box5674_10_gram125_run8_eq (box5674_10_gram125_run16_eq))

private def box5674_10_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram125_run16 0 0 7 9 (-93197953583197) false).map Grid.toRows)
private def box5674_10_gram125_left : Option (Grid 12) := box5674_10_gram125_leftRows.map Grid.ofRows
private theorem box5674_10_gram125_left_eq : splitChild? row5674Orientation.signs box5674_10_gram125_run16 0 0 7 9 (-93197953583197) false = box5674_10_gram125_left := by decide +kernel

private def box5674_10_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram125_run16 0 0 7 9 (-93197953583197) true).map Grid.toRows)
private def box5674_10_gram125_right : Option (Grid 12) := box5674_10_gram125_rightRows.map Grid.ofRows
private theorem box5674_10_gram125_right_eq : splitChild? row5674Orientation.signs box5674_10_gram125_run16 0 0 7 9 (-93197953583197) true = box5674_10_gram125_right := by decide +kernel

private def box5674_10_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram125_left.bind (run row5674Orientation.signs 6 0xb194b470a397b79676937490))).map Grid.toRows)
private def box5674_10_gram126_run0 : Option (Grid 12) := box5674_10_gram126_run0Rows.map Grid.ofRows
private theorem box5674_10_gram126_run0_eq : (box5674_10_gram125_left.bind (run row5674Orientation.signs 6 0xb194b470a397b79676937490)) = box5674_10_gram126_run0 := by decide +kernel

private theorem box5674_10_gram126_run : box5674_10_gram125_left.bind (run row5674Orientation.signs 6 0xb194b470a397b79676937490) = box5674_10_gram126_run0 :=
  box5674_10_gram126_run0_eq

private def box5674_10_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram126_run0 0 0 1 9 (89402955621643) false).map Grid.toRows)
private def box5674_10_gram126_left : Option (Grid 12) := box5674_10_gram126_leftRows.map Grid.ofRows
private theorem box5674_10_gram126_left_eq : splitChild? row5674Orientation.signs box5674_10_gram126_run0 0 0 1 9 (89402955621643) false = box5674_10_gram126_left := by decide +kernel

private def box5674_10_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram126_run0 0 0 1 9 (89402955621643) true).map Grid.toRows)
private def box5674_10_gram126_right : Option (Grid 12) := box5674_10_gram126_rightRows.map Grid.ofRows
private theorem box5674_10_gram126_right_eq : splitChild? row5674Orientation.signs box5674_10_gram126_run0 0 0 1 9 (89402955621643) true = box5674_10_gram126_right := by decide +kernel

private def box5674_10_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram126_left.bind (run row5674Orientation.signs 2 0x53a77590))).map Grid.toRows)
private def box5674_10_gram127_run0 : Option (Grid 12) := box5674_10_gram127_run0Rows.map Grid.ofRows
private theorem box5674_10_gram127_run0_eq : (box5674_10_gram126_left.bind (run row5674Orientation.signs 2 0x53a77590)) = box5674_10_gram127_run0 := by decide +kernel

private theorem box5674_10_gram127_run : box5674_10_gram126_left.bind (run row5674Orientation.signs 2 0x53a77590) = box5674_10_gram127_run0 :=
  box5674_10_gram127_run0_eq

private def box5674_10_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram127_run0 0 0 3 9 (-112876942161599) false).map Grid.toRows)
private def box5674_10_gram127_left : Option (Grid 12) := box5674_10_gram127_leftRows.map Grid.ofRows
private theorem box5674_10_gram127_left_eq : splitChild? row5674Orientation.signs box5674_10_gram127_run0 0 0 3 9 (-112876942161599) false = box5674_10_gram127_left := by decide +kernel

private def box5674_10_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram127_run0 0 0 3 9 (-112876942161599) true).map Grid.toRows)
private def box5674_10_gram127_right : Option (Grid 12) := box5674_10_gram127_rightRows.map Grid.ofRows
private theorem box5674_10_gram127_right_eq : splitChild? row5674Orientation.signs box5674_10_gram127_run0 0 0 3 9 (-112876942161599) true = box5674_10_gram127_right := by decide +kernel

private def box5674_10_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram127_left.bind (run row5674Orientation.signs 8 0x72a5a2b3ba327590b39695b3a2b3ba9372939063))).map Grid.toRows)
private def box5674_10_gram128_run0 : Option (Grid 12) := box5674_10_gram128_run0Rows.map Grid.ofRows
private theorem box5674_10_gram128_run0_eq : (box5674_10_gram127_left.bind (run row5674Orientation.signs 8 0x72a5a2b3ba327590b39695b3a2b3ba9372939063)) = box5674_10_gram128_run0 := by decide +kernel

private def box5674_10_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram128_run0.bind (run row5674Orientation.signs 2 0x72a5a2b3))).map Grid.toRows)
private def box5674_10_gram128_run8 : Option (Grid 12) := box5674_10_gram128_run8Rows.map Grid.ofRows
private theorem box5674_10_gram128_run8_eq : (box5674_10_gram128_run0.bind (run row5674Orientation.signs 2 0x72a5a2b3)) = box5674_10_gram128_run8 := by decide +kernel

private theorem box5674_10_gram128_run : box5674_10_gram127_left.bind (run row5674Orientation.signs 10 0x72a5a2b3ba327590b39695b3a2b3ba9372939063) = box5674_10_gram128_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0x72a5a2b3ba327590b39695b3a2b3ba9372939063 box5674_10_gram128_run0_eq (box5674_10_gram128_run8_eq)

def box5674_10_gram128 : Tree 12 := .close 10 0x72a5a2b3ba327590b39695b3a2b3ba9372939063
private theorem box5674_10_gram128_checked : box5674_10_gram128.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram127_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram128_run (by decide +kernel)

private def box5674_10_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram127_right.bind (run row5674Orientation.signs 8 0xa1b2b162ba32a132b2612130a3973296a295b194a2b3ba93b2939263b932))).map Grid.toRows)
private def box5674_10_gram129_run0 : Option (Grid 12) := box5674_10_gram129_run0Rows.map Grid.ofRows
private theorem box5674_10_gram129_run0_eq : (box5674_10_gram127_right.bind (run row5674Orientation.signs 8 0xa1b2b162ba32a132b2612130a3973296a295b194a2b3ba93b2939263b932)) = box5674_10_gram129_run0 := by decide +kernel

private def box5674_10_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram129_run0.bind (run row5674Orientation.signs 7 0xa1b2b162ba32a132b2612130a397))).map Grid.toRows)
private def box5674_10_gram129_run8 : Option (Grid 12) := box5674_10_gram129_run8Rows.map Grid.ofRows
private theorem box5674_10_gram129_run8_eq : (box5674_10_gram129_run0.bind (run row5674Orientation.signs 7 0xa1b2b162ba32a132b2612130a397)) = box5674_10_gram129_run8 := by decide +kernel

private theorem box5674_10_gram129_run : box5674_10_gram127_right.bind (run row5674Orientation.signs 15 0xa1b2b162ba32a132b2612130a3973296a295b194a2b3ba93b2939263b932) = box5674_10_gram129_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0xa1b2b162ba32a132b2612130a3973296a295b194a2b3ba93b2939263b932 box5674_10_gram129_run0_eq (box5674_10_gram129_run8_eq)

def box5674_10_gram129 : Tree 12 := .close 15 0xa1b2b162ba32a132b2612130a3973296a295b194a2b3ba93b2939263b932
private theorem box5674_10_gram129_checked : box5674_10_gram129.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram127_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram129_run (by decide +kernel)

def box5674_10_gram127 : Tree 12 := .split 2 0x53a77590 3 9 (-112876942161599) box5674_10_gram128 box5674_10_gram129
private theorem box5674_10_gram127_checked : box5674_10_gram127.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram126_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram127_run box5674_10_gram127_left_eq box5674_10_gram127_right_eq box5674_10_gram128_checked box5674_10_gram129_checked

private def box5674_10_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram126_right.bind (run row5674Orientation.signs 8 0xb194b162b261b941b496b1946492b932b29142919261))).map Grid.toRows)
private def box5674_10_gram130_run0 : Option (Grid 12) := box5674_10_gram130_run0Rows.map Grid.ofRows
private theorem box5674_10_gram130_run0_eq : (box5674_10_gram126_right.bind (run row5674Orientation.signs 8 0xb194b162b261b941b496b1946492b932b29142919261)) = box5674_10_gram130_run0 := by decide +kernel

private def box5674_10_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram130_run0.bind (run row5674Orientation.signs 3 0xb194b162b261))).map Grid.toRows)
private def box5674_10_gram130_run8 : Option (Grid 12) := box5674_10_gram130_run8Rows.map Grid.ofRows
private theorem box5674_10_gram130_run8_eq : (box5674_10_gram130_run0.bind (run row5674Orientation.signs 3 0xb194b162b261)) = box5674_10_gram130_run8 := by decide +kernel

private theorem box5674_10_gram130_run : box5674_10_gram126_right.bind (run row5674Orientation.signs 11 0xb194b162b261b941b496b1946492b932b29142919261) = box5674_10_gram130_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0xb194b162b261b941b496b1946492b932b29142919261 box5674_10_gram130_run0_eq (box5674_10_gram130_run8_eq)

def box5674_10_gram130 : Tree 12 := .close 11 0xb194b162b261b941b496b1946492b932b29142919261
private theorem box5674_10_gram130_checked : box5674_10_gram130.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram126_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram130_run (by decide +kernel)

def box5674_10_gram126 : Tree 12 := .split 6 0xb194b470a397b79676937490 1 9 (89402955621643) box5674_10_gram127 box5674_10_gram130
private theorem box5674_10_gram126_checked : box5674_10_gram126.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram125_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram126_run box5674_10_gram126_left_eq box5674_10_gram126_right_eq box5674_10_gram127_checked box5674_10_gram130_checked

private def box5674_10_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram125_right.bind (run row5674Orientation.signs 8 0x97323210329772a575902130a297329772a5a29595b390727590532053a7a297509772a595b3907275905320a297509772a5a29595b353a7a397a29772a572937590))).map Grid.toRows)
private def box5674_10_gram131_run0 : Option (Grid 12) := box5674_10_gram131_run0Rows.map Grid.ofRows
private theorem box5674_10_gram131_run0_eq : (box5674_10_gram125_right.bind (run row5674Orientation.signs 8 0x97323210329772a575902130a297329772a5a29595b390727590532053a7a297509772a595b3907275905320a297509772a5a29595b353a7a397a29772a572937590)) = box5674_10_gram131_run0 := by decide +kernel

private def box5674_10_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram131_run0.bind (run row5674Orientation.signs 8 0x97323210329772a575902130a297329772a5a29595b390727590532053a7a297509772a595b3907275905320a297509772a5))).map Grid.toRows)
private def box5674_10_gram131_run8 : Option (Grid 12) := box5674_10_gram131_run8Rows.map Grid.ofRows
private theorem box5674_10_gram131_run8_eq : (box5674_10_gram131_run0.bind (run row5674Orientation.signs 8 0x97323210329772a575902130a297329772a5a29595b390727590532053a7a297509772a595b3907275905320a297509772a5)) = box5674_10_gram131_run8 := by decide +kernel

private def box5674_10_gram131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram131_run8.bind (run row5674Orientation.signs 8 0x97323210329772a575902130a297329772a5a29595b390727590532053a7a2975097))).map Grid.toRows)
private def box5674_10_gram131_run16 : Option (Grid 12) := box5674_10_gram131_run16Rows.map Grid.ofRows
private theorem box5674_10_gram131_run16_eq : (box5674_10_gram131_run8.bind (run row5674Orientation.signs 8 0x97323210329772a575902130a297329772a5a29595b390727590532053a7a2975097)) = box5674_10_gram131_run16 := by decide +kernel

private def box5674_10_gram131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram131_run16.bind (run row5674Orientation.signs 8 0x97323210329772a575902130a297329772a5))).map Grid.toRows)
private def box5674_10_gram131_run24 : Option (Grid 12) := box5674_10_gram131_run24Rows.map Grid.ofRows
private theorem box5674_10_gram131_run24_eq : (box5674_10_gram131_run16.bind (run row5674Orientation.signs 8 0x97323210329772a575902130a297329772a5)) = box5674_10_gram131_run24 := by decide +kernel

private def box5674_10_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram131_run24.bind (run row5674Orientation.signs 1 0x9732))).map Grid.toRows)
private def box5674_10_gram131_run32 : Option (Grid 12) := box5674_10_gram131_run32Rows.map Grid.ofRows
private theorem box5674_10_gram131_run32_eq : (box5674_10_gram131_run24.bind (run row5674Orientation.signs 1 0x9732)) = box5674_10_gram131_run32 := by decide +kernel

private theorem box5674_10_gram131_run : box5674_10_gram125_right.bind (run row5674Orientation.signs 33 0x97323210329772a575902130a297329772a5a29595b390727590532053a7a297509772a595b3907275905320a297509772a5a29595b353a7a397a29772a572937590) = box5674_10_gram131_run32 :=
  run_from_eq row5674Orientation.signs 8 25 0x97323210329772a575902130a297329772a5a29595b390727590532053a7a297509772a595b3907275905320a297509772a5a29595b353a7a397a29772a572937590 box5674_10_gram131_run0_eq (run_from_eq row5674Orientation.signs 8 17 0x97323210329772a575902130a297329772a5a29595b390727590532053a7a297509772a595b3907275905320a297509772a5 box5674_10_gram131_run8_eq (run_from_eq row5674Orientation.signs 8 9 0x97323210329772a575902130a297329772a5a29595b390727590532053a7a2975097 box5674_10_gram131_run16_eq (run_from_eq row5674Orientation.signs 8 1 0x97323210329772a575902130a297329772a5 box5674_10_gram131_run24_eq (box5674_10_gram131_run32_eq))))

def box5674_10_gram131 : Tree 12 := .close 33 0x97323210329772a575902130a297329772a5a29595b390727590532053a7a297509772a595b3907275905320a297509772a5a29595b353a7a397a29772a572937590
private theorem box5674_10_gram131_checked : box5674_10_gram131.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram125_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram131_run (by decide +kernel)

def box5674_10_gram125 : Tree 12 := .split 18 0x4290b43095b6b396a295a2b3ba93b162b062b9324091a39795b6b396b2939063b9324391 7 9 (-93197953583197) box5674_10_gram126 box5674_10_gram131
private theorem box5674_10_gram125_checked : box5674_10_gram125.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram124_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram125_run box5674_10_gram125_left_eq box5674_10_gram125_right_eq box5674_10_gram126_checked box5674_10_gram131_checked

private def box5674_10_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram124_right.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b37593b2937293926353b29321213095baa39753963296ba93b293b932))).map Grid.toRows)
private def box5674_10_gram132_run0 : Option (Grid 12) := box5674_10_gram132_run0Rows.map Grid.ofRows
private theorem box5674_10_gram132_run0_eq : (box5674_10_gram124_right.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b37593b2937293926353b29321213095baa39753963296ba93b293b932)) = box5674_10_gram132_run0 := by decide +kernel

private def box5674_10_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram132_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b37593b2937293926353b29321))).map Grid.toRows)
private def box5674_10_gram132_run8 : Option (Grid 12) := box5674_10_gram132_run8Rows.map Grid.ofRows
private theorem box5674_10_gram132_run8_eq : (box5674_10_gram132_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b37593b2937293926353b29321)) = box5674_10_gram132_run8 := by decide +kernel

private def box5674_10_gram132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram132_run8.bind (run row5674Orientation.signs 2 0x72a5a295))).map Grid.toRows)
private def box5674_10_gram132_run16 : Option (Grid 12) := box5674_10_gram132_run16Rows.map Grid.ofRows
private theorem box5674_10_gram132_run16_eq : (box5674_10_gram132_run8.bind (run row5674Orientation.signs 2 0x72a5a295)) = box5674_10_gram132_run16 := by decide +kernel

private theorem box5674_10_gram132_run : box5674_10_gram124_right.bind (run row5674Orientation.signs 18 0x72a5a29595b3a2b37593b2937293926353b29321213095baa39753963296ba93b293b932) = box5674_10_gram132_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x72a5a29595b3a2b37593b2937293926353b29321213095baa39753963296ba93b293b932 box5674_10_gram132_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x72a5a29595b3a2b37593b2937293926353b29321 box5674_10_gram132_run8_eq (box5674_10_gram132_run16_eq))

def box5674_10_gram132 : Tree 12 := .close 18 0x72a5a29595b3a2b37593b2937293926353b29321213095baa39753963296ba93b293b932
private theorem box5674_10_gram132_checked : box5674_10_gram132.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram124_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram132_run (by decide +kernel)

def box5674_10_gram124 : Tree 12 := .split 1 0xa194 3 9 (-96819333192554) box5674_10_gram125 box5674_10_gram132
private theorem box5674_10_gram124_checked : box5674_10_gram124.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram120_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram124_run box5674_10_gram124_left_eq box5674_10_gram124_right_eq box5674_10_gram125_checked box5674_10_gram132_checked

def box5674_10_gram120 : Tree 12 := .split 0 0x0 1 9 (70981238046636) box5674_10_gram121 box5674_10_gram124
private theorem box5674_10_gram120_checked : box5674_10_gram120.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram119_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram120_run box5674_10_gram120_left_eq box5674_10_gram120_right_eq box5674_10_gram121_checked box5674_10_gram124_checked

private theorem box5674_10_gram133_run : box5674_10_gram119_right.bind (run row5674Orientation.signs 0 0x0) = box5674_10_gram119_right :=
  run_from_zero row5674Orientation.signs 0 box5674_10_gram119_right

private def box5674_10_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram119_right 0 0 1 9 (70981238046636) false).map Grid.toRows)
private def box5674_10_gram133_left : Option (Grid 12) := box5674_10_gram133_leftRows.map Grid.ofRows
private theorem box5674_10_gram133_left_eq : splitChild? row5674Orientation.signs box5674_10_gram119_right 0 0 1 9 (70981238046636) false = box5674_10_gram133_left := by decide +kernel

private def box5674_10_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram119_right 0 0 1 9 (70981238046636) true).map Grid.toRows)
private def box5674_10_gram133_right : Option (Grid 12) := box5674_10_gram133_rightRows.map Grid.ofRows
private theorem box5674_10_gram133_right_eq : splitChild? row5674Orientation.signs box5674_10_gram119_right 0 0 1 9 (70981238046636) true = box5674_10_gram133_right := by decide +kernel

private def box5674_10_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram133_left.bind (run row5674Orientation.signs 8 0x506265a77590506265a77590506265a77590506265a7759095b6b396b93276919321a69771967693b293906391329321))).map Grid.toRows)
private def box5674_10_gram134_run0 : Option (Grid 12) := box5674_10_gram134_run0Rows.map Grid.ofRows
private theorem box5674_10_gram134_run0_eq : (box5674_10_gram133_left.bind (run row5674Orientation.signs 8 0x506265a77590506265a77590506265a77590506265a7759095b6b396b93276919321a69771967693b293906391329321)) = box5674_10_gram134_run0 := by decide +kernel

private def box5674_10_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram134_run0.bind (run row5674Orientation.signs 8 0x506265a77590506265a77590506265a77590506265a7759095b6b396b9327691))).map Grid.toRows)
private def box5674_10_gram134_run8 : Option (Grid 12) := box5674_10_gram134_run8Rows.map Grid.ofRows
private theorem box5674_10_gram134_run8_eq : (box5674_10_gram134_run0.bind (run row5674Orientation.signs 8 0x506265a77590506265a77590506265a77590506265a7759095b6b396b9327691)) = box5674_10_gram134_run8 := by decide +kernel

private def box5674_10_gram134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram134_run8.bind (run row5674Orientation.signs 8 0x506265a77590506265a77590506265a7))).map Grid.toRows)
private def box5674_10_gram134_run16 : Option (Grid 12) := box5674_10_gram134_run16Rows.map Grid.ofRows
private theorem box5674_10_gram134_run16_eq : (box5674_10_gram134_run8.bind (run row5674Orientation.signs 8 0x506265a77590506265a77590506265a7)) = box5674_10_gram134_run16 := by decide +kernel

private theorem box5674_10_gram134_run : box5674_10_gram133_left.bind (run row5674Orientation.signs 24 0x506265a77590506265a77590506265a77590506265a7759095b6b396b93276919321a69771967693b293906391329321) = box5674_10_gram134_run16 :=
  run_from_eq row5674Orientation.signs 8 16 0x506265a77590506265a77590506265a77590506265a7759095b6b396b93276919321a69771967693b293906391329321 box5674_10_gram134_run0_eq (run_from_eq row5674Orientation.signs 8 8 0x506265a77590506265a77590506265a77590506265a7759095b6b396b9327691 box5674_10_gram134_run8_eq (box5674_10_gram134_run16_eq))

private def box5674_10_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram134_run16 0 0 7 9 (-47336463770566) false).map Grid.toRows)
private def box5674_10_gram134_left : Option (Grid 12) := box5674_10_gram134_leftRows.map Grid.ofRows
private theorem box5674_10_gram134_left_eq : splitChild? row5674Orientation.signs box5674_10_gram134_run16 0 0 7 9 (-47336463770566) false = box5674_10_gram134_left := by decide +kernel

private def box5674_10_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram134_run16 0 0 7 9 (-47336463770566) true).map Grid.toRows)
private def box5674_10_gram134_right : Option (Grid 12) := box5674_10_gram134_rightRows.map Grid.ofRows
private theorem box5674_10_gram134_right_eq : splitChild? row5674Orientation.signs box5674_10_gram134_run16 0 0 7 9 (-47336463770566) true = box5674_10_gram134_right := by decide +kernel

private def box5674_10_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram134_left.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a2914091703193217590532065a753a7509772a5a29595b3b293a173917353b2719290725062a2917590532065a753a7a697a3975097b39672a5a29595b37693a173917390635062b932a29193217590532065a753a7a697a3975097b396719695b37693b2937293a173917390635062b9329321532065a753a7a697a39750977196769391737590))).map Grid.toRows)
private def box5674_10_gram135_run0 : Option (Grid 12) := box5674_10_gram135_run0Rows.map Grid.ofRows
private theorem box5674_10_gram135_run0_eq : (box5674_10_gram134_left.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a2914091703193217590532065a753a7509772a5a29595b3b293a173917353b2719290725062a2917590532065a753a7a697a3975097b39672a5a29595b37693a173917390635062b932a29193217590532065a753a7a697a3975097b396719695b37693b2937293a173917390635062b9329321532065a753a7a697a39750977196769391737590)) = box5674_10_gram135_run0 := by decide +kernel

private def box5674_10_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram135_run0.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a2914091703193217590532065a753a7509772a5a29595b3b293a173917353b2719290725062a2917590532065a753a7a697a3975097b39672a5a29595b37693a173917390635062b932a29193217590532065a753a7a697a3975097b396719695b37693b2937293a173917390635062b9329321532065a7))).map Grid.toRows)
private def box5674_10_gram135_run8 : Option (Grid 12) := box5674_10_gram135_run8Rows.map Grid.ofRows
private theorem box5674_10_gram135_run8_eq : (box5674_10_gram135_run0.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a2914091703193217590532065a753a7509772a5a29595b3b293a173917353b2719290725062a2917590532065a753a7a697a3975097b39672a5a29595b37693a173917390635062b932a29193217590532065a753a7a697a3975097b396719695b37693b2937293a173917390635062b9329321532065a7)) = box5674_10_gram135_run8 := by decide +kernel

private def box5674_10_gram135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram135_run8.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a2914091703193217590532065a753a7509772a5a29595b3b293a173917353b2719290725062a2917590532065a753a7a697a3975097b39672a5a29595b37693a173917390635062b932a29193217590532065a753a7a697a3975097b396719695b37693b2937293))).map Grid.toRows)
private def box5674_10_gram135_run16 : Option (Grid 12) := box5674_10_gram135_run16Rows.map Grid.ofRows
private theorem box5674_10_gram135_run16_eq : (box5674_10_gram135_run8.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a2914091703193217590532065a753a7509772a5a29595b3b293a173917353b2719290725062a2917590532065a753a7a697a3975097b39672a5a29595b37693a173917390635062b932a29193217590532065a753a7a697a3975097b396719695b37693b2937293)) = box5674_10_gram135_run16 := by decide +kernel

private def box5674_10_gram135_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram135_run16.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a2914091703193217590532065a753a7509772a5a29595b3b293a173917353b2719290725062a2917590532065a753a7a697a3975097b39672a5a29595b37693a173917390635062b932a29193217590532065a753a7a697))).map Grid.toRows)
private def box5674_10_gram135_run24 : Option (Grid 12) := box5674_10_gram135_run24Rows.map Grid.ofRows
private theorem box5674_10_gram135_run24_eq : (box5674_10_gram135_run16.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a2914091703193217590532065a753a7509772a5a29595b3b293a173917353b2719290725062a2917590532065a753a7a697a3975097b39672a5a29595b37693a173917390635062b932a29193217590532065a753a7a697)) = box5674_10_gram135_run24 := by decide +kernel

private def box5674_10_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram135_run24.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a2914091703193217590532065a753a7509772a5a29595b3b293a173917353b2719290725062a2917590532065a753a7a697a3975097b39672a5a29595b37693a173917390635062))).map Grid.toRows)
private def box5674_10_gram135_run32 : Option (Grid 12) := box5674_10_gram135_run32Rows.map Grid.ofRows
private theorem box5674_10_gram135_run32_eq : (box5674_10_gram135_run24.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a2914091703193217590532065a753a7509772a5a29595b3b293a173917353b2719290725062a2917590532065a753a7a697a3975097b39672a5a29595b37693a173917390635062)) = box5674_10_gram135_run32 := by decide +kernel

private def box5674_10_gram135_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram135_run32.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a2914091703193217590532065a753a7509772a5a29595b3b293a173917353b2719290725062a2917590532065a753a7a697a3975097b396))).map Grid.toRows)
private def box5674_10_gram135_run40 : Option (Grid 12) := box5674_10_gram135_run40Rows.map Grid.ofRows
private theorem box5674_10_gram135_run40_eq : (box5674_10_gram135_run32.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a2914091703193217590532065a753a7509772a5a29595b3b293a173917353b2719290725062a2917590532065a753a7a697a3975097b396)) = box5674_10_gram135_run40 := by decide +kernel

private def box5674_10_gram135_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram135_run40.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a2914091703193217590532065a753a7509772a5a29595b3b293a173917353b2719290725062a291))).map Grid.toRows)
private def box5674_10_gram135_run48 : Option (Grid 12) := box5674_10_gram135_run48Rows.map Grid.ofRows
private theorem box5674_10_gram135_run48_eq : (box5674_10_gram135_run40.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a2914091703193217590532065a753a7509772a5a29595b3b293a173917353b2719290725062a291)) = box5674_10_gram135_run48 := by decide +kernel

private def box5674_10_gram135_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram135_run48.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a2914091703193217590532065a753a7509772a5a29595b3))).map Grid.toRows)
private def box5674_10_gram135_run56 : Option (Grid 12) := box5674_10_gram135_run56Rows.map Grid.ofRows
private theorem box5674_10_gram135_run56_eq : (box5674_10_gram135_run48.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a2914091703193217590532065a753a7509772a5a29595b3)) = box5674_10_gram135_run56 := by decide +kernel

private def box5674_10_gram135_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram135_run56.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a291409170319321))).map Grid.toRows)
private def box5674_10_gram135_run64 : Option (Grid 12) := box5674_10_gram135_run64Rows.map Grid.ofRows
private theorem box5674_10_gram135_run64_eq : (box5674_10_gram135_run56.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a291409170319321)) = box5674_10_gram135_run64 := by decide +kernel

private def box5674_10_gram135_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram135_run64.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063))).map Grid.toRows)
private def box5674_10_gram135_run72 : Option (Grid 12) := box5674_10_gram135_run72Rows.map Grid.ofRows
private theorem box5674_10_gram135_run72_eq : (box5674_10_gram135_run64.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063)) = box5674_10_gram135_run72 := by decide +kernel

private def box5674_10_gram135_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram135_run72.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7))).map Grid.toRows)
private def box5674_10_gram135_run80 : Option (Grid 12) := box5674_10_gram135_run80Rows.map Grid.ofRows
private theorem box5674_10_gram135_run80_eq : (box5674_10_gram135_run72.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7)) = box5674_10_gram135_run80 := by decide +kernel

private def box5674_10_gram135_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram135_run80.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b293729371939173))).map Grid.toRows)
private def box5674_10_gram135_run88 : Option (Grid 12) := box5674_10_gram135_run88Rows.map Grid.ofRows
private theorem box5674_10_gram135_run88_eq : (box5674_10_gram135_run80.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b293729371939173)) = box5674_10_gram135_run88 := by decide +kernel

private def box5674_10_gram135_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram135_run88.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197))).map Grid.toRows)
private def box5674_10_gram135_run96 : Option (Grid 12) := box5674_10_gram135_run96Rows.map Grid.ofRows
private theorem box5674_10_gram135_run96_eq : (box5674_10_gram135_run88.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197)) = box5674_10_gram135_run96 := by decide +kernel

private def box5674_10_gram135_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram135_run96.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a291429165219321))).map Grid.toRows)
private def box5674_10_gram135_run104 : Option (Grid 12) := box5674_10_gram135_run104Rows.map Grid.ofRows
private theorem box5674_10_gram135_run104_eq : (box5674_10_gram135_run96.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a291429165219321)) = box5674_10_gram135_run104 := by decide +kernel

private def box5674_10_gram135_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram135_run104.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b376937193917390637492))).map Grid.toRows)
private def box5674_10_gram135_run112 : Option (Grid 12) := box5674_10_gram135_run112Rows.map Grid.ofRows
private theorem box5674_10_gram135_run112_eq : (box5674_10_gram135_run104.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b376937193917390637492)) = box5674_10_gram135_run112 := by decide +kernel

private def box5674_10_gram135_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram135_run112.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5))).map Grid.toRows)
private def box5674_10_gram135_run120 : Option (Grid 12) := box5674_10_gram135_run120Rows.map Grid.ofRows
private theorem box5674_10_gram135_run120_eq : (box5674_10_gram135_run112.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5)) = box5674_10_gram135_run120 := by decide +kernel

private def box5674_10_gram135_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram135_run120.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321))).map Grid.toRows)
private def box5674_10_gram135_run128 : Option (Grid 12) := box5674_10_gram135_run128Rows.map Grid.ofRows
private theorem box5674_10_gram135_run128_eq : (box5674_10_gram135_run120.bind (run row5674Orientation.signs 8 0x30b1b031b396b184817474927192b052b932b432429143719321)) = box5674_10_gram135_run128 := by decide +kernel

private def box5674_10_gram135_run136Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram135_run128.bind (run row5674Orientation.signs 5 0x30b1b031b396b1848174))).map Grid.toRows)
private def box5674_10_gram135_run136 : Option (Grid 12) := box5674_10_gram135_run136Rows.map Grid.ofRows
private theorem box5674_10_gram135_run136_eq : (box5674_10_gram135_run128.bind (run row5674Orientation.signs 5 0x30b1b031b396b1848174)) = box5674_10_gram135_run136 := by decide +kernel

private theorem box5674_10_gram135_run : box5674_10_gram134_left.bind (run row5674Orientation.signs 141 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a2914091703193217590532065a753a7509772a5a29595b3b293a173917353b2719290725062a2917590532065a753a7a697a3975097b39672a5a29595b37693a173917390635062b932a29193217590532065a753a7a697a3975097b396719695b37693b2937293a173917390635062b9329321532065a753a7a697a39750977196769391737590) = box5674_10_gram135_run136 :=
  run_from_eq row5674Orientation.signs 8 133 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a2914091703193217590532065a753a7509772a5a29595b3b293a173917353b2719290725062a2917590532065a753a7a697a3975097b39672a5a29595b37693a173917390635062b932a29193217590532065a753a7a697a3975097b396719695b37693b2937293a173917390635062b9329321532065a753a7a697a39750977196769391737590 box5674_10_gram135_run0_eq (run_from_eq row5674Orientation.signs 8 125 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a2914091703193217590532065a753a7509772a5a29595b3b293a173917353b2719290725062a2917590532065a753a7a697a3975097b39672a5a29595b37693a173917390635062b932a29193217590532065a753a7a697a3975097b396719695b37693b2937293a173917390635062b9329321532065a7 box5674_10_gram135_run8_eq (run_from_eq row5674Orientation.signs 8 117 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a2914091703193217590532065a753a7509772a5a29595b3b293a173917353b2719290725062a2917590532065a753a7a697a3975097b39672a5a29595b37693a173917390635062b932a29193217590532065a753a7a697a3975097b396719695b37693b2937293 box5674_10_gram135_run16_eq (run_from_eq row5674Orientation.signs 8 109 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a2914091703193217590532065a753a7509772a5a29595b3b293a173917353b2719290725062a2917590532065a753a7a697a3975097b39672a5a29595b37693a173917390635062b932a29193217590532065a753a7a697 box5674_10_gram135_run24_eq (run_from_eq row5674Orientation.signs 8 101 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a2914091703193217590532065a753a7509772a5a29595b3b293a173917353b2719290725062a2917590532065a753a7a697a3975097b39672a5a29595b37693a173917390635062 box5674_10_gram135_run32_eq (run_from_eq row5674Orientation.signs 8 93 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a2914091703193217590532065a753a7509772a5a29595b3b293a173917353b2719290725062a2917590532065a753a7a697a3975097b396 box5674_10_gram135_run40_eq (run_from_eq row5674Orientation.signs 8 85 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a2914091703193217590532065a753a7509772a5a29595b3b293a173917353b2719290725062a291 box5674_10_gram135_run48_eq (run_from_eq row5674Orientation.signs 8 77 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a2914091703193217590532065a753a7509772a5a29595b3 box5674_10_gram135_run56_eq (run_from_eq row5674Orientation.signs 8 69 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a291409170319321 box5674_10_gram135_run64_eq (run_from_eq row5674Orientation.signs 8 61 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063 box5674_10_gram135_run72_eq (run_from_eq row5674Orientation.signs 8 53 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7 box5674_10_gram135_run80_eq (run_from_eq row5674Orientation.signs 8 45 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b293729371939173 box5674_10_gram135_run88_eq (run_from_eq row5674Orientation.signs 8 37 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197 box5674_10_gram135_run96_eq (run_from_eq row5674Orientation.signs 8 29 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a291429165219321 box5674_10_gram135_run104_eq (run_from_eq row5674Orientation.signs 8 21 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b376937193917390637492 box5674_10_gram135_run112_eq (run_from_eq row5674Orientation.signs 8 13 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5 box5674_10_gram135_run120_eq (run_from_eq row5674Orientation.signs 8 5 0x30b1b031b396b184817474927192b052b932b432429143719321 box5674_10_gram135_run128_eq (box5674_10_gram135_run136_eq)))))))))))))))))

def box5674_10_gram135 : Tree 12 := .close 141 0x30b1b031b396b184817474927192b052b932b432429143719321213074b832975097b796b496b39672a5a295b26595b3769371939173906374926492b1625062b932a29142916521932175904290519065205320512053a7a197509772a5a29595b3b2937293719391737192b0625062903175906520532053a7a3975097b39672a5a29595b391739063719290725062b932a2914091703193217590532065a753a7509772a5a29595b3b293a173917353b2719290725062a2917590532065a753a7a697a3975097b39672a5a29595b37693a173917390635062b932a29193217590532065a753a7a697a3975097b396719695b37693b2937293a173917390635062b9329321532065a753a7a697a39750977196769391737590
private theorem box5674_10_gram135_checked : box5674_10_gram135.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram134_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram135_run (by decide +kernel)

private def box5674_10_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram134_right.bind (run row5674Orientation.signs 8 0x904140979074917374b8b430b073b0624391409174317031b79671969176907690737691))).map Grid.toRows)
private def box5674_10_gram136_run0 : Option (Grid 12) := box5674_10_gram136_run0Rows.map Grid.ofRows
private theorem box5674_10_gram136_run0_eq : (box5674_10_gram134_right.bind (run row5674Orientation.signs 8 0x904140979074917374b8b430b073b0624391409174317031b79671969176907690737691)) = box5674_10_gram136_run0 := by decide +kernel

private def box5674_10_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram136_run0.bind (run row5674Orientation.signs 8 0x904140979074917374b8b430b073b06243914091))).map Grid.toRows)
private def box5674_10_gram136_run8 : Option (Grid 12) := box5674_10_gram136_run8Rows.map Grid.ofRows
private theorem box5674_10_gram136_run8_eq : (box5674_10_gram136_run0.bind (run row5674Orientation.signs 8 0x904140979074917374b8b430b073b06243914091)) = box5674_10_gram136_run8 := by decide +kernel

private def box5674_10_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram136_run8.bind (run row5674Orientation.signs 2 0x90414097))).map Grid.toRows)
private def box5674_10_gram136_run16 : Option (Grid 12) := box5674_10_gram136_run16Rows.map Grid.ofRows
private theorem box5674_10_gram136_run16_eq : (box5674_10_gram136_run8.bind (run row5674Orientation.signs 2 0x90414097)) = box5674_10_gram136_run16 := by decide +kernel

private theorem box5674_10_gram136_run : box5674_10_gram134_right.bind (run row5674Orientation.signs 18 0x904140979074917374b8b430b073b0624391409174317031b79671969176907690737691) = box5674_10_gram136_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x904140979074917374b8b430b073b0624391409174317031b79671969176907690737691 box5674_10_gram136_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x904140979074917374b8b430b073b06243914091 box5674_10_gram136_run8_eq (box5674_10_gram136_run16_eq))

def box5674_10_gram136 : Tree 12 := .close 18 0x904140979074917374b8b430b073b0624391409174317031b79671969176907690737691
private theorem box5674_10_gram136_checked : box5674_10_gram136.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram134_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram136_run (by decide +kernel)

def box5674_10_gram134 : Tree 12 := .split 24 0x506265a77590506265a77590506265a77590506265a7759095b6b396b93276919321a69771967693b293906391329321 7 9 (-47336463770566) box5674_10_gram135 box5674_10_gram136
private theorem box5674_10_gram134_checked : box5674_10_gram134.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram133_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram134_run box5674_10_gram134_left_eq box5674_10_gram134_right_eq box5674_10_gram135_checked box5674_10_gram136_checked

private theorem box5674_10_gram137_run : box5674_10_gram133_right.bind (run row5674Orientation.signs 0 0x0) = box5674_10_gram133_right :=
  run_from_zero row5674Orientation.signs 0 box5674_10_gram133_right

private def box5674_10_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram133_right 0 0 3 9 (-96819333192554) false).map Grid.toRows)
private def box5674_10_gram137_left : Option (Grid 12) := box5674_10_gram137_leftRows.map Grid.ofRows
private theorem box5674_10_gram137_left_eq : splitChild? row5674Orientation.signs box5674_10_gram133_right 0 0 3 9 (-96819333192554) false = box5674_10_gram137_left := by decide +kernel

private def box5674_10_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram133_right 0 0 3 9 (-96819333192554) true).map Grid.toRows)
private def box5674_10_gram137_right : Option (Grid 12) := box5674_10_gram137_rightRows.map Grid.ofRows
private theorem box5674_10_gram137_right_eq : splitChild? row5674Orientation.signs box5674_10_gram133_right 0 0 3 9 (-96819333192554) true = box5674_10_gram137_right := by decide +kernel

private def box5674_10_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram137_left.bind (run row5674Orientation.signs 8 0x72a5a295429095b6b9324091b2939063))).map Grid.toRows)
private def box5674_10_gram138_run0 : Option (Grid 12) := box5674_10_gram138_run0Rows.map Grid.ofRows
private theorem box5674_10_gram138_run0_eq : (box5674_10_gram137_left.bind (run row5674Orientation.signs 8 0x72a5a295429095b6b9324091b2939063)) = box5674_10_gram138_run0 := by decide +kernel

private theorem box5674_10_gram138_run : box5674_10_gram137_left.bind (run row5674Orientation.signs 8 0x72a5a295429095b6b9324091b2939063) = box5674_10_gram138_run0 :=
  box5674_10_gram138_run0_eq

private def box5674_10_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram138_run0 0 0 7 9 (-47336463770566) false).map Grid.toRows)
private def box5674_10_gram138_left : Option (Grid 12) := box5674_10_gram138_leftRows.map Grid.ofRows
private theorem box5674_10_gram138_left_eq : splitChild? row5674Orientation.signs box5674_10_gram138_run0 0 0 7 9 (-47336463770566) false = box5674_10_gram138_left := by decide +kernel

private def box5674_10_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram138_run0 0 0 7 9 (-47336463770566) true).map Grid.toRows)
private def box5674_10_gram138_right : Option (Grid 12) := box5674_10_gram138_rightRows.map Grid.ofRows
private theorem box5674_10_gram138_right_eq : splitChild? row5674Orientation.signs box5674_10_gram138_run0 0 0 7 9 (-47336463770566) true = box5674_10_gram138_right := by decide +kernel

private def box5674_10_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram138_left.bind (run row5674Orientation.signs 3 0xb79676937293))).map Grid.toRows)
private def box5674_10_gram139_run0 : Option (Grid 12) := box5674_10_gram139_run0Rows.map Grid.ofRows
private theorem box5674_10_gram139_run0_eq : (box5674_10_gram138_left.bind (run row5674Orientation.signs 3 0xb79676937293)) = box5674_10_gram139_run0 := by decide +kernel

private theorem box5674_10_gram139_run : box5674_10_gram138_left.bind (run row5674Orientation.signs 3 0xb79676937293) = box5674_10_gram139_run0 :=
  box5674_10_gram139_run0_eq

private def box5674_10_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram139_run0 0 0 1 9 (89402955621643) false).map Grid.toRows)
private def box5674_10_gram139_left : Option (Grid 12) := box5674_10_gram139_leftRows.map Grid.ofRows
private theorem box5674_10_gram139_left_eq : splitChild? row5674Orientation.signs box5674_10_gram139_run0 0 0 1 9 (89402955621643) false = box5674_10_gram139_left := by decide +kernel

private def box5674_10_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram139_run0 0 0 1 9 (89402955621643) true).map Grid.toRows)
private def box5674_10_gram139_right : Option (Grid 12) := box5674_10_gram139_rightRows.map Grid.ofRows
private theorem box5674_10_gram139_right_eq : splitChild? row5674Orientation.signs box5674_10_gram139_run0 0 0 1 9 (89402955621643) true = box5674_10_gram139_right := by decide +kernel

private def box5674_10_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram139_left.bind (run row5674Orientation.signs 8 0x4210429740977294907474b8b496649242917490423043914091))).map Grid.toRows)
private def box5674_10_gram140_run0 : Option (Grid 12) := box5674_10_gram140_run0Rows.map Grid.ofRows
private theorem box5674_10_gram140_run0_eq : (box5674_10_gram139_left.bind (run row5674Orientation.signs 8 0x4210429740977294907474b8b496649242917490423043914091)) = box5674_10_gram140_run0 := by decide +kernel

private def box5674_10_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram140_run0.bind (run row5674Orientation.signs 5 0x42104297409772949074))).map Grid.toRows)
private def box5674_10_gram140_run8 : Option (Grid 12) := box5674_10_gram140_run8Rows.map Grid.ofRows
private theorem box5674_10_gram140_run8_eq : (box5674_10_gram140_run0.bind (run row5674Orientation.signs 5 0x42104297409772949074)) = box5674_10_gram140_run8 := by decide +kernel

private theorem box5674_10_gram140_run : box5674_10_gram139_left.bind (run row5674Orientation.signs 13 0x4210429740977294907474b8b496649242917490423043914091) = box5674_10_gram140_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0x4210429740977294907474b8b496649242917490423043914091 box5674_10_gram140_run0_eq (box5674_10_gram140_run8_eq)

def box5674_10_gram140 : Tree 12 := .close 13 0x4210429740977294907474b8b496649242917490423043914091
private theorem box5674_10_gram140_checked : box5674_10_gram140.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram139_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram140_run (by decide +kernel)

private def box5674_10_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram139_right.bind (run row5674Orientation.signs 7 0x42104297409774b8b49664924291))).map Grid.toRows)
private def box5674_10_gram141_run0 : Option (Grid 12) := box5674_10_gram141_run0Rows.map Grid.ofRows
private theorem box5674_10_gram141_run0_eq : (box5674_10_gram139_right.bind (run row5674Orientation.signs 7 0x42104297409774b8b49664924291)) = box5674_10_gram141_run0 := by decide +kernel

private theorem box5674_10_gram141_run : box5674_10_gram139_right.bind (run row5674Orientation.signs 7 0x42104297409774b8b49664924291) = box5674_10_gram141_run0 :=
  box5674_10_gram141_run0_eq

def box5674_10_gram141 : Tree 12 := .close 7 0x42104297409774b8b49664924291
private theorem box5674_10_gram141_checked : box5674_10_gram141.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram139_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram141_run (by decide +kernel)

def box5674_10_gram139 : Tree 12 := .split 3 0xb79676937293 1 9 (89402955621643) box5674_10_gram140 box5674_10_gram141
private theorem box5674_10_gram139_checked : box5674_10_gram139.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram138_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram139_run box5674_10_gram139_left_eq box5674_10_gram139_right_eq box5674_10_gram140_checked box5674_10_gram141_checked

private def box5674_10_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram138_right.bind (run row5674Orientation.signs 8 0x42104297409774b8b49664924291429040917290b796907676939073))).map Grid.toRows)
private def box5674_10_gram142_run0 : Option (Grid 12) := box5674_10_gram142_run0Rows.map Grid.ofRows
private theorem box5674_10_gram142_run0_eq : (box5674_10_gram138_right.bind (run row5674Orientation.signs 8 0x42104297409774b8b49664924291429040917290b796907676939073)) = box5674_10_gram142_run0 := by decide +kernel

private def box5674_10_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram142_run0.bind (run row5674Orientation.signs 6 0x42104297409774b8b4966492))).map Grid.toRows)
private def box5674_10_gram142_run8 : Option (Grid 12) := box5674_10_gram142_run8Rows.map Grid.ofRows
private theorem box5674_10_gram142_run8_eq : (box5674_10_gram142_run0.bind (run row5674Orientation.signs 6 0x42104297409774b8b4966492)) = box5674_10_gram142_run8 := by decide +kernel

private theorem box5674_10_gram142_run : box5674_10_gram138_right.bind (run row5674Orientation.signs 14 0x42104297409774b8b49664924291429040917290b796907676939073) = box5674_10_gram142_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x42104297409774b8b49664924291429040917290b796907676939073 box5674_10_gram142_run0_eq (box5674_10_gram142_run8_eq)

def box5674_10_gram142 : Tree 12 := .close 14 0x42104297409774b8b49664924291429040917290b796907676939073
private theorem box5674_10_gram142_checked : box5674_10_gram142.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram138_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram142_run (by decide +kernel)

def box5674_10_gram138 : Tree 12 := .split 8 0x72a5a295429095b6b9324091b2939063 7 9 (-47336463770566) box5674_10_gram139 box5674_10_gram142
private theorem box5674_10_gram138_checked : box5674_10_gram138.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram137_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram138_run box5674_10_gram138_left_eq box5674_10_gram138_right_eq box5674_10_gram139_checked box5674_10_gram142_checked

private def box5674_10_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram137_right.bind (run row5674Orientation.signs 8 0x605265b0509795b37593906353b2b0625062b932603293215396329695b3b2939263b932))).map Grid.toRows)
private def box5674_10_gram143_run0 : Option (Grid 12) := box5674_10_gram143_run0Rows.map Grid.ofRows
private theorem box5674_10_gram143_run0_eq : (box5674_10_gram137_right.bind (run row5674Orientation.signs 8 0x605265b0509795b37593906353b2b0625062b932603293215396329695b3b2939263b932)) = box5674_10_gram143_run0 := by decide +kernel

private def box5674_10_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram143_run0.bind (run row5674Orientation.signs 8 0x605265b0509795b37593906353b2b0625062b932))).map Grid.toRows)
private def box5674_10_gram143_run8 : Option (Grid 12) := box5674_10_gram143_run8Rows.map Grid.ofRows
private theorem box5674_10_gram143_run8_eq : (box5674_10_gram143_run0.bind (run row5674Orientation.signs 8 0x605265b0509795b37593906353b2b0625062b932)) = box5674_10_gram143_run8 := by decide +kernel

private def box5674_10_gram143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram143_run8.bind (run row5674Orientation.signs 2 0x605265b0))).map Grid.toRows)
private def box5674_10_gram143_run16 : Option (Grid 12) := box5674_10_gram143_run16Rows.map Grid.ofRows
private theorem box5674_10_gram143_run16_eq : (box5674_10_gram143_run8.bind (run row5674Orientation.signs 2 0x605265b0)) = box5674_10_gram143_run16 := by decide +kernel

private theorem box5674_10_gram143_run : box5674_10_gram137_right.bind (run row5674Orientation.signs 18 0x605265b0509795b37593906353b2b0625062b932603293215396329695b3b2939263b932) = box5674_10_gram143_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x605265b0509795b37593906353b2b0625062b932603293215396329695b3b2939263b932 box5674_10_gram143_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x605265b0509795b37593906353b2b0625062b932 box5674_10_gram143_run8_eq (box5674_10_gram143_run16_eq))

def box5674_10_gram143 : Tree 12 := .close 18 0x605265b0509795b37593906353b2b0625062b932603293215396329695b3b2939263b932
private theorem box5674_10_gram143_checked : box5674_10_gram143.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram137_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram143_run (by decide +kernel)

def box5674_10_gram137 : Tree 12 := .split 0 0x0 3 9 (-96819333192554) box5674_10_gram138 box5674_10_gram143
private theorem box5674_10_gram137_checked : box5674_10_gram137.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram133_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram137_run box5674_10_gram137_left_eq box5674_10_gram137_right_eq box5674_10_gram138_checked box5674_10_gram143_checked

def box5674_10_gram133 : Tree 12 := .split 0 0x0 1 9 (70981238046636) box5674_10_gram134 box5674_10_gram137
private theorem box5674_10_gram133_checked : box5674_10_gram133.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram119_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram133_run box5674_10_gram133_left_eq box5674_10_gram133_right_eq box5674_10_gram134_checked box5674_10_gram137_checked

def box5674_10_gram119 : Tree 12 := .split 14 0x53203210603221303210213032105062603293212130321021303296 7 9 (-70267208676881) box5674_10_gram120 box5674_10_gram133
theorem box5674_10_gram119_checked : box5674_10_gram119.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram71_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram119_run box5674_10_gram119_left_eq box5674_10_gram119_right_eq box5674_10_gram120_checked box5674_10_gram133_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
