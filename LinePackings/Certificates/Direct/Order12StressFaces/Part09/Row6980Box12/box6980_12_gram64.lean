module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box12.Bounds

/-! # Gram checks for row 6980 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram22_right.bind (run row6980Orientation.signs 8 0x72858265816370637653652182705387867370638753))).map Grid.toRows)
private def box6980_12_gram64_run0 : Option (Grid 12) := box6980_12_gram64_run0Rows.map Grid.ofRows
private theorem box6980_12_gram64_run0_eq : (box6980_12_gram22_right.bind (run row6980Orientation.signs 8 0x72858265816370637653652182705387867370638753)) = box6980_12_gram64_run0 := by decide +kernel

private def box6980_12_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram64_run0.bind (run row6980Orientation.signs 3 0x728582658163))).map Grid.toRows)
private def box6980_12_gram64_run8 : Option (Grid 12) := box6980_12_gram64_run8Rows.map Grid.ofRows
private theorem box6980_12_gram64_run8_eq : (box6980_12_gram64_run0.bind (run row6980Orientation.signs 3 0x728582658163)) = box6980_12_gram64_run8 := by decide +kernel

private theorem box6980_12_gram64_run : box6980_12_gram22_right.bind (run row6980Orientation.signs 11 0x72858265816370637653652182705387867370638753) = box6980_12_gram64_run8 :=
  run_from_eq row6980Orientation.signs 8 3 0x72858265816370637653652182705387867370638753 box6980_12_gram64_run0_eq (box6980_12_gram64_run8_eq)

private def box6980_12_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram64_run8 0 0 3 4 (70224855844273) false).map Grid.toRows)
private def box6980_12_gram64_left : Option (Grid 12) := box6980_12_gram64_leftRows.map Grid.ofRows
private theorem box6980_12_gram64_left_eq : splitChild? row6980Orientation.signs box6980_12_gram64_run8 0 0 3 4 (70224855844273) false = box6980_12_gram64_left := by decide +kernel

private def box6980_12_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram64_run8 0 0 3 4 (70224855844273) true).map Grid.toRows)
private def box6980_12_gram64_right : Option (Grid 12) := box6980_12_gram64_rightRows.map Grid.ofRows
private theorem box6980_12_gram64_right_eq : splitChild? row6980Orientation.signs box6980_12_gram64_run8 0 0 3 4 (70224855844273) true = box6980_12_gram64_right := by decide +kernel

private theorem box6980_12_gram65_run : box6980_12_gram64_left.bind (run row6980Orientation.signs 0 0x0) = box6980_12_gram64_left :=
  run_from_zero row6980Orientation.signs 0 box6980_12_gram64_left

private def box6980_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram64_left 0 0 1 5 (-3900895866652) false).map Grid.toRows)
private def box6980_12_gram65_left : Option (Grid 12) := box6980_12_gram65_leftRows.map Grid.ofRows
private theorem box6980_12_gram65_left_eq : splitChild? row6980Orientation.signs box6980_12_gram64_left 0 0 1 5 (-3900895866652) false = box6980_12_gram65_left := by decide +kernel

private def box6980_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram64_left 0 0 1 5 (-3900895866652) true).map Grid.toRows)
private def box6980_12_gram65_right : Option (Grid 12) := box6980_12_gram65_rightRows.map Grid.ofRows
private theorem box6980_12_gram65_right_eq : splitChild? row6980Orientation.signs box6980_12_gram64_left 0 0 1 5 (-3900895866652) true = box6980_12_gram65_right := by decide +kernel

private def box6980_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram65_left.bind (run row6980Orientation.signs 8 0x65212170b062b2868270608372512170867370637153765172515031))).map Grid.toRows)
private def box6980_12_gram66_run0 : Option (Grid 12) := box6980_12_gram66_run0Rows.map Grid.ofRows
private theorem box6980_12_gram66_run0_eq : (box6980_12_gram65_left.bind (run row6980Orientation.signs 8 0x65212170b062b2868270608372512170867370637153765172515031)) = box6980_12_gram66_run0 := by decide +kernel

private def box6980_12_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram66_run0.bind (run row6980Orientation.signs 6 0x65212170b062b28682706083))).map Grid.toRows)
private def box6980_12_gram66_run8 : Option (Grid 12) := box6980_12_gram66_run8Rows.map Grid.ofRows
private theorem box6980_12_gram66_run8_eq : (box6980_12_gram66_run0.bind (run row6980Orientation.signs 6 0x65212170b062b28682706083)) = box6980_12_gram66_run8 := by decide +kernel

private theorem box6980_12_gram66_run : box6980_12_gram65_left.bind (run row6980Orientation.signs 14 0x65212170b062b2868270608372512170867370637153765172515031) = box6980_12_gram66_run8 :=
  run_from_eq row6980Orientation.signs 8 6 0x65212170b062b2868270608372512170867370637153765172515031 box6980_12_gram66_run0_eq (box6980_12_gram66_run8_eq)

private def box6980_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram66_run8 0 0 3 4 (48406508664365) false).map Grid.toRows)
private def box6980_12_gram66_left : Option (Grid 12) := box6980_12_gram66_leftRows.map Grid.ofRows
private theorem box6980_12_gram66_left_eq : splitChild? row6980Orientation.signs box6980_12_gram66_run8 0 0 3 4 (48406508664365) false = box6980_12_gram66_left := by decide +kernel

private def box6980_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram66_run8 0 0 3 4 (48406508664365) true).map Grid.toRows)
private def box6980_12_gram66_right : Option (Grid 12) := box6980_12_gram66_rightRows.map Grid.ofRows
private theorem box6980_12_gram66_right_eq : splitChild? row6980Orientation.signs box6980_12_gram66_run8 0 0 3 4 (48406508664365) true = box6980_12_gram66_right := by decide +kernel

private def box6980_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram66_left.bind (run row6980Orientation.signs 2 0x42104031))).map Grid.toRows)
private def box6980_12_gram67_run0 : Option (Grid 12) := box6980_12_gram67_run0Rows.map Grid.ofRows
private theorem box6980_12_gram67_run0_eq : (box6980_12_gram66_left.bind (run row6980Orientation.signs 2 0x42104031)) = box6980_12_gram67_run0 := by decide +kernel

private theorem box6980_12_gram67_run : box6980_12_gram66_left.bind (run row6980Orientation.signs 2 0x42104031) = box6980_12_gram67_run0 :=
  box6980_12_gram67_run0_eq

private def box6980_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram67_run0 0 0 1 5 (-19012496327215) false).map Grid.toRows)
private def box6980_12_gram67_left : Option (Grid 12) := box6980_12_gram67_leftRows.map Grid.ofRows
private theorem box6980_12_gram67_left_eq : splitChild? row6980Orientation.signs box6980_12_gram67_run0 0 0 1 5 (-19012496327215) false = box6980_12_gram67_left := by decide +kernel

private def box6980_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram67_run0 0 0 1 5 (-19012496327215) true).map Grid.toRows)
private def box6980_12_gram67_right : Option (Grid 12) := box6980_12_gram67_rightRows.map Grid.ofRows
private theorem box6980_12_gram67_right_eq : splitChild? row6980Orientation.signs box6980_12_gram67_run0 0 0 1 5 (-19012496327215) true = box6980_12_gram67_right := by decide +kernel

private def box6980_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram67_left.bind (run row6980Orientation.signs 8 0x213061535072325165212130321072513251217071537052605272515031))).map Grid.toRows)
private def box6980_12_gram68_run0 : Option (Grid 12) := box6980_12_gram68_run0Rows.map Grid.ofRows
private theorem box6980_12_gram68_run0_eq : (box6980_12_gram67_left.bind (run row6980Orientation.signs 8 0x213061535072325165212130321072513251217071537052605272515031)) = box6980_12_gram68_run0 := by decide +kernel

private def box6980_12_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram68_run0.bind (run row6980Orientation.signs 7 0x2130615350723251652121303210))).map Grid.toRows)
private def box6980_12_gram68_run8 : Option (Grid 12) := box6980_12_gram68_run8Rows.map Grid.ofRows
private theorem box6980_12_gram68_run8_eq : (box6980_12_gram68_run0.bind (run row6980Orientation.signs 7 0x2130615350723251652121303210)) = box6980_12_gram68_run8 := by decide +kernel

private theorem box6980_12_gram68_run : box6980_12_gram67_left.bind (run row6980Orientation.signs 15 0x213061535072325165212130321072513251217071537052605272515031) = box6980_12_gram68_run8 :=
  run_from_eq row6980Orientation.signs 8 7 0x213061535072325165212130321072513251217071537052605272515031 box6980_12_gram68_run0_eq (box6980_12_gram68_run8_eq)

private def box6980_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram68_run8 0 0 3 5 (-66228834666247) false).map Grid.toRows)
private def box6980_12_gram68_left : Option (Grid 12) := box6980_12_gram68_leftRows.map Grid.ofRows
private theorem box6980_12_gram68_left_eq : splitChild? row6980Orientation.signs box6980_12_gram68_run8 0 0 3 5 (-66228834666247) false = box6980_12_gram68_left := by decide +kernel

private def box6980_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram68_run8 0 0 3 5 (-66228834666247) true).map Grid.toRows)
private def box6980_12_gram68_right : Option (Grid 12) := box6980_12_gram68_rightRows.map Grid.ofRows
private theorem box6980_12_gram68_right_eq : splitChild? row6980Orientation.signs box6980_12_gram68_run8 0 0 3 5 (-66228834666247) true = box6980_12_gram68_right := by decide +kernel

private def box6980_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram68_left.bind (run row6980Orientation.signs 8 0xa6516521b36561539143b5629381652121303210b28661539143a5713251652174218270423021303210a17461537251325165217421423021303210b586b37686737063875376538153715361533251652121303210))).map Grid.toRows)
private def box6980_12_gram69_run0 : Option (Grid 12) := box6980_12_gram69_run0Rows.map Grid.ofRows
private theorem box6980_12_gram69_run0_eq : (box6980_12_gram68_left.bind (run row6980Orientation.signs 8 0xa6516521b36561539143b5629381652121303210b28661539143a5713251652174218270423021303210a17461537251325165217421423021303210b586b37686737063875376538153715361533251652121303210)) = box6980_12_gram69_run0 := by decide +kernel

private def box6980_12_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram69_run0.bind (run row6980Orientation.signs 8 0xa6516521b36561539143b5629381652121303210b28661539143a5713251652174218270423021303210a17461537251325165217421423021303210b586b376867370638753))).map Grid.toRows)
private def box6980_12_gram69_run8 : Option (Grid 12) := box6980_12_gram69_run8Rows.map Grid.ofRows
private theorem box6980_12_gram69_run8_eq : (box6980_12_gram69_run0.bind (run row6980Orientation.signs 8 0xa6516521b36561539143b5629381652121303210b28661539143a5713251652174218270423021303210a17461537251325165217421423021303210b586b376867370638753)) = box6980_12_gram69_run8 := by decide +kernel

private def box6980_12_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram69_run8.bind (run row6980Orientation.signs 8 0xa6516521b36561539143b5629381652121303210b28661539143a5713251652174218270423021303210a17461537251325165217421))).map Grid.toRows)
private def box6980_12_gram69_run16 : Option (Grid 12) := box6980_12_gram69_run16Rows.map Grid.ofRows
private theorem box6980_12_gram69_run16_eq : (box6980_12_gram69_run8.bind (run row6980Orientation.signs 8 0xa6516521b36561539143b5629381652121303210b28661539143a5713251652174218270423021303210a17461537251325165217421)) = box6980_12_gram69_run16 := by decide +kernel

private def box6980_12_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram69_run16.bind (run row6980Orientation.signs 8 0xa6516521b36561539143b5629381652121303210b28661539143a57132516521742182704230))).map Grid.toRows)
private def box6980_12_gram69_run24 : Option (Grid 12) := box6980_12_gram69_run24Rows.map Grid.ofRows
private theorem box6980_12_gram69_run24_eq : (box6980_12_gram69_run16.bind (run row6980Orientation.signs 8 0xa6516521b36561539143b5629381652121303210b28661539143a57132516521742182704230)) = box6980_12_gram69_run24 := by decide +kernel

private def box6980_12_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram69_run24.bind (run row6980Orientation.signs 8 0xa6516521b36561539143b5629381652121303210b286))).map Grid.toRows)
private def box6980_12_gram69_run32 : Option (Grid 12) := box6980_12_gram69_run32Rows.map Grid.ofRows
private theorem box6980_12_gram69_run32_eq : (box6980_12_gram69_run24.bind (run row6980Orientation.signs 8 0xa6516521b36561539143b5629381652121303210b286)) = box6980_12_gram69_run32 := by decide +kernel

private def box6980_12_gram69_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram69_run32.bind (run row6980Orientation.signs 3 0xa6516521b365))).map Grid.toRows)
private def box6980_12_gram69_run40 : Option (Grid 12) := box6980_12_gram69_run40Rows.map Grid.ofRows
private theorem box6980_12_gram69_run40_eq : (box6980_12_gram69_run32.bind (run row6980Orientation.signs 3 0xa6516521b365)) = box6980_12_gram69_run40 := by decide +kernel

private theorem box6980_12_gram69_run : box6980_12_gram68_left.bind (run row6980Orientation.signs 43 0xa6516521b36561539143b5629381652121303210b28661539143a5713251652174218270423021303210a17461537251325165217421423021303210b586b37686737063875376538153715361533251652121303210) = box6980_12_gram69_run40 :=
  run_from_eq row6980Orientation.signs 8 35 0xa6516521b36561539143b5629381652121303210b28661539143a5713251652174218270423021303210a17461537251325165217421423021303210b586b37686737063875376538153715361533251652121303210 box6980_12_gram69_run0_eq (run_from_eq row6980Orientation.signs 8 27 0xa6516521b36561539143b5629381652121303210b28661539143a5713251652174218270423021303210a17461537251325165217421423021303210b586b376867370638753 box6980_12_gram69_run8_eq (run_from_eq row6980Orientation.signs 8 19 0xa6516521b36561539143b5629381652121303210b28661539143a5713251652174218270423021303210a17461537251325165217421 box6980_12_gram69_run16_eq (run_from_eq row6980Orientation.signs 8 11 0xa6516521b36561539143b5629381652121303210b28661539143a57132516521742182704230 box6980_12_gram69_run24_eq (run_from_eq row6980Orientation.signs 8 3 0xa6516521b36561539143b5629381652121303210b286 box6980_12_gram69_run32_eq (box6980_12_gram69_run40_eq)))))

private def box6980_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram69_run40 0 0 3 4 (37497335074411) false).map Grid.toRows)
private def box6980_12_gram69_left : Option (Grid 12) := box6980_12_gram69_leftRows.map Grid.ofRows
private theorem box6980_12_gram69_left_eq : splitChild? row6980Orientation.signs box6980_12_gram69_run40 0 0 3 4 (37497335074411) false = box6980_12_gram69_left := by decide +kernel

private def box6980_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram69_run40 0 0 3 4 (37497335074411) true).map Grid.toRows)
private def box6980_12_gram69_right : Option (Grid 12) := box6980_12_gram69_rightRows.map Grid.ofRows
private theorem box6980_12_gram69_right_eq : splitChild? row6980Orientation.signs box6980_12_gram69_run40 0 0 3 4 (37497335074411) true = box6980_12_gram69_right := by decide +kernel

private def box6980_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram69_left.bind (run row6980Orientation.signs 8 0x104343624062426164bab465a654546342636453a5715421423064baa174b4324271743154314031))).map Grid.toRows)
private def box6980_12_gram70_run0 : Option (Grid 12) := box6980_12_gram70_run0Rows.map Grid.ofRows
private theorem box6980_12_gram70_run0_eq : (box6980_12_gram69_left.bind (run row6980Orientation.signs 8 0x104343624062426164bab465a654546342636453a5715421423064baa174b4324271743154314031)) = box6980_12_gram70_run0 := by decide +kernel

private def box6980_12_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram70_run0.bind (run row6980Orientation.signs 8 0x104343624062426164bab465a654546342636453a5715421))).map Grid.toRows)
private def box6980_12_gram70_run8 : Option (Grid 12) := box6980_12_gram70_run8Rows.map Grid.ofRows
private theorem box6980_12_gram70_run8_eq : (box6980_12_gram70_run0.bind (run row6980Orientation.signs 8 0x104343624062426164bab465a654546342636453a5715421)) = box6980_12_gram70_run8 := by decide +kernel

private def box6980_12_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram70_run8.bind (run row6980Orientation.signs 4 0x1043436240624261))).map Grid.toRows)
private def box6980_12_gram70_run16 : Option (Grid 12) := box6980_12_gram70_run16Rows.map Grid.ofRows
private theorem box6980_12_gram70_run16_eq : (box6980_12_gram70_run8.bind (run row6980Orientation.signs 4 0x1043436240624261)) = box6980_12_gram70_run16 := by decide +kernel

private theorem box6980_12_gram70_run : box6980_12_gram69_left.bind (run row6980Orientation.signs 20 0x104343624062426164bab465a654546342636453a5715421423064baa174b4324271743154314031) = box6980_12_gram70_run16 :=
  run_from_eq row6980Orientation.signs 8 12 0x104343624062426164bab465a654546342636453a5715421423064baa174b4324271743154314031 box6980_12_gram70_run0_eq (run_from_eq row6980Orientation.signs 8 4 0x104343624062426164bab465a654546342636453a5715421 box6980_12_gram70_run8_eq (box6980_12_gram70_run16_eq))

def box6980_12_gram70 : Tree 12 := .close 20 0x104343624062426164bab465a654546342636453a5715421423064baa174b4324271743154314031
private theorem box6980_12_gram70_checked : box6980_12_gram70.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram69_left = true :=
  Tree.checkToFrom_close_eq box6980_12_gram70_run (by decide +kernel)

private def box6980_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram69_right.bind (run row6980Orientation.signs 8 0x64b99685b45364519541543154214230))).map Grid.toRows)
private def box6980_12_gram71_run0 : Option (Grid 12) := box6980_12_gram71_run0Rows.map Grid.ofRows
private theorem box6980_12_gram71_run0_eq : (box6980_12_gram69_right.bind (run row6980Orientation.signs 8 0x64b99685b45364519541543154214230)) = box6980_12_gram71_run0 := by decide +kernel

private theorem box6980_12_gram71_run : box6980_12_gram69_right.bind (run row6980Orientation.signs 8 0x64b99685b45364519541543154214230) = box6980_12_gram71_run0 :=
  box6980_12_gram71_run0_eq

def box6980_12_gram71 : Tree 12 := .close 8 0x64b99685b45364519541543154214230
private theorem box6980_12_gram71_checked : box6980_12_gram71.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram69_right = true :=
  Tree.checkToFrom_close_eq box6980_12_gram71_run (by decide +kernel)

def box6980_12_gram69 : Tree 12 := .split 43 0xa6516521b36561539143b5629381652121303210b28661539143a5713251652174218270423021303210a17461537251325165217421423021303210b586b37686737063875376538153715361533251652121303210 3 4 (37497335074411) box6980_12_gram70 box6980_12_gram71
private theorem box6980_12_gram69_checked : box6980_12_gram69.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram68_left = true :=
  Tree.checkToFrom_split_eq box6980_12_gram69_run box6980_12_gram69_left_eq box6980_12_gram69_right_eq box6980_12_gram70_checked box6980_12_gram71_checked

private def box6980_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram68_right.bind (run row6980Orientation.signs 1 0x3150))).map Grid.toRows)
private def box6980_12_gram72_run0 : Option (Grid 12) := box6980_12_gram72_run0Rows.map Grid.ofRows
private theorem box6980_12_gram72_run0_eq : (box6980_12_gram68_right.bind (run row6980Orientation.signs 1 0x3150)) = box6980_12_gram72_run0 := by decide +kernel

private theorem box6980_12_gram72_run : box6980_12_gram68_right.bind (run row6980Orientation.signs 1 0x3150) = box6980_12_gram72_run0 :=
  box6980_12_gram72_run0_eq

def box6980_12_gram72 : Tree 12 := .close 1 0x3150
private theorem box6980_12_gram72_checked : box6980_12_gram72.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram68_right = true :=
  Tree.checkToFrom_close_eq box6980_12_gram72_run (by decide +kernel)

def box6980_12_gram68 : Tree 12 := .split 15 0x213061535072325165212130321072513251217071537052605272515031 3 5 (-66228834666247) box6980_12_gram69 box6980_12_gram72
private theorem box6980_12_gram68_checked : box6980_12_gram68.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram67_left = true :=
  Tree.checkToFrom_split_eq box6980_12_gram68_run box6980_12_gram68_left_eq box6980_12_gram68_right_eq box6980_12_gram69_checked box6980_12_gram72_checked

private def box6980_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram67_right.bind (run row6980Orientation.signs 8 0x3275b165715391435072b5627152938172516521217053107153615391435072715272512170531050727152725121708153715371527251217053107153507272512170531071535072b152725121705310b58650727052605272515031))).map Grid.toRows)
private def box6980_12_gram73_run0 : Option (Grid 12) := box6980_12_gram73_run0Rows.map Grid.ofRows
private theorem box6980_12_gram73_run0_eq : (box6980_12_gram67_right.bind (run row6980Orientation.signs 8 0x3275b165715391435072b5627152938172516521217053107153615391435072715272512170531050727152725121708153715371527251217053107153507272512170531071535072b152725121705310b58650727052605272515031)) = box6980_12_gram73_run0 := by decide +kernel

private def box6980_12_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram73_run0.bind (run row6980Orientation.signs 8 0x3275b165715391435072b5627152938172516521217053107153615391435072715272512170531050727152725121708153715371527251217053107153507272512170531071535072b1527251))).map Grid.toRows)
private def box6980_12_gram73_run8 : Option (Grid 12) := box6980_12_gram73_run8Rows.map Grid.ofRows
private theorem box6980_12_gram73_run8_eq : (box6980_12_gram73_run0.bind (run row6980Orientation.signs 8 0x3275b165715391435072b5627152938172516521217053107153615391435072715272512170531050727152725121708153715371527251217053107153507272512170531071535072b1527251)) = box6980_12_gram73_run8 := by decide +kernel

private def box6980_12_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram73_run8.bind (run row6980Orientation.signs 8 0x3275b165715391435072b5627152938172516521217053107153615391435072715272512170531050727152725121708153715371527251217053107153))).map Grid.toRows)
private def box6980_12_gram73_run16 : Option (Grid 12) := box6980_12_gram73_run16Rows.map Grid.ofRows
private theorem box6980_12_gram73_run16_eq : (box6980_12_gram73_run8.bind (run row6980Orientation.signs 8 0x3275b165715391435072b5627152938172516521217053107153615391435072715272512170531050727152725121708153715371527251217053107153)) = box6980_12_gram73_run16 := by decide +kernel

private def box6980_12_gram73_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram73_run16.bind (run row6980Orientation.signs 8 0x3275b165715391435072b56271529381725165212170531071536153914350727152725121705310507271527251))).map Grid.toRows)
private def box6980_12_gram73_run24 : Option (Grid 12) := box6980_12_gram73_run24Rows.map Grid.ofRows
private theorem box6980_12_gram73_run24_eq : (box6980_12_gram73_run16.bind (run row6980Orientation.signs 8 0x3275b165715391435072b56271529381725165212170531071536153914350727152725121705310507271527251)) = box6980_12_gram73_run24 := by decide +kernel

private def box6980_12_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram73_run24.bind (run row6980Orientation.signs 8 0x3275b165715391435072b562715293817251652121705310715361539143))).map Grid.toRows)
private def box6980_12_gram73_run32 : Option (Grid 12) := box6980_12_gram73_run32Rows.map Grid.ofRows
private theorem box6980_12_gram73_run32_eq : (box6980_12_gram73_run24.bind (run row6980Orientation.signs 8 0x3275b165715391435072b562715293817251652121705310715361539143)) = box6980_12_gram73_run32 := by decide +kernel

private def box6980_12_gram73_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram73_run32.bind (run row6980Orientation.signs 7 0x3275b165715391435072b5627152))).map Grid.toRows)
private def box6980_12_gram73_run40 : Option (Grid 12) := box6980_12_gram73_run40Rows.map Grid.ofRows
private theorem box6980_12_gram73_run40_eq : (box6980_12_gram73_run32.bind (run row6980Orientation.signs 7 0x3275b165715391435072b5627152)) = box6980_12_gram73_run40 := by decide +kernel

private theorem box6980_12_gram73_run : box6980_12_gram67_right.bind (run row6980Orientation.signs 47 0x3275b165715391435072b5627152938172516521217053107153615391435072715272512170531050727152725121708153715371527251217053107153507272512170531071535072b152725121705310b58650727052605272515031) = box6980_12_gram73_run40 :=
  run_from_eq row6980Orientation.signs 8 39 0x3275b165715391435072b5627152938172516521217053107153615391435072715272512170531050727152725121708153715371527251217053107153507272512170531071535072b152725121705310b58650727052605272515031 box6980_12_gram73_run0_eq (run_from_eq row6980Orientation.signs 8 31 0x3275b165715391435072b5627152938172516521217053107153615391435072715272512170531050727152725121708153715371527251217053107153507272512170531071535072b1527251 box6980_12_gram73_run8_eq (run_from_eq row6980Orientation.signs 8 23 0x3275b165715391435072b5627152938172516521217053107153615391435072715272512170531050727152725121708153715371527251217053107153 box6980_12_gram73_run16_eq (run_from_eq row6980Orientation.signs 8 15 0x3275b165715391435072b56271529381725165212170531071536153914350727152725121705310507271527251 box6980_12_gram73_run24_eq (run_from_eq row6980Orientation.signs 8 7 0x3275b165715391435072b562715293817251652121705310715361539143 box6980_12_gram73_run32_eq (box6980_12_gram73_run40_eq)))))

private def box6980_12_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram73_run40 0 0 3 4 (37497335074411) false).map Grid.toRows)
private def box6980_12_gram73_left : Option (Grid 12) := box6980_12_gram73_leftRows.map Grid.ofRows
private theorem box6980_12_gram73_left_eq : splitChild? row6980Orientation.signs box6980_12_gram73_run40 0 0 3 4 (37497335074411) false = box6980_12_gram73_left := by decide +kernel

private def box6980_12_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram73_run40 0 0 3 4 (37497335074411) true).map Grid.toRows)
private def box6980_12_gram73_right : Option (Grid 12) := box6980_12_gram73_rightRows.map Grid.ofRows
private theorem box6980_12_gram73_right_eq : splitChild? row6980Orientation.signs box6980_12_gram73_run40 0 0 3 4 (37497335074411) true = box6980_12_gram73_right := by decide +kernel

private def box6980_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram73_left.bind (run row6980Orientation.signs 8 0xa873a072a2b6a376a651b286a3728052a571a271a071a174765371527251743174212170423053103210327550727152725165218270217086737653715371527251217053108275715361535072715272512170531087537153507271527251a27021705310715350727152a0717251217064305310a1747153507271527251743140317421217042305310))).map Grid.toRows)
private def box6980_12_gram74_run0 : Option (Grid 12) := box6980_12_gram74_run0Rows.map Grid.ofRows
private theorem box6980_12_gram74_run0_eq : (box6980_12_gram73_left.bind (run row6980Orientation.signs 8 0xa873a072a2b6a376a651b286a3728052a571a271a071a174765371527251743174212170423053103210327550727152725165218270217086737653715371527251217053108275715361535072715272512170531087537153507271527251a27021705310715350727152a0717251217064305310a1747153507271527251743140317421217042305310)) = box6980_12_gram74_run0 := by decide +kernel

private def box6980_12_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram74_run0.bind (run row6980Orientation.signs 8 0xa873a072a2b6a376a651b286a3728052a571a271a071a174765371527251743174212170423053103210327550727152725165218270217086737653715371527251217053108275715361535072715272512170531087537153507271527251a27021705310715350727152a0717251217064305310a17471535072))).map Grid.toRows)
private def box6980_12_gram74_run8 : Option (Grid 12) := box6980_12_gram74_run8Rows.map Grid.ofRows
private theorem box6980_12_gram74_run8_eq : (box6980_12_gram74_run0.bind (run row6980Orientation.signs 8 0xa873a072a2b6a376a651b286a3728052a571a271a071a174765371527251743174212170423053103210327550727152725165218270217086737653715371527251217053108275715361535072715272512170531087537153507271527251a27021705310715350727152a0717251217064305310a17471535072)) = box6980_12_gram74_run8 := by decide +kernel

private def box6980_12_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram74_run8.bind (run row6980Orientation.signs 8 0xa873a072a2b6a376a651b286a3728052a571a271a071a174765371527251743174212170423053103210327550727152725165218270217086737653715371527251217053108275715361535072715272512170531087537153507271527251a27021705310715350727152))).map Grid.toRows)
private def box6980_12_gram74_run16 : Option (Grid 12) := box6980_12_gram74_run16Rows.map Grid.ofRows
private theorem box6980_12_gram74_run16_eq : (box6980_12_gram74_run8.bind (run row6980Orientation.signs 8 0xa873a072a2b6a376a651b286a3728052a571a271a071a174765371527251743174212170423053103210327550727152725165218270217086737653715371527251217053108275715361535072715272512170531087537153507271527251a27021705310715350727152)) = box6980_12_gram74_run16 := by decide +kernel

private def box6980_12_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram74_run16.bind (run row6980Orientation.signs 8 0xa873a072a2b6a376a651b286a3728052a571a271a071a1747653715272517431742121704230531032103275507271527251652182702170867376537153715272512170531082757153615350727152725121705310875371535072))).map Grid.toRows)
private def box6980_12_gram74_run24 : Option (Grid 12) := box6980_12_gram74_run24Rows.map Grid.ofRows
private theorem box6980_12_gram74_run24_eq : (box6980_12_gram74_run16.bind (run row6980Orientation.signs 8 0xa873a072a2b6a376a651b286a3728052a571a271a071a1747653715272517431742121704230531032103275507271527251652182702170867376537153715272512170531082757153615350727152725121705310875371535072)) = box6980_12_gram74_run24 := by decide +kernel

private def box6980_12_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram74_run24.bind (run row6980Orientation.signs 8 0xa873a072a2b6a376a651b286a3728052a571a271a071a17476537152725174317421217042305310321032755072715272516521827021708673765371537152725121705310827571536153))).map Grid.toRows)
private def box6980_12_gram74_run32 : Option (Grid 12) := box6980_12_gram74_run32Rows.map Grid.ofRows
private theorem box6980_12_gram74_run32_eq : (box6980_12_gram74_run24.bind (run row6980Orientation.signs 8 0xa873a072a2b6a376a651b286a3728052a571a271a071a17476537152725174317421217042305310321032755072715272516521827021708673765371537152725121705310827571536153)) = box6980_12_gram74_run32 := by decide +kernel

private def box6980_12_gram74_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram74_run32.bind (run row6980Orientation.signs 8 0xa873a072a2b6a376a651b286a3728052a571a271a071a174765371527251743174212170423053103210327550727152725165218270217086737653))).map Grid.toRows)
private def box6980_12_gram74_run40 : Option (Grid 12) := box6980_12_gram74_run40Rows.map Grid.ofRows
private theorem box6980_12_gram74_run40_eq : (box6980_12_gram74_run32.bind (run row6980Orientation.signs 8 0xa873a072a2b6a376a651b286a3728052a571a271a071a174765371527251743174212170423053103210327550727152725165218270217086737653)) = box6980_12_gram74_run40 := by decide +kernel

private def box6980_12_gram74_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram74_run40.bind (run row6980Orientation.signs 8 0xa873a072a2b6a376a651b286a3728052a571a271a071a1747653715272517431742121704230531032103275))).map Grid.toRows)
private def box6980_12_gram74_run48 : Option (Grid 12) := box6980_12_gram74_run48Rows.map Grid.ofRows
private theorem box6980_12_gram74_run48_eq : (box6980_12_gram74_run40.bind (run row6980Orientation.signs 8 0xa873a072a2b6a376a651b286a3728052a571a271a071a1747653715272517431742121704230531032103275)) = box6980_12_gram74_run48 := by decide +kernel

private def box6980_12_gram74_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram74_run48.bind (run row6980Orientation.signs 8 0xa873a072a2b6a376a651b286a3728052a571a271a071a17476537152))).map Grid.toRows)
private def box6980_12_gram74_run56 : Option (Grid 12) := box6980_12_gram74_run56Rows.map Grid.ofRows
private theorem box6980_12_gram74_run56_eq : (box6980_12_gram74_run48.bind (run row6980Orientation.signs 8 0xa873a072a2b6a376a651b286a3728052a571a271a071a17476537152)) = box6980_12_gram74_run56 := by decide +kernel

private def box6980_12_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram74_run56.bind (run row6980Orientation.signs 6 0xa873a072a2b6a376a651b286))).map Grid.toRows)
private def box6980_12_gram74_run64 : Option (Grid 12) := box6980_12_gram74_run64Rows.map Grid.ofRows
private theorem box6980_12_gram74_run64_eq : (box6980_12_gram74_run56.bind (run row6980Orientation.signs 6 0xa873a072a2b6a376a651b286)) = box6980_12_gram74_run64 := by decide +kernel

private theorem box6980_12_gram74_run : box6980_12_gram73_left.bind (run row6980Orientation.signs 70 0xa873a072a2b6a376a651b286a3728052a571a271a071a174765371527251743174212170423053103210327550727152725165218270217086737653715371527251217053108275715361535072715272512170531087537153507271527251a27021705310715350727152a0717251217064305310a1747153507271527251743140317421217042305310) = box6980_12_gram74_run64 :=
  run_from_eq row6980Orientation.signs 8 62 0xa873a072a2b6a376a651b286a3728052a571a271a071a174765371527251743174212170423053103210327550727152725165218270217086737653715371527251217053108275715361535072715272512170531087537153507271527251a27021705310715350727152a0717251217064305310a1747153507271527251743140317421217042305310 box6980_12_gram74_run0_eq (run_from_eq row6980Orientation.signs 8 54 0xa873a072a2b6a376a651b286a3728052a571a271a071a174765371527251743174212170423053103210327550727152725165218270217086737653715371527251217053108275715361535072715272512170531087537153507271527251a27021705310715350727152a0717251217064305310a17471535072 box6980_12_gram74_run8_eq (run_from_eq row6980Orientation.signs 8 46 0xa873a072a2b6a376a651b286a3728052a571a271a071a174765371527251743174212170423053103210327550727152725165218270217086737653715371527251217053108275715361535072715272512170531087537153507271527251a27021705310715350727152 box6980_12_gram74_run16_eq (run_from_eq row6980Orientation.signs 8 38 0xa873a072a2b6a376a651b286a3728052a571a271a071a1747653715272517431742121704230531032103275507271527251652182702170867376537153715272512170531082757153615350727152725121705310875371535072 box6980_12_gram74_run24_eq (run_from_eq row6980Orientation.signs 8 30 0xa873a072a2b6a376a651b286a3728052a571a271a071a17476537152725174317421217042305310321032755072715272516521827021708673765371537152725121705310827571536153 box6980_12_gram74_run32_eq (run_from_eq row6980Orientation.signs 8 22 0xa873a072a2b6a376a651b286a3728052a571a271a071a174765371527251743174212170423053103210327550727152725165218270217086737653 box6980_12_gram74_run40_eq (run_from_eq row6980Orientation.signs 8 14 0xa873a072a2b6a376a651b286a3728052a571a271a071a1747653715272517431742121704230531032103275 box6980_12_gram74_run48_eq (run_from_eq row6980Orientation.signs 8 6 0xa873a072a2b6a376a651b286a3728052a571a271a071a17476537152 box6980_12_gram74_run56_eq (box6980_12_gram74_run64_eq))))))))

private def box6980_12_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram74_run64 0 0 3 5 (-69973676073725) false).map Grid.toRows)
private def box6980_12_gram74_left : Option (Grid 12) := box6980_12_gram74_leftRows.map Grid.ofRows
private theorem box6980_12_gram74_left_eq : splitChild? row6980Orientation.signs box6980_12_gram74_run64 0 0 3 5 (-69973676073725) false = box6980_12_gram74_left := by decide +kernel

private def box6980_12_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram74_run64 0 0 3 5 (-69973676073725) true).map Grid.toRows)
private def box6980_12_gram74_right : Option (Grid 12) := box6980_12_gram74_rightRows.map Grid.ofRows
private theorem box6980_12_gram74_right_eq : splitChild? row6980Orientation.signs box6980_12_gram74_run64 0 0 3 5 (-69973676073725) true = box6980_12_gram74_right := by decide +kernel

private def box6980_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram74_left.bind (run row6980Orientation.signs 8 0x70a47463406364baa086b476b46586737653b432a65164516051652174215421a8702170b365a17470638753765371536153b3515431))).map Grid.toRows)
private def box6980_12_gram75_run0 : Option (Grid 12) := box6980_12_gram75_run0Rows.map Grid.ofRows
private theorem box6980_12_gram75_run0_eq : (box6980_12_gram74_left.bind (run row6980Orientation.signs 8 0x70a47463406364baa086b476b46586737653b432a65164516051652174215421a8702170b365a17470638753765371536153b3515431)) = box6980_12_gram75_run0 := by decide +kernel

private def box6980_12_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram75_run0.bind (run row6980Orientation.signs 8 0x70a47463406364baa086b476b46586737653b432a65164516051652174215421a8702170b365))).map Grid.toRows)
private def box6980_12_gram75_run8 : Option (Grid 12) := box6980_12_gram75_run8Rows.map Grid.ofRows
private theorem box6980_12_gram75_run8_eq : (box6980_12_gram75_run0.bind (run row6980Orientation.signs 8 0x70a47463406364baa086b476b46586737653b432a65164516051652174215421a8702170b365)) = box6980_12_gram75_run8 := by decide +kernel

private def box6980_12_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram75_run8.bind (run row6980Orientation.signs 8 0x70a47463406364baa086b476b46586737653b432a651))).map Grid.toRows)
private def box6980_12_gram75_run16 : Option (Grid 12) := box6980_12_gram75_run16Rows.map Grid.ofRows
private theorem box6980_12_gram75_run16_eq : (box6980_12_gram75_run8.bind (run row6980Orientation.signs 8 0x70a47463406364baa086b476b46586737653b432a651)) = box6980_12_gram75_run16 := by decide +kernel

private def box6980_12_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram75_run16.bind (run row6980Orientation.signs 3 0x70a474634063))).map Grid.toRows)
private def box6980_12_gram75_run24 : Option (Grid 12) := box6980_12_gram75_run24Rows.map Grid.ofRows
private theorem box6980_12_gram75_run24_eq : (box6980_12_gram75_run16.bind (run row6980Orientation.signs 3 0x70a474634063)) = box6980_12_gram75_run24 := by decide +kernel

private theorem box6980_12_gram75_run : box6980_12_gram74_left.bind (run row6980Orientation.signs 27 0x70a47463406364baa086b476b46586737653b432a65164516051652174215421a8702170b365a17470638753765371536153b3515431) = box6980_12_gram75_run24 :=
  run_from_eq row6980Orientation.signs 8 19 0x70a47463406364baa086b476b46586737653b432a65164516051652174215421a8702170b365a17470638753765371536153b3515431 box6980_12_gram75_run0_eq (run_from_eq row6980Orientation.signs 8 11 0x70a47463406364baa086b476b46586737653b432a65164516051652174215421a8702170b365 box6980_12_gram75_run8_eq (run_from_eq row6980Orientation.signs 8 3 0x70a47463406364baa086b476b46586737653b432a651 box6980_12_gram75_run16_eq (box6980_12_gram75_run24_eq)))

def box6980_12_gram75 : Tree 12 := .close 27 0x70a47463406364baa086b476b46586737653b432a65164516051652174215421a8702170b365a17470638753765371536153b3515431
private theorem box6980_12_gram75_checked : box6980_12_gram75.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram74_left = true :=
  Tree.checkToFrom_close_eq box6980_12_gram75_run (by decide +kernel)

private def box6980_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram74_right.bind (run row6980Orientation.signs 1 0x5130))).map Grid.toRows)
private def box6980_12_gram76_run0 : Option (Grid 12) := box6980_12_gram76_run0Rows.map Grid.ofRows
private theorem box6980_12_gram76_run0_eq : (box6980_12_gram74_right.bind (run row6980Orientation.signs 1 0x5130)) = box6980_12_gram76_run0 := by decide +kernel

private theorem box6980_12_gram76_run : box6980_12_gram74_right.bind (run row6980Orientation.signs 1 0x5130) = box6980_12_gram76_run0 :=
  box6980_12_gram76_run0_eq

def box6980_12_gram76 : Tree 12 := .close 1 0x5130
private theorem box6980_12_gram76_checked : box6980_12_gram76.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram74_right = true :=
  Tree.checkToFrom_close_eq box6980_12_gram76_run (by decide +kernel)

def box6980_12_gram74 : Tree 12 := .split 70 0xa873a072a2b6a376a651b286a3728052a571a271a071a174765371527251743174212170423053103210327550727152725165218270217086737653715371527251217053108275715361535072715272512170531087537153507271527251a27021705310715350727152a0717251217064305310a1747153507271527251743140317421217042305310 3 5 (-69973676073725) box6980_12_gram75 box6980_12_gram76
private theorem box6980_12_gram74_checked : box6980_12_gram74.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram73_left = true :=
  Tree.checkToFrom_split_eq box6980_12_gram74_run box6980_12_gram74_left_eq box6980_12_gram74_right_eq box6980_12_gram75_checked box6980_12_gram76_checked

private def box6980_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram73_right.bind (run row6980Orientation.signs 8 0xb096908696b59685b094b564b064546340639543904360439072b462b062805297429071423064b9b5984298b28697859685938592858275867376537453b46164519541843154314031542182704230))).map Grid.toRows)
private def box6980_12_gram77_run0 : Option (Grid 12) := box6980_12_gram77_run0Rows.map Grid.ofRows
private theorem box6980_12_gram77_run0_eq : (box6980_12_gram73_right.bind (run row6980Orientation.signs 8 0xb096908696b59685b094b564b064546340639543904360439072b462b062805297429071423064b9b5984298b28697859685938592858275867376537453b46164519541843154314031542182704230)) = box6980_12_gram77_run0 := by decide +kernel

private def box6980_12_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram77_run0.bind (run row6980Orientation.signs 8 0xb096908696b59685b094b564b064546340639543904360439072b462b062805297429071423064b9b5984298b28697859685938592858275867376537453b461))).map Grid.toRows)
private def box6980_12_gram77_run8 : Option (Grid 12) := box6980_12_gram77_run8Rows.map Grid.ofRows
private theorem box6980_12_gram77_run8_eq : (box6980_12_gram77_run0.bind (run row6980Orientation.signs 8 0xb096908696b59685b094b564b064546340639543904360439072b462b062805297429071423064b9b5984298b28697859685938592858275867376537453b461)) = box6980_12_gram77_run8 := by decide +kernel

private def box6980_12_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram77_run8.bind (run row6980Orientation.signs 8 0xb096908696b59685b094b564b064546340639543904360439072b462b062805297429071423064b9b5984298b2869785))).map Grid.toRows)
private def box6980_12_gram77_run16 : Option (Grid 12) := box6980_12_gram77_run16Rows.map Grid.ofRows
private theorem box6980_12_gram77_run16_eq : (box6980_12_gram77_run8.bind (run row6980Orientation.signs 8 0xb096908696b59685b094b564b064546340639543904360439072b462b062805297429071423064b9b5984298b2869785)) = box6980_12_gram77_run16 := by decide +kernel

private def box6980_12_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram77_run16.bind (run row6980Orientation.signs 8 0xb096908696b59685b094b564b064546340639543904360439072b462b0628052))).map Grid.toRows)
private def box6980_12_gram77_run24 : Option (Grid 12) := box6980_12_gram77_run24Rows.map Grid.ofRows
private theorem box6980_12_gram77_run24_eq : (box6980_12_gram77_run16.bind (run row6980Orientation.signs 8 0xb096908696b59685b094b564b064546340639543904360439072b462b0628052)) = box6980_12_gram77_run24 := by decide +kernel

private def box6980_12_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram77_run24.bind (run row6980Orientation.signs 8 0xb096908696b59685b094b564b0645463))).map Grid.toRows)
private def box6980_12_gram77_run32 : Option (Grid 12) := box6980_12_gram77_run32Rows.map Grid.ofRows
private theorem box6980_12_gram77_run32_eq : (box6980_12_gram77_run24.bind (run row6980Orientation.signs 8 0xb096908696b59685b094b564b0645463)) = box6980_12_gram77_run32 := by decide +kernel

private theorem box6980_12_gram77_run : box6980_12_gram73_right.bind (run row6980Orientation.signs 40 0xb096908696b59685b094b564b064546340639543904360439072b462b062805297429071423064b9b5984298b28697859685938592858275867376537453b46164519541843154314031542182704230) = box6980_12_gram77_run32 :=
  run_from_eq row6980Orientation.signs 8 32 0xb096908696b59685b094b564b064546340639543904360439072b462b062805297429071423064b9b5984298b28697859685938592858275867376537453b46164519541843154314031542182704230 box6980_12_gram77_run0_eq (run_from_eq row6980Orientation.signs 8 24 0xb096908696b59685b094b564b064546340639543904360439072b462b062805297429071423064b9b5984298b28697859685938592858275867376537453b461 box6980_12_gram77_run8_eq (run_from_eq row6980Orientation.signs 8 16 0xb096908696b59685b094b564b064546340639543904360439072b462b062805297429071423064b9b5984298b2869785 box6980_12_gram77_run16_eq (run_from_eq row6980Orientation.signs 8 8 0xb096908696b59685b094b564b064546340639543904360439072b462b0628052 box6980_12_gram77_run24_eq (box6980_12_gram77_run32_eq))))

def box6980_12_gram77 : Tree 12 := .close 40 0xb096908696b59685b094b564b064546340639543904360439072b462b062805297429071423064b9b5984298b28697859685938592858275867376537453b46164519541843154314031542182704230
private theorem box6980_12_gram77_checked : box6980_12_gram77.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram73_right = true :=
  Tree.checkToFrom_close_eq box6980_12_gram77_run (by decide +kernel)

def box6980_12_gram73 : Tree 12 := .split 47 0x3275b165715391435072b5627152938172516521217053107153615391435072715272512170531050727152725121708153715371527251217053107153507272512170531071535072b152725121705310b58650727052605272515031 3 4 (37497335074411) box6980_12_gram74 box6980_12_gram77
private theorem box6980_12_gram73_checked : box6980_12_gram73.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram67_right = true :=
  Tree.checkToFrom_split_eq box6980_12_gram73_run box6980_12_gram73_left_eq box6980_12_gram73_right_eq box6980_12_gram74_checked box6980_12_gram77_checked

def box6980_12_gram67 : Tree 12 := .split 2 0x42104031 1 5 (-19012496327215) box6980_12_gram68 box6980_12_gram73
private theorem box6980_12_gram67_checked : box6980_12_gram67.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram66_left = true :=
  Tree.checkToFrom_split_eq box6980_12_gram67_run box6980_12_gram67_left_eq box6980_12_gram67_right_eq box6980_12_gram68_checked box6980_12_gram73_checked

private def box6980_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram66_right.bind (run row6980Orientation.signs 8 0x654164baa651b470a574a174745354316430541054734031))).map Grid.toRows)
private def box6980_12_gram78_run0 : Option (Grid 12) := box6980_12_gram78_run0Rows.map Grid.ofRows
private theorem box6980_12_gram78_run0_eq : (box6980_12_gram66_right.bind (run row6980Orientation.signs 8 0x654164baa651b470a574a174745354316430541054734031)) = box6980_12_gram78_run0 := by decide +kernel

private def box6980_12_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram78_run0.bind (run row6980Orientation.signs 4 0x654164baa651b470))).map Grid.toRows)
private def box6980_12_gram78_run8 : Option (Grid 12) := box6980_12_gram78_run8Rows.map Grid.ofRows
private theorem box6980_12_gram78_run8_eq : (box6980_12_gram78_run0.bind (run row6980Orientation.signs 4 0x654164baa651b470)) = box6980_12_gram78_run8 := by decide +kernel

private theorem box6980_12_gram78_run : box6980_12_gram66_right.bind (run row6980Orientation.signs 12 0x654164baa651b470a574a174745354316430541054734031) = box6980_12_gram78_run8 :=
  run_from_eq row6980Orientation.signs 8 4 0x654164baa651b470a574a174745354316430541054734031 box6980_12_gram78_run0_eq (box6980_12_gram78_run8_eq)

def box6980_12_gram78 : Tree 12 := .close 12 0x654164baa651b470a574a174745354316430541054734031
private theorem box6980_12_gram78_checked : box6980_12_gram78.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram66_right = true :=
  Tree.checkToFrom_close_eq box6980_12_gram78_run (by decide +kernel)

def box6980_12_gram66 : Tree 12 := .split 14 0x65212170b062b2868270608372512170867370637153765172515031 3 4 (48406508664365) box6980_12_gram67 box6980_12_gram78
private theorem box6980_12_gram66_checked : box6980_12_gram66.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram65_left = true :=
  Tree.checkToFrom_split_eq box6980_12_gram66_run box6980_12_gram66_left_eq box6980_12_gram66_right_eq box6980_12_gram67_checked box6980_12_gram78_checked

private def box6980_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram65_right.bind (run row6980Orientation.signs 8 0x706387537653507271527251217053107063765350727152725121705310706376535072715272512170531050727152725121707063765371527251217053107063765350727152725121707152725121705310706376535072b562725165217152217053107063765350727251217053105072705272515031))).map Grid.toRows)
private def box6980_12_gram79_run0 : Option (Grid 12) := box6980_12_gram79_run0Rows.map Grid.ofRows
private theorem box6980_12_gram79_run0_eq : (box6980_12_gram65_right.bind (run row6980Orientation.signs 8 0x706387537653507271527251217053107063765350727152725121705310706376535072715272512170531050727152725121707063765371527251217053107063765350727152725121707152725121705310706376535072b562725165217152217053107063765350727251217053105072705272515031)) = box6980_12_gram79_run0 := by decide +kernel

private def box6980_12_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram79_run0.bind (run row6980Orientation.signs 8 0x706387537653507271527251217053107063765350727152725121705310706376535072715272512170531050727152725121707063765371527251217053107063765350727152725121707152725121705310706376535072b5627251652171522170531070637653))).map Grid.toRows)
private def box6980_12_gram79_run8 : Option (Grid 12) := box6980_12_gram79_run8Rows.map Grid.ofRows
private theorem box6980_12_gram79_run8_eq : (box6980_12_gram79_run0.bind (run row6980Orientation.signs 8 0x706387537653507271527251217053107063765350727152725121705310706376535072715272512170531050727152725121707063765371527251217053107063765350727152725121707152725121705310706376535072b5627251652171522170531070637653)) = box6980_12_gram79_run8 := by decide +kernel

private def box6980_12_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram79_run8.bind (run row6980Orientation.signs 8 0x706387537653507271527251217053107063765350727152725121705310706376535072715272512170531050727152725121707063765371527251217053107063765350727152725121707152725121705310706376535072))).map Grid.toRows)
private def box6980_12_gram79_run16 : Option (Grid 12) := box6980_12_gram79_run16Rows.map Grid.ofRows
private theorem box6980_12_gram79_run16_eq : (box6980_12_gram79_run8.bind (run row6980Orientation.signs 8 0x706387537653507271527251217053107063765350727152725121705310706376535072715272512170531050727152725121707063765371527251217053107063765350727152725121707152725121705310706376535072)) = box6980_12_gram79_run16 := by decide +kernel

private def box6980_12_gram79_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram79_run16.bind (run row6980Orientation.signs 8 0x7063875376535072715272512170531070637653507271527251217053107063765350727152725121705310507271527251217070637653715272512170531070637653507271527251))).map Grid.toRows)
private def box6980_12_gram79_run24 : Option (Grid 12) := box6980_12_gram79_run24Rows.map Grid.ofRows
private theorem box6980_12_gram79_run24_eq : (box6980_12_gram79_run16.bind (run row6980Orientation.signs 8 0x7063875376535072715272512170531070637653507271527251217053107063765350727152725121705310507271527251217070637653715272512170531070637653507271527251)) = box6980_12_gram79_run24 := by decide +kernel

private def box6980_12_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram79_run24.bind (run row6980Orientation.signs 8 0x70638753765350727152725121705310706376535072715272512170531070637653507271527251217053105072715272512170706376537152))).map Grid.toRows)
private def box6980_12_gram79_run32 : Option (Grid 12) := box6980_12_gram79_run32Rows.map Grid.ofRows
private theorem box6980_12_gram79_run32_eq : (box6980_12_gram79_run24.bind (run row6980Orientation.signs 8 0x70638753765350727152725121705310706376535072715272512170531070637653507271527251217053105072715272512170706376537152)) = box6980_12_gram79_run32 := by decide +kernel

private def box6980_12_gram79_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram79_run32.bind (run row6980Orientation.signs 8 0x706387537653507271527251217053107063765350727152725121705310706376535072715272512170))).map Grid.toRows)
private def box6980_12_gram79_run40 : Option (Grid 12) := box6980_12_gram79_run40Rows.map Grid.ofRows
private theorem box6980_12_gram79_run40_eq : (box6980_12_gram79_run32.bind (run row6980Orientation.signs 8 0x706387537653507271527251217053107063765350727152725121705310706376535072715272512170)) = box6980_12_gram79_run40 := by decide +kernel

private def box6980_12_gram79_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram79_run40.bind (run row6980Orientation.signs 8 0x7063875376535072715272512170531070637653507271527251))).map Grid.toRows)
private def box6980_12_gram79_run48 : Option (Grid 12) := box6980_12_gram79_run48Rows.map Grid.ofRows
private theorem box6980_12_gram79_run48_eq : (box6980_12_gram79_run40.bind (run row6980Orientation.signs 8 0x7063875376535072715272512170531070637653507271527251)) = box6980_12_gram79_run48 := by decide +kernel

private def box6980_12_gram79_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram79_run48.bind (run row6980Orientation.signs 5 0x70638753765350727152))).map Grid.toRows)
private def box6980_12_gram79_run56 : Option (Grid 12) := box6980_12_gram79_run56Rows.map Grid.ofRows
private theorem box6980_12_gram79_run56_eq : (box6980_12_gram79_run48.bind (run row6980Orientation.signs 5 0x70638753765350727152)) = box6980_12_gram79_run56 := by decide +kernel

private theorem box6980_12_gram79_run : box6980_12_gram65_right.bind (run row6980Orientation.signs 61 0x706387537653507271527251217053107063765350727152725121705310706376535072715272512170531050727152725121707063765371527251217053107063765350727152725121707152725121705310706376535072b562725165217152217053107063765350727251217053105072705272515031) = box6980_12_gram79_run56 :=
  run_from_eq row6980Orientation.signs 8 53 0x706387537653507271527251217053107063765350727152725121705310706376535072715272512170531050727152725121707063765371527251217053107063765350727152725121707152725121705310706376535072b562725165217152217053107063765350727251217053105072705272515031 box6980_12_gram79_run0_eq (run_from_eq row6980Orientation.signs 8 45 0x706387537653507271527251217053107063765350727152725121705310706376535072715272512170531050727152725121707063765371527251217053107063765350727152725121707152725121705310706376535072b5627251652171522170531070637653 box6980_12_gram79_run8_eq (run_from_eq row6980Orientation.signs 8 37 0x706387537653507271527251217053107063765350727152725121705310706376535072715272512170531050727152725121707063765371527251217053107063765350727152725121707152725121705310706376535072 box6980_12_gram79_run16_eq (run_from_eq row6980Orientation.signs 8 29 0x7063875376535072715272512170531070637653507271527251217053107063765350727152725121705310507271527251217070637653715272512170531070637653507271527251 box6980_12_gram79_run24_eq (run_from_eq row6980Orientation.signs 8 21 0x70638753765350727152725121705310706376535072715272512170531070637653507271527251217053105072715272512170706376537152 box6980_12_gram79_run32_eq (run_from_eq row6980Orientation.signs 8 13 0x706387537653507271527251217053107063765350727152725121705310706376535072715272512170 box6980_12_gram79_run40_eq (run_from_eq row6980Orientation.signs 8 5 0x7063875376535072715272512170531070637653507271527251 box6980_12_gram79_run48_eq (box6980_12_gram79_run56_eq)))))))

private def box6980_12_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram79_run56 0 0 3 4 (48406508664365) false).map Grid.toRows)
private def box6980_12_gram79_left : Option (Grid 12) := box6980_12_gram79_leftRows.map Grid.ofRows
private theorem box6980_12_gram79_left_eq : splitChild? row6980Orientation.signs box6980_12_gram79_run56 0 0 3 4 (48406508664365) false = box6980_12_gram79_left := by decide +kernel

private def box6980_12_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram79_run56 0 0 3 4 (48406508664365) true).map Grid.toRows)
private def box6980_12_gram79_right : Option (Grid 12) := box6980_12_gram79_rightRows.map Grid.ofRows
private theorem box6980_12_gram79_right_eq : splitChild? row6980Orientation.signs box6980_12_gram79_run56 0 0 3 4 (48406508664365) true = box6980_12_gram79_right := by decide +kernel

private theorem box6980_12_gram80_run : box6980_12_gram79_left.bind (run row6980Orientation.signs 0 0x0) = box6980_12_gram79_left :=
  run_from_zero row6980Orientation.signs 0 box6980_12_gram79_left

private def box6980_12_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram79_left 0 0 1 5 (11210704593911) false).map Grid.toRows)
private def box6980_12_gram80_left : Option (Grid 12) := box6980_12_gram80_leftRows.map Grid.ofRows
private theorem box6980_12_gram80_left_eq : splitChild? row6980Orientation.signs box6980_12_gram79_left 0 0 1 5 (11210704593911) false = box6980_12_gram80_left := by decide +kernel

private def box6980_12_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram79_left 0 0 1 5 (11210704593911) true).map Grid.toRows)
private def box6980_12_gram80_right : Option (Grid 12) := box6980_12_gram80_rightRows.map Grid.ofRows
private theorem box6980_12_gram80_right_eq : splitChild? row6980Orientation.signs box6980_12_gram79_left 0 0 1 5 (11210704593911) true = box6980_12_gram80_right := by decide +kernel

private def box6980_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram80_left.bind (run row6980Orientation.signs 8 0x3210327521755173715221707130705272515031))).map Grid.toRows)
private def box6980_12_gram81_run0 : Option (Grid 12) := box6980_12_gram81_run0Rows.map Grid.ofRows
private theorem box6980_12_gram81_run0_eq : (box6980_12_gram80_left.bind (run row6980Orientation.signs 8 0x3210327521755173715221707130705272515031)) = box6980_12_gram81_run0 := by decide +kernel

private def box6980_12_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram81_run0.bind (run row6980Orientation.signs 2 0x32103275))).map Grid.toRows)
private def box6980_12_gram81_run8 : Option (Grid 12) := box6980_12_gram81_run8Rows.map Grid.ofRows
private theorem box6980_12_gram81_run8_eq : (box6980_12_gram81_run0.bind (run row6980Orientation.signs 2 0x32103275)) = box6980_12_gram81_run8 := by decide +kernel

private theorem box6980_12_gram81_run : box6980_12_gram80_left.bind (run row6980Orientation.signs 10 0x3210327521755173715221707130705272515031) = box6980_12_gram81_run8 :=
  run_from_eq row6980Orientation.signs 8 2 0x3210327521755173715221707130705272515031 box6980_12_gram81_run0_eq (box6980_12_gram81_run8_eq)

def box6980_12_gram81 : Tree 12 := .close 10 0x3210327521755173715221707130705272515031
private theorem box6980_12_gram81_checked : box6980_12_gram81.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram80_left = true :=
  Tree.checkToFrom_close_eq box6980_12_gram81_run (by decide +kernel)

private def box6980_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram80_right.bind (run row6980Orientation.signs 4 0x1073715270525031))).map Grid.toRows)
private def box6980_12_gram82_run0 : Option (Grid 12) := box6980_12_gram82_run0Rows.map Grid.ofRows
private theorem box6980_12_gram82_run0_eq : (box6980_12_gram80_right.bind (run row6980Orientation.signs 4 0x1073715270525031)) = box6980_12_gram82_run0 := by decide +kernel

private theorem box6980_12_gram82_run : box6980_12_gram80_right.bind (run row6980Orientation.signs 4 0x1073715270525031) = box6980_12_gram82_run0 :=
  box6980_12_gram82_run0_eq

def box6980_12_gram82 : Tree 12 := .close 4 0x1073715270525031
private theorem box6980_12_gram82_checked : box6980_12_gram82.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram80_right = true :=
  Tree.checkToFrom_close_eq box6980_12_gram82_run (by decide +kernel)

def box6980_12_gram80 : Tree 12 := .split 0 0x0 1 5 (11210704593911) box6980_12_gram81 box6980_12_gram82
private theorem box6980_12_gram80_checked : box6980_12_gram80.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram79_left = true :=
  Tree.checkToFrom_split_eq box6980_12_gram80_run box6980_12_gram80_left_eq box6980_12_gram80_right_eq box6980_12_gram81_checked box6980_12_gram82_checked

private def box6980_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram79_right.bind (run row6980Orientation.signs 8 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a651645172516521827021705460531064bab586b476875376535072715270526052a571a6516451725165212170531064baa174745361535043507271527052a571a65172516051b47021705310a574a1747063765374535043b0627152725154316521217054105310b2868673547370637653615350727152725160514031827021705310))).map Grid.toRows)
private def box6980_12_gram83_run0 : Option (Grid 12) := box6980_12_gram83_run0Rows.map Grid.ofRows
private theorem box6980_12_gram83_run0_eq : (box6980_12_gram79_right.bind (run row6980Orientation.signs 8 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a651645172516521827021705460531064bab586b476875376535072715270526052a571a6516451725165212170531064baa174745361535043507271527052a571a65172516051b47021705310a574a1747063765374535043b0627152725154316521217054105310b2868673547370637653615350727152725160514031827021705310)) = box6980_12_gram83_run0 := by decide +kernel

private def box6980_12_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram83_run0.bind (run row6980Orientation.signs 8 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a651645172516521827021705460531064bab586b476875376535072715270526052a571a6516451725165212170531064baa174745361535043507271527052a571a65172516051b47021705310a574a1747063765374535043b0627152725154316521217054105310b28686735473706376536153))).map Grid.toRows)
private def box6980_12_gram83_run8 : Option (Grid 12) := box6980_12_gram83_run8Rows.map Grid.ofRows
private theorem box6980_12_gram83_run8_eq : (box6980_12_gram83_run0.bind (run row6980Orientation.signs 8 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a651645172516521827021705460531064bab586b476875376535072715270526052a571a6516451725165212170531064baa174745361535043507271527052a571a65172516051b47021705310a574a1747063765374535043b0627152725154316521217054105310b28686735473706376536153)) = box6980_12_gram83_run8 := by decide +kernel

private def box6980_12_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram83_run8.bind (run row6980Orientation.signs 8 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a651645172516521827021705460531064bab586b476875376535072715270526052a571a6516451725165212170531064baa174745361535043507271527052a571a65172516051b47021705310a574a1747063765374535043b06271527251543165212170))).map Grid.toRows)
private def box6980_12_gram83_run16 : Option (Grid 12) := box6980_12_gram83_run16Rows.map Grid.ofRows
private theorem box6980_12_gram83_run16_eq : (box6980_12_gram83_run8.bind (run row6980Orientation.signs 8 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a651645172516521827021705460531064bab586b476875376535072715270526052a571a6516451725165212170531064baa174745361535043507271527052a571a65172516051b47021705310a574a1747063765374535043b06271527251543165212170)) = box6980_12_gram83_run16 := by decide +kernel

private def box6980_12_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram83_run16.bind (run row6980Orientation.signs 8 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a651645172516521827021705460531064bab586b476875376535072715270526052a571a6516451725165212170531064baa174745361535043507271527052a571a65172516051b47021705310a574a17470637653))).map Grid.toRows)
private def box6980_12_gram83_run24 : Option (Grid 12) := box6980_12_gram83_run24Rows.map Grid.ofRows
private theorem box6980_12_gram83_run24_eq : (box6980_12_gram83_run16.bind (run row6980Orientation.signs 8 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a651645172516521827021705460531064bab586b476875376535072715270526052a571a6516451725165212170531064baa174745361535043507271527052a571a65172516051b47021705310a574a17470637653)) = box6980_12_gram83_run24 := by decide +kernel

private def box6980_12_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram83_run24.bind (run row6980Orientation.signs 8 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a651645172516521827021705460531064bab586b476875376535072715270526052a571a6516451725165212170531064baa174745361535043507271527052a571a6517251))).map Grid.toRows)
private def box6980_12_gram83_run32 : Option (Grid 12) := box6980_12_gram83_run32Rows.map Grid.ofRows
private theorem box6980_12_gram83_run32_eq : (box6980_12_gram83_run24.bind (run row6980Orientation.signs 8 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a651645172516521827021705460531064bab586b476875376535072715270526052a571a6516451725165212170531064baa174745361535043507271527052a571a6517251)) = box6980_12_gram83_run32 := by decide +kernel

private def box6980_12_gram83_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram83_run32.bind (run row6980Orientation.signs 8 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a651645172516521827021705460531064bab586b476875376535072715270526052a571a6516451725165212170531064baa1747453))).map Grid.toRows)
private def box6980_12_gram83_run40 : Option (Grid 12) := box6980_12_gram83_run40Rows.map Grid.ofRows
private theorem box6980_12_gram83_run40_eq : (box6980_12_gram83_run32.bind (run row6980Orientation.signs 8 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a651645172516521827021705460531064bab586b476875376535072715270526052a571a6516451725165212170531064baa1747453)) = box6980_12_gram83_run40 := by decide +kernel

private def box6980_12_gram83_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram83_run40.bind (run row6980Orientation.signs 8 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a651645172516521827021705460531064bab586b476875376535072715270526052a571a651))).map Grid.toRows)
private def box6980_12_gram83_run48 : Option (Grid 12) := box6980_12_gram83_run48Rows.map Grid.ofRows
private theorem box6980_12_gram83_run48_eq : (box6980_12_gram83_run40.bind (run row6980Orientation.signs 8 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a651645172516521827021705460531064bab586b476875376535072715270526052a571a651)) = box6980_12_gram83_run48 := by decide +kernel

private def box6980_12_gram83_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram83_run48.bind (run row6980Orientation.signs 8 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a651645172516521827021705460531064bab586b476))).map Grid.toRows)
private def box6980_12_gram83_run56 : Option (Grid 12) := box6980_12_gram83_run56Rows.map Grid.ofRows
private theorem box6980_12_gram83_run56_eq : (box6980_12_gram83_run48.bind (run row6980Orientation.signs 8 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a651645172516521827021705460531064bab586b476)) = box6980_12_gram83_run56 := by decide +kernel

private def box6980_12_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram83_run56.bind (run row6980Orientation.signs 8 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a65164517251))).map Grid.toRows)
private def box6980_12_gram83_run64 : Option (Grid 12) := box6980_12_gram83_run64Rows.map Grid.ofRows
private theorem box6980_12_gram83_run64_eq : (box6980_12_gram83_run56.bind (run row6980Orientation.signs 8 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a65164517251)) = box6980_12_gram83_run64 := by decide +kernel

private def box6980_12_gram83_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram83_run64.bind (run row6980Orientation.signs 8 0x10535043405251425042546142616451425165415421217064ba429892858275b46584655374956461548673))).map Grid.toRows)
private def box6980_12_gram83_run72 : Option (Grid 12) := box6980_12_gram83_run72Rows.map Grid.ofRows
private theorem box6980_12_gram83_run72_eq : (box6980_12_gram83_run64.bind (run row6980Orientation.signs 8 0x10535043405251425042546142616451425165415421217064ba429892858275b46584655374956461548673)) = box6980_12_gram83_run72 := by decide +kernel

private def box6980_12_gram83_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram83_run72.bind (run row6980Orientation.signs 8 0x10535043405251425042546142616451425165415421217064ba4298))).map Grid.toRows)
private def box6980_12_gram83_run80 : Option (Grid 12) := box6980_12_gram83_run80Rows.map Grid.ofRows
private theorem box6980_12_gram83_run80_eq : (box6980_12_gram83_run72.bind (run row6980Orientation.signs 8 0x10535043405251425042546142616451425165415421217064ba4298)) = box6980_12_gram83_run80 := by decide +kernel

private def box6980_12_gram83_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram83_run80.bind (run row6980Orientation.signs 6 0x105350434052514250425461))).map Grid.toRows)
private def box6980_12_gram83_run88 : Option (Grid 12) := box6980_12_gram83_run88Rows.map Grid.ofRows
private theorem box6980_12_gram83_run88_eq : (box6980_12_gram83_run80.bind (run row6980Orientation.signs 6 0x105350434052514250425461)) = box6980_12_gram83_run88 := by decide +kernel

private theorem box6980_12_gram83_run : box6980_12_gram79_right.bind (run row6980Orientation.signs 94 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a651645172516521827021705460531064bab586b476875376535072715270526052a571a6516451725165212170531064baa174745361535043507271527052a571a65172516051b47021705310a574a1747063765374535043b0627152725154316521217054105310b2868673547370637653615350727152725160514031827021705310) = box6980_12_gram83_run88 :=
  run_from_eq row6980Orientation.signs 8 86 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a651645172516521827021705460531064bab586b476875376535072715270526052a571a6516451725165212170531064baa174745361535043507271527052a571a65172516051b47021705310a574a1747063765374535043b0627152725154316521217054105310b2868673547370637653615350727152725160514031827021705310 box6980_12_gram83_run0_eq (run_from_eq row6980Orientation.signs 8 78 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a651645172516521827021705460531064bab586b476875376535072715270526052a571a6516451725165212170531064baa174745361535043507271527052a571a65172516051b47021705310a574a1747063765374535043b0627152725154316521217054105310b28686735473706376536153 box6980_12_gram83_run8_eq (run_from_eq row6980Orientation.signs 8 70 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a651645172516521827021705460531064bab586b476875376535072715270526052a571a6516451725165212170531064baa174745361535043507271527052a571a65172516051b47021705310a574a1747063765374535043b06271527251543165212170 box6980_12_gram83_run16_eq (run_from_eq row6980Orientation.signs 8 62 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a651645172516521827021705460531064bab586b476875376535072715270526052a571a6516451725165212170531064baa174745361535043507271527052a571a65172516051b47021705310a574a17470637653 box6980_12_gram83_run24_eq (run_from_eq row6980Orientation.signs 8 54 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a651645172516521827021705460531064bab586b476875376535072715270526052a571a6516451725165212170531064baa174745361535043507271527052a571a6517251 box6980_12_gram83_run32_eq (run_from_eq row6980Orientation.signs 8 46 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a651645172516521827021705460531064bab586b476875376535072715270526052a571a6516451725165212170531064baa1747453 box6980_12_gram83_run40_eq (run_from_eq row6980Orientation.signs 8 38 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a651645172516521827021705460531064bab586b476875376535072715270526052a571a651 box6980_12_gram83_run48_eq (run_from_eq row6980Orientation.signs 8 30 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a651645172516521827021705460531064bab586b476 box6980_12_gram83_run56_eq (run_from_eq row6980Orientation.signs 8 22 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a65164517251 box6980_12_gram83_run64_eq (run_from_eq row6980Orientation.signs 8 14 0x10535043405251425042546142616451425165415421217064ba429892858275b46584655374956461548673 box6980_12_gram83_run72_eq (run_from_eq row6980Orientation.signs 8 6 0x10535043405251425042546142616451425165415421217064ba4298 box6980_12_gram83_run80_eq (box6980_12_gram83_run88_eq)))))))))))

def box6980_12_gram83 : Tree 12 := .close 94 0x10535043405251425042546142616451425165415421217064ba429892858275b4658465537495646154867384735463875376535461a651645172516521827021705460531064bab586b476875376535072715270526052a571a6516451725165212170531064baa174745361535043507271527052a571a65172516051b47021705310a574a1747063765374535043b0627152725154316521217054105310b2868673547370637653615350727152725160514031827021705310
private theorem box6980_12_gram83_checked : box6980_12_gram83.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram79_right = true :=
  Tree.checkToFrom_close_eq box6980_12_gram83_run (by decide +kernel)

def box6980_12_gram79 : Tree 12 := .split 61 0x706387537653507271527251217053107063765350727152725121705310706376535072715272512170531050727152725121707063765371527251217053107063765350727152725121707152725121705310706376535072b562725165217152217053107063765350727251217053105072705272515031 3 4 (48406508664365) box6980_12_gram80 box6980_12_gram83
private theorem box6980_12_gram79_checked : box6980_12_gram79.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram65_right = true :=
  Tree.checkToFrom_split_eq box6980_12_gram79_run box6980_12_gram79_left_eq box6980_12_gram79_right_eq box6980_12_gram80_checked box6980_12_gram83_checked

def box6980_12_gram65 : Tree 12 := .split 0 0x0 1 5 (-3900895866652) box6980_12_gram66 box6980_12_gram79
private theorem box6980_12_gram65_checked : box6980_12_gram65.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram64_left = true :=
  Tree.checkToFrom_split_eq box6980_12_gram65_run box6980_12_gram65_left_eq box6980_12_gram65_right_eq box6980_12_gram66_checked box6980_12_gram79_checked

private def box6980_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram64_right.bind (run row6980Orientation.signs 8 0x64bab4766473765374537643a651645143516521b470a5745374a1745473745351437043b062435154315387b28654836083867354738753843140318270))).map Grid.toRows)
private def box6980_12_gram84_run0 : Option (Grid 12) := box6980_12_gram84_run0Rows.map Grid.ofRows
private theorem box6980_12_gram84_run0_eq : (box6980_12_gram64_right.bind (run row6980Orientation.signs 8 0x64bab4766473765374537643a651645143516521b470a5745374a1745473745351437043b062435154315387b28654836083867354738753843140318270)) = box6980_12_gram84_run0 := by decide +kernel

private def box6980_12_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram84_run0.bind (run row6980Orientation.signs 8 0x64bab4766473765374537643a651645143516521b470a5745374a1745473745351437043b062435154315387b286))).map Grid.toRows)
private def box6980_12_gram84_run8 : Option (Grid 12) := box6980_12_gram84_run8Rows.map Grid.ofRows
private theorem box6980_12_gram84_run8_eq : (box6980_12_gram84_run0.bind (run row6980Orientation.signs 8 0x64bab4766473765374537643a651645143516521b470a5745374a1745473745351437043b062435154315387b286)) = box6980_12_gram84_run8 := by decide +kernel

private def box6980_12_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram84_run8.bind (run row6980Orientation.signs 8 0x64bab4766473765374537643a651645143516521b470a5745374a1745473))).map Grid.toRows)
private def box6980_12_gram84_run16 : Option (Grid 12) := box6980_12_gram84_run16Rows.map Grid.ofRows
private theorem box6980_12_gram84_run16_eq : (box6980_12_gram84_run8.bind (run row6980Orientation.signs 8 0x64bab4766473765374537643a651645143516521b470a5745374a1745473)) = box6980_12_gram84_run16 := by decide +kernel

private def box6980_12_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram84_run16.bind (run row6980Orientation.signs 7 0x64bab4766473765374537643a651))).map Grid.toRows)
private def box6980_12_gram84_run24 : Option (Grid 12) := box6980_12_gram84_run24Rows.map Grid.ofRows
private theorem box6980_12_gram84_run24_eq : (box6980_12_gram84_run16.bind (run row6980Orientation.signs 7 0x64bab4766473765374537643a651)) = box6980_12_gram84_run24 := by decide +kernel

private theorem box6980_12_gram84_run : box6980_12_gram64_right.bind (run row6980Orientation.signs 31 0x64bab4766473765374537643a651645143516521b470a5745374a1745473745351437043b062435154315387b28654836083867354738753843140318270) = box6980_12_gram84_run24 :=
  run_from_eq row6980Orientation.signs 8 23 0x64bab4766473765374537643a651645143516521b470a5745374a1745473745351437043b062435154315387b28654836083867354738753843140318270 box6980_12_gram84_run0_eq (run_from_eq row6980Orientation.signs 8 15 0x64bab4766473765374537643a651645143516521b470a5745374a1745473745351437043b062435154315387b286 box6980_12_gram84_run8_eq (run_from_eq row6980Orientation.signs 8 7 0x64bab4766473765374537643a651645143516521b470a5745374a1745473 box6980_12_gram84_run16_eq (box6980_12_gram84_run24_eq)))

def box6980_12_gram84 : Tree 12 := .close 31 0x64bab4766473765374537643a651645143516521b470a5745374a1745473745351437043b062435154315387b28654836083867354738753843140318270
private theorem box6980_12_gram84_checked : box6980_12_gram84.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram64_right = true :=
  Tree.checkToFrom_close_eq box6980_12_gram84_run (by decide +kernel)

def box6980_12_gram64 : Tree 12 := .split 11 0x72858265816370637653652182705387867370638753 3 4 (70224855844273) box6980_12_gram65 box6980_12_gram84
theorem box6980_12_gram64_checked : box6980_12_gram64.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box6980_12_gram64_run box6980_12_gram64_left_eq box6980_12_gram64_right_eq box6980_12_gram65_checked box6980_12_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
