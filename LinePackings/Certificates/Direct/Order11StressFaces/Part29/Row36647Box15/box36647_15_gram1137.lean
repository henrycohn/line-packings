module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1113_right.bind (run row36647Orientation.signs 2 0x86549154))).map Grid.toRows)
private def box36647_15_gram1137_run0 : Option (Grid 11) := box36647_15_gram1137_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1137_run0_eq : (box36647_15_gram1113_right.bind (run row36647Orientation.signs 2 0x86549154)) = box36647_15_gram1137_run0 := by decide +kernel

private theorem box36647_15_gram1137_run : box36647_15_gram1113_right.bind (run row36647Orientation.signs 2 0x86549154) = box36647_15_gram1137_run0 :=
  box36647_15_gram1137_run0_eq

private def box36647_15_gram1137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1137_run0 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram1137_left : Option (Grid 11) := box36647_15_gram1137_leftRows.map Grid.ofRows
private theorem box36647_15_gram1137_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1137_run0 0 0 4 6 (-188816934543098) false = box36647_15_gram1137_left := by decide +kernel

private def box36647_15_gram1137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1137_run0 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram1137_right : Option (Grid 11) := box36647_15_gram1137_rightRows.map Grid.ofRows
private theorem box36647_15_gram1137_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1137_run0 0 0 4 6 (-188816934543098) true = box36647_15_gram1137_right := by decide +kernel

private def box36647_15_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1137_left.bind (run row36647Orientation.signs 8 0x905121a661845042425181a921a9a964915442a6a496a465986495648654))).map Grid.toRows)
private def box36647_15_gram1138_run0 : Option (Grid 11) := box36647_15_gram1138_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1138_run0_eq : (box36647_15_gram1137_left.bind (run row36647Orientation.signs 8 0x905121a661845042425181a921a9a964915442a6a496a465986495648654)) = box36647_15_gram1138_run0 := by decide +kernel

private def box36647_15_gram1138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1138_run0.bind (run row36647Orientation.signs 7 0x905121a661845042425181a921a9))).map Grid.toRows)
private def box36647_15_gram1138_run8 : Option (Grid 11) := box36647_15_gram1138_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1138_run8_eq : (box36647_15_gram1138_run0.bind (run row36647Orientation.signs 7 0x905121a661845042425181a921a9)) = box36647_15_gram1138_run8 := by decide +kernel

private theorem box36647_15_gram1138_run : box36647_15_gram1137_left.bind (run row36647Orientation.signs 15 0x905121a661845042425181a921a9a964915442a6a496a465986495648654) = box36647_15_gram1138_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x905121a661845042425181a921a9a964915442a6a496a465986495648654 box36647_15_gram1138_run0_eq (box36647_15_gram1138_run8_eq)

private def box36647_15_gram1138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1138_run8 0 0 5 6 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram1138_left : Option (Grid 11) := box36647_15_gram1138_leftRows.map Grid.ofRows
private theorem box36647_15_gram1138_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1138_run8 0 0 5 6 (66030530111298) false = box36647_15_gram1138_left := by decide +kernel

private def box36647_15_gram1138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1138_run8 0 0 5 6 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram1138_right : Option (Grid 11) := box36647_15_gram1138_rightRows.map Grid.ofRows
private theorem box36647_15_gram1138_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1138_run8 0 0 5 6 (66030530111298) true = box36647_15_gram1138_right := by decide +kernel

private def box36647_15_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1138_left.bind (run row36647Orientation.signs 3 0x92a6a2656152))).map Grid.toRows)
private def box36647_15_gram1139_run0 : Option (Grid 11) := box36647_15_gram1139_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1139_run0_eq : (box36647_15_gram1138_left.bind (run row36647Orientation.signs 3 0x92a6a2656152)) = box36647_15_gram1139_run0 := by decide +kernel

private theorem box36647_15_gram1139_run : box36647_15_gram1138_left.bind (run row36647Orientation.signs 3 0x92a6a2656152) = box36647_15_gram1139_run0 :=
  box36647_15_gram1139_run0_eq

private def box36647_15_gram1139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1139_run0 0 0 4 5 (121284412105608) false).map Grid.toRows)
private def box36647_15_gram1139_left : Option (Grid 11) := box36647_15_gram1139_leftRows.map Grid.ofRows
private theorem box36647_15_gram1139_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1139_run0 0 0 4 5 (121284412105608) false = box36647_15_gram1139_left := by decide +kernel

private def box36647_15_gram1139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1139_run0 0 0 4 5 (121284412105608) true).map Grid.toRows)
private def box36647_15_gram1139_right : Option (Grid 11) := box36647_15_gram1139_rightRows.map Grid.ofRows
private theorem box36647_15_gram1139_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1139_run0 0 0 4 5 (121284412105608) true = box36647_15_gram1139_right := by decide +kernel

private def box36647_15_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1139_left.bind (run row36647Orientation.signs 8 0x92a690a1a9619154a06260525042405150214265a1652165956461544251))).map Grid.toRows)
private def box36647_15_gram1140_run0 : Option (Grid 11) := box36647_15_gram1140_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1140_run0_eq : (box36647_15_gram1139_left.bind (run row36647Orientation.signs 8 0x92a690a1a9619154a06260525042405150214265a1652165956461544251)) = box36647_15_gram1140_run0 := by decide +kernel

private def box36647_15_gram1140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1140_run0.bind (run row36647Orientation.signs 7 0x92a690a1a9619154a06260525042))).map Grid.toRows)
private def box36647_15_gram1140_run8 : Option (Grid 11) := box36647_15_gram1140_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1140_run8_eq : (box36647_15_gram1140_run0.bind (run row36647Orientation.signs 7 0x92a690a1a9619154a06260525042)) = box36647_15_gram1140_run8 := by decide +kernel

private theorem box36647_15_gram1140_run : box36647_15_gram1139_left.bind (run row36647Orientation.signs 15 0x92a690a1a9619154a06260525042405150214265a1652165956461544251) = box36647_15_gram1140_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x92a690a1a9619154a06260525042405150214265a1652165956461544251 box36647_15_gram1140_run0_eq (box36647_15_gram1140_run8_eq)

private def box36647_15_gram1140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1140_run8 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram1140_left : Option (Grid 11) := box36647_15_gram1140_leftRows.map Grid.ofRows
private theorem box36647_15_gram1140_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1140_run8 0 0 4 6 (-194956254764688) false = box36647_15_gram1140_left := by decide +kernel

private def box36647_15_gram1140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1140_run8 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram1140_right : Option (Grid 11) := box36647_15_gram1140_rightRows.map Grid.ofRows
private theorem box36647_15_gram1140_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1140_run8 0 0 4 6 (-194956254764688) true = box36647_15_gram1140_right := by decide +kernel

private def box36647_15_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1140_left.bind (run row36647Orientation.signs 8 0x40a880738742a0427042824082a940a8986480738742a042804270424051502186a982a980a9a4967495a4652165986495646154))).map Grid.toRows)
private def box36647_15_gram1141_run0 : Option (Grid 11) := box36647_15_gram1141_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1141_run0_eq : (box36647_15_gram1140_left.bind (run row36647Orientation.signs 8 0x40a880738742a0427042824082a940a8986480738742a042804270424051502186a982a980a9a4967495a4652165986495646154)) = box36647_15_gram1141_run0 := by decide +kernel

private def box36647_15_gram1141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1141_run0.bind (run row36647Orientation.signs 8 0x40a880738742a0427042824082a940a8986480738742a042804270424051502186a982a9))).map Grid.toRows)
private def box36647_15_gram1141_run8 : Option (Grid 11) := box36647_15_gram1141_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1141_run8_eq : (box36647_15_gram1141_run0.bind (run row36647Orientation.signs 8 0x40a880738742a0427042824082a940a8986480738742a042804270424051502186a982a9)) = box36647_15_gram1141_run8 := by decide +kernel

private def box36647_15_gram1141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1141_run8.bind (run row36647Orientation.signs 8 0x40a880738742a0427042824082a940a898648073))).map Grid.toRows)
private def box36647_15_gram1141_run16 : Option (Grid 11) := box36647_15_gram1141_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1141_run16_eq : (box36647_15_gram1141_run8.bind (run row36647Orientation.signs 8 0x40a880738742a0427042824082a940a898648073)) = box36647_15_gram1141_run16 := by decide +kernel

private def box36647_15_gram1141_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1141_run16.bind (run row36647Orientation.signs 2 0x40a88073))).map Grid.toRows)
private def box36647_15_gram1141_run24 : Option (Grid 11) := box36647_15_gram1141_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1141_run24_eq : (box36647_15_gram1141_run16.bind (run row36647Orientation.signs 2 0x40a88073)) = box36647_15_gram1141_run24 := by decide +kernel

private theorem box36647_15_gram1141_run : box36647_15_gram1140_left.bind (run row36647Orientation.signs 26 0x40a880738742a0427042824082a940a8986480738742a042804270424051502186a982a980a9a4967495a4652165986495646154) = box36647_15_gram1141_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x40a880738742a0427042824082a940a8986480738742a042804270424051502186a982a980a9a4967495a4652165986495646154 box36647_15_gram1141_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x40a880738742a0427042824082a940a8986480738742a042804270424051502186a982a9 box36647_15_gram1141_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x40a880738742a0427042824082a940a898648073 box36647_15_gram1141_run16_eq (box36647_15_gram1141_run24_eq)))

def box36647_15_gram1141 : Tree 11 := .close 26 0x40a880738742a0427042824082a940a8986480738742a042804270424051502186a982a980a9a4967495a4652165986495646154
private theorem box36647_15_gram1141_checked : box36647_15_gram1141.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1140_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1141_run (by decide +kernel)

private def box36647_15_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1140_right.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a97495a46542659564))).map Grid.toRows)
private def box36647_15_gram1142_run0 : Option (Grid 11) := box36647_15_gram1142_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1142_run0_eq : (box36647_15_gram1140_right.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a97495a46542659564)) = box36647_15_gram1142_run0 := by decide +kernel

private def box36647_15_gram1142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1142_run0.bind (run row36647Orientation.signs 4 0x40a8a08480738742))).map Grid.toRows)
private def box36647_15_gram1142_run8 : Option (Grid 11) := box36647_15_gram1142_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1142_run8_eq : (box36647_15_gram1142_run0.bind (run row36647Orientation.signs 4 0x40a8a08480738742)) = box36647_15_gram1142_run8 := by decide +kernel

private theorem box36647_15_gram1142_run : box36647_15_gram1140_right.bind (run row36647Orientation.signs 12 0x40a8a08480738742a0427042405182a97495a46542659564) = box36647_15_gram1142_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x40a8a08480738742a0427042405182a97495a46542659564 box36647_15_gram1142_run0_eq (box36647_15_gram1142_run8_eq)

def box36647_15_gram1142 : Tree 11 := .close 12 0x40a8a08480738742a0427042405182a97495a46542659564
private theorem box36647_15_gram1142_checked : box36647_15_gram1142.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1140_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1142_run (by decide +kernel)

def box36647_15_gram1140 : Tree 11 := .split 15 0x92a690a1a9619154a06260525042405150214265a1652165956461544251 4 6 (-194956254764688) box36647_15_gram1141 box36647_15_gram1142
private theorem box36647_15_gram1140_checked : box36647_15_gram1140.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1139_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1140_run box36647_15_gram1140_left_eq box36647_15_gram1140_right_eq box36647_15_gram1141_checked box36647_15_gram1142_checked

private def box36647_15_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1139_right.bind (run row36647Orientation.signs 8 0x54324351312032105397317693a4a3846384438263724372a34231203210437231723120321082a9317672a5a765746571659864637276913120321086a9317672a5a76571659864637276913270312086a972a5a7657165704276914051327092a67165704250427691a9614051915471547492a791a961502174957195a46574654265a1652165956482549154615450424251))).map Grid.toRows)
private def box36647_15_gram1143_run0 : Option (Grid 11) := box36647_15_gram1143_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1143_run0_eq : (box36647_15_gram1139_right.bind (run row36647Orientation.signs 8 0x54324351312032105397317693a4a3846384438263724372a34231203210437231723120321082a9317672a5a765746571659864637276913120321086a9317672a5a76571659864637276913270312086a972a5a7657165704276914051327092a67165704250427691a9614051915471547492a791a961502174957195a46574654265a1652165956482549154615450424251)) = box36647_15_gram1143_run0 := by decide +kernel

private def box36647_15_gram1143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1143_run0.bind (run row36647Orientation.signs 8 0x54324351312032105397317693a4a3846384438263724372a34231203210437231723120321082a9317672a5a765746571659864637276913120321086a9317672a5a76571659864637276913270312086a972a5a7657165704276914051327092a67165704250427691a9614051915471547492a791a961502174957195a46574654265))).map Grid.toRows)
private def box36647_15_gram1143_run8 : Option (Grid 11) := box36647_15_gram1143_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1143_run8_eq : (box36647_15_gram1143_run0.bind (run row36647Orientation.signs 8 0x54324351312032105397317693a4a3846384438263724372a34231203210437231723120321082a9317672a5a765746571659864637276913120321086a9317672a5a76571659864637276913270312086a972a5a7657165704276914051327092a67165704250427691a9614051915471547492a791a961502174957195a46574654265)) = box36647_15_gram1143_run8 := by decide +kernel

private def box36647_15_gram1143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1143_run8.bind (run row36647Orientation.signs 8 0x54324351312032105397317693a4a3846384438263724372a34231203210437231723120321082a9317672a5a765746571659864637276913120321086a9317672a5a76571659864637276913270312086a972a5a7657165704276914051327092a67165704250427691a9614051915471547492))).map Grid.toRows)
private def box36647_15_gram1143_run16 : Option (Grid 11) := box36647_15_gram1143_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1143_run16_eq : (box36647_15_gram1143_run8.bind (run row36647Orientation.signs 8 0x54324351312032105397317693a4a3846384438263724372a34231203210437231723120321082a9317672a5a765746571659864637276913120321086a9317672a5a76571659864637276913270312086a972a5a7657165704276914051327092a67165704250427691a9614051915471547492)) = box36647_15_gram1143_run16 := by decide +kernel

private def box36647_15_gram1143_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1143_run16.bind (run row36647Orientation.signs 8 0x54324351312032105397317693a4a3846384438263724372a34231203210437231723120321082a9317672a5a765746571659864637276913120321086a9317672a5a76571659864637276913270312086a972a5a7657165704276914051327092a67165))).map Grid.toRows)
private def box36647_15_gram1143_run24 : Option (Grid 11) := box36647_15_gram1143_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1143_run24_eq : (box36647_15_gram1143_run16.bind (run row36647Orientation.signs 8 0x54324351312032105397317693a4a3846384438263724372a34231203210437231723120321082a9317672a5a765746571659864637276913120321086a9317672a5a76571659864637276913270312086a972a5a7657165704276914051327092a67165)) = box36647_15_gram1143_run24 := by decide +kernel

private def box36647_15_gram1143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1143_run24.bind (run row36647Orientation.signs 8 0x54324351312032105397317693a4a3846384438263724372a34231203210437231723120321082a9317672a5a765746571659864637276913120321086a9317672a5a76571659864637276913270312086a972a5))).map Grid.toRows)
private def box36647_15_gram1143_run32 : Option (Grid 11) := box36647_15_gram1143_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1143_run32_eq : (box36647_15_gram1143_run24.bind (run row36647Orientation.signs 8 0x54324351312032105397317693a4a3846384438263724372a34231203210437231723120321082a9317672a5a765746571659864637276913120321086a9317672a5a76571659864637276913270312086a972a5)) = box36647_15_gram1143_run32 := by decide +kernel

private def box36647_15_gram1143_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1143_run32.bind (run row36647Orientation.signs 8 0x54324351312032105397317693a4a3846384438263724372a34231203210437231723120321082a9317672a5a765746571659864637276913120321086a9317672a5a765))).map Grid.toRows)
private def box36647_15_gram1143_run40 : Option (Grid 11) := box36647_15_gram1143_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1143_run40_eq : (box36647_15_gram1143_run32.bind (run row36647Orientation.signs 8 0x54324351312032105397317693a4a3846384438263724372a34231203210437231723120321082a9317672a5a765746571659864637276913120321086a9317672a5a765)) = box36647_15_gram1143_run40 := by decide +kernel

private def box36647_15_gram1143_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1143_run40.bind (run row36647Orientation.signs 8 0x54324351312032105397317693a4a3846384438263724372a34231203210437231723120321082a9317672a5a765746571659864))).map Grid.toRows)
private def box36647_15_gram1143_run48 : Option (Grid 11) := box36647_15_gram1143_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1143_run48_eq : (box36647_15_gram1143_run40.bind (run row36647Orientation.signs 8 0x54324351312032105397317693a4a3846384438263724372a34231203210437231723120321082a9317672a5a765746571659864)) = box36647_15_gram1143_run48 := by decide +kernel

private def box36647_15_gram1143_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1143_run48.bind (run row36647Orientation.signs 8 0x54324351312032105397317693a4a3846384438263724372a34231203210437231723120))).map Grid.toRows)
private def box36647_15_gram1143_run56 : Option (Grid 11) := box36647_15_gram1143_run56Rows.map Grid.ofRows
private theorem box36647_15_gram1143_run56_eq : (box36647_15_gram1143_run48.bind (run row36647Orientation.signs 8 0x54324351312032105397317693a4a3846384438263724372a34231203210437231723120)) = box36647_15_gram1143_run56 := by decide +kernel

private def box36647_15_gram1143_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1143_run56.bind (run row36647Orientation.signs 8 0x54324351312032105397317693a4a38463844382))).map Grid.toRows)
private def box36647_15_gram1143_run64 : Option (Grid 11) := box36647_15_gram1143_run64Rows.map Grid.ofRows
private theorem box36647_15_gram1143_run64_eq : (box36647_15_gram1143_run56.bind (run row36647Orientation.signs 8 0x54324351312032105397317693a4a38463844382)) = box36647_15_gram1143_run64 := by decide +kernel

private def box36647_15_gram1143_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1143_run64.bind (run row36647Orientation.signs 2 0x54324351))).map Grid.toRows)
private def box36647_15_gram1143_run72 : Option (Grid 11) := box36647_15_gram1143_run72Rows.map Grid.ofRows
private theorem box36647_15_gram1143_run72_eq : (box36647_15_gram1143_run64.bind (run row36647Orientation.signs 2 0x54324351)) = box36647_15_gram1143_run72 := by decide +kernel

private theorem box36647_15_gram1143_run : box36647_15_gram1139_right.bind (run row36647Orientation.signs 74 0x54324351312032105397317693a4a3846384438263724372a34231203210437231723120321082a9317672a5a765746571659864637276913120321086a9317672a5a76571659864637276913270312086a972a5a7657165704276914051327092a67165704250427691a9614051915471547492a791a961502174957195a46574654265a1652165956482549154615450424251) = box36647_15_gram1143_run72 :=
  run_from_eq row36647Orientation.signs 8 66 0x54324351312032105397317693a4a3846384438263724372a34231203210437231723120321082a9317672a5a765746571659864637276913120321086a9317672a5a76571659864637276913270312086a972a5a7657165704276914051327092a67165704250427691a9614051915471547492a791a961502174957195a46574654265a1652165956482549154615450424251 box36647_15_gram1143_run0_eq (run_from_eq row36647Orientation.signs 8 58 0x54324351312032105397317693a4a3846384438263724372a34231203210437231723120321082a9317672a5a765746571659864637276913120321086a9317672a5a76571659864637276913270312086a972a5a7657165704276914051327092a67165704250427691a9614051915471547492a791a961502174957195a46574654265 box36647_15_gram1143_run8_eq (run_from_eq row36647Orientation.signs 8 50 0x54324351312032105397317693a4a3846384438263724372a34231203210437231723120321082a9317672a5a765746571659864637276913120321086a9317672a5a76571659864637276913270312086a972a5a7657165704276914051327092a67165704250427691a9614051915471547492 box36647_15_gram1143_run16_eq (run_from_eq row36647Orientation.signs 8 42 0x54324351312032105397317693a4a3846384438263724372a34231203210437231723120321082a9317672a5a765746571659864637276913120321086a9317672a5a76571659864637276913270312086a972a5a7657165704276914051327092a67165 box36647_15_gram1143_run24_eq (run_from_eq row36647Orientation.signs 8 34 0x54324351312032105397317693a4a3846384438263724372a34231203210437231723120321082a9317672a5a765746571659864637276913120321086a9317672a5a76571659864637276913270312086a972a5 box36647_15_gram1143_run32_eq (run_from_eq row36647Orientation.signs 8 26 0x54324351312032105397317693a4a3846384438263724372a34231203210437231723120321082a9317672a5a765746571659864637276913120321086a9317672a5a765 box36647_15_gram1143_run40_eq (run_from_eq row36647Orientation.signs 8 18 0x54324351312032105397317693a4a3846384438263724372a34231203210437231723120321082a9317672a5a765746571659864 box36647_15_gram1143_run48_eq (run_from_eq row36647Orientation.signs 8 10 0x54324351312032105397317693a4a3846384438263724372a34231203210437231723120 box36647_15_gram1143_run56_eq (run_from_eq row36647Orientation.signs 8 2 0x54324351312032105397317693a4a38463844382 box36647_15_gram1143_run64_eq (box36647_15_gram1143_run72_eq)))))))))

def box36647_15_gram1143 : Tree 11 := .close 74 0x54324351312032105397317693a4a3846384438263724372a34231203210437231723120321082a9317672a5a765746571659864637276913120321086a9317672a5a76571659864637276913270312086a972a5a7657165704276914051327092a67165704250427691a9614051915471547492a791a961502174957195a46574654265a1652165956482549154615450424251
private theorem box36647_15_gram1143_checked : box36647_15_gram1143.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1139_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1143_run (by decide +kernel)

def box36647_15_gram1139 : Tree 11 := .split 3 0x92a6a2656152 4 5 (121284412105608) box36647_15_gram1140 box36647_15_gram1143
private theorem box36647_15_gram1139_checked : box36647_15_gram1139.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1138_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1139_run box36647_15_gram1139_left_eq box36647_15_gram1139_right_eq box36647_15_gram1140_checked box36647_15_gram1143_checked

private def box36647_15_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1138_right.bind (run row36647Orientation.signs 5 0x76947465a26595646152))).map Grid.toRows)
private def box36647_15_gram1144_run0 : Option (Grid 11) := box36647_15_gram1144_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1144_run0_eq : (box36647_15_gram1138_right.bind (run row36647Orientation.signs 5 0x76947465a26595646152)) = box36647_15_gram1144_run0 := by decide +kernel

private theorem box36647_15_gram1144_run : box36647_15_gram1138_right.bind (run row36647Orientation.signs 5 0x76947465a26595646152) = box36647_15_gram1144_run0 :=
  box36647_15_gram1144_run0_eq

private def box36647_15_gram1144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1144_run0 0 0 4 5 (121284412105608) false).map Grid.toRows)
private def box36647_15_gram1144_left : Option (Grid 11) := box36647_15_gram1144_leftRows.map Grid.ofRows
private theorem box36647_15_gram1144_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1144_run0 0 0 4 5 (121284412105608) false = box36647_15_gram1144_left := by decide +kernel

private def box36647_15_gram1144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1144_run0 0 0 4 5 (121284412105608) true).map Grid.toRows)
private def box36647_15_gram1144_right : Option (Grid 11) := box36647_15_gram1144_rightRows.map Grid.ofRows
private theorem box36647_15_gram1144_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1144_run0 0 0 4 5 (121284412105608) true = box36647_15_gram1144_right := by decide +kernel

private def box36647_15_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1144_left.bind (run row36647Orientation.signs 8 0x86a97165986476917165769186a9716598647691716590a1769186a992a671547492a042a961405192a6749672a5a76592a49154a06260525042a7917691a961405150217195a4654265216595648254915461544251))).map Grid.toRows)
private def box36647_15_gram1145_run0 : Option (Grid 11) := box36647_15_gram1145_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1145_run0_eq : (box36647_15_gram1144_left.bind (run row36647Orientation.signs 8 0x86a97165986476917165769186a9716598647691716590a1769186a992a671547492a042a961405192a6749672a5a76592a49154a06260525042a7917691a961405150217195a4654265216595648254915461544251)) = box36647_15_gram1145_run0 := by decide +kernel

private def box36647_15_gram1145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1145_run0.bind (run row36647Orientation.signs 8 0x86a97165986476917165769186a9716598647691716590a1769186a992a671547492a042a961405192a6749672a5a76592a49154a06260525042a7917691a961405150217195))).map Grid.toRows)
private def box36647_15_gram1145_run8 : Option (Grid 11) := box36647_15_gram1145_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1145_run8_eq : (box36647_15_gram1145_run0.bind (run row36647Orientation.signs 8 0x86a97165986476917165769186a9716598647691716590a1769186a992a671547492a042a961405192a6749672a5a76592a49154a06260525042a7917691a961405150217195)) = box36647_15_gram1145_run8 := by decide +kernel

private def box36647_15_gram1145_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1145_run8.bind (run row36647Orientation.signs 8 0x86a97165986476917165769186a9716598647691716590a1769186a992a671547492a042a961405192a6749672a5a76592a49154a062))).map Grid.toRows)
private def box36647_15_gram1145_run16 : Option (Grid 11) := box36647_15_gram1145_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1145_run16_eq : (box36647_15_gram1145_run8.bind (run row36647Orientation.signs 8 0x86a97165986476917165769186a9716598647691716590a1769186a992a671547492a042a961405192a6749672a5a76592a49154a062)) = box36647_15_gram1145_run16 := by decide +kernel

private def box36647_15_gram1145_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1145_run16.bind (run row36647Orientation.signs 8 0x86a97165986476917165769186a9716598647691716590a1769186a992a671547492a042a961))).map Grid.toRows)
private def box36647_15_gram1145_run24 : Option (Grid 11) := box36647_15_gram1145_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1145_run24_eq : (box36647_15_gram1145_run16.bind (run row36647Orientation.signs 8 0x86a97165986476917165769186a9716598647691716590a1769186a992a671547492a042a961)) = box36647_15_gram1145_run24 := by decide +kernel

private def box36647_15_gram1145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1145_run24.bind (run row36647Orientation.signs 8 0x86a97165986476917165769186a97165986476917165))).map Grid.toRows)
private def box36647_15_gram1145_run32 : Option (Grid 11) := box36647_15_gram1145_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1145_run32_eq : (box36647_15_gram1145_run24.bind (run row36647Orientation.signs 8 0x86a97165986476917165769186a97165986476917165)) = box36647_15_gram1145_run32 := by decide +kernel

private def box36647_15_gram1145_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1145_run32.bind (run row36647Orientation.signs 3 0x86a971659864))).map Grid.toRows)
private def box36647_15_gram1145_run40 : Option (Grid 11) := box36647_15_gram1145_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1145_run40_eq : (box36647_15_gram1145_run32.bind (run row36647Orientation.signs 3 0x86a971659864)) = box36647_15_gram1145_run40 := by decide +kernel

private theorem box36647_15_gram1145_run : box36647_15_gram1144_left.bind (run row36647Orientation.signs 43 0x86a97165986476917165769186a9716598647691716590a1769186a992a671547492a042a961405192a6749672a5a76592a49154a06260525042a7917691a961405150217195a4654265216595648254915461544251) = box36647_15_gram1145_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x86a97165986476917165769186a9716598647691716590a1769186a992a671547492a042a961405192a6749672a5a76592a49154a06260525042a7917691a961405150217195a4654265216595648254915461544251 box36647_15_gram1145_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x86a97165986476917165769186a9716598647691716590a1769186a992a671547492a042a961405192a6749672a5a76592a49154a06260525042a7917691a961405150217195 box36647_15_gram1145_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x86a97165986476917165769186a9716598647691716590a1769186a992a671547492a042a961405192a6749672a5a76592a49154a062 box36647_15_gram1145_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x86a97165986476917165769186a9716598647691716590a1769186a992a671547492a042a961 box36647_15_gram1145_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x86a97165986476917165769186a97165986476917165 box36647_15_gram1145_run32_eq (box36647_15_gram1145_run40_eq)))))

private def box36647_15_gram1145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1145_run40 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram1145_left : Option (Grid 11) := box36647_15_gram1145_leftRows.map Grid.ofRows
private theorem box36647_15_gram1145_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1145_run40 0 0 4 6 (-194956254764688) false = box36647_15_gram1145_left := by decide +kernel

private def box36647_15_gram1145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1145_run40 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram1145_right : Option (Grid 11) := box36647_15_gram1145_rightRows.map Grid.ofRows
private theorem box36647_15_gram1145_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1145_run40 0 0 4 6 (-194956254764688) true = box36647_15_gram1145_right := by decide +kernel

private def box36647_15_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1145_left.bind (run row36647Orientation.signs 8 0x60a5a0756075a765a08450747083807374828072607240728742704250428732769132708240712040a882a6749686a49154708380738742a0428042704276914051502182a980a982a642a6a4967496a4657165216598649564865461547691))).map Grid.toRows)
private def box36647_15_gram1146_run0 : Option (Grid 11) := box36647_15_gram1146_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1146_run0_eq : (box36647_15_gram1145_left.bind (run row36647Orientation.signs 8 0x60a5a0756075a765a08450747083807374828072607240728742704250428732769132708240712040a882a6749686a49154708380738742a0428042704276914051502182a980a982a642a6a4967496a4657165216598649564865461547691)) = box36647_15_gram1146_run0 := by decide +kernel

private def box36647_15_gram1146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1146_run0.bind (run row36647Orientation.signs 8 0x60a5a0756075a765a08450747083807374828072607240728742704250428732769132708240712040a882a6749686a49154708380738742a0428042704276914051502182a980a982a642a6a4967496))).map Grid.toRows)
private def box36647_15_gram1146_run8 : Option (Grid 11) := box36647_15_gram1146_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1146_run8_eq : (box36647_15_gram1146_run0.bind (run row36647Orientation.signs 8 0x60a5a0756075a765a08450747083807374828072607240728742704250428732769132708240712040a882a6749686a49154708380738742a0428042704276914051502182a980a982a642a6a4967496)) = box36647_15_gram1146_run8 := by decide +kernel

private def box36647_15_gram1146_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1146_run8.bind (run row36647Orientation.signs 8 0x60a5a0756075a765a08450747083807374828072607240728742704250428732769132708240712040a882a6749686a49154708380738742a042804270427691))).map Grid.toRows)
private def box36647_15_gram1146_run16 : Option (Grid 11) := box36647_15_gram1146_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1146_run16_eq : (box36647_15_gram1146_run8.bind (run row36647Orientation.signs 8 0x60a5a0756075a765a08450747083807374828072607240728742704250428732769132708240712040a882a6749686a49154708380738742a042804270427691)) = box36647_15_gram1146_run16 := by decide +kernel

private def box36647_15_gram1146_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1146_run16.bind (run row36647Orientation.signs 8 0x60a5a0756075a765a08450747083807374828072607240728742704250428732769132708240712040a882a6749686a4))).map Grid.toRows)
private def box36647_15_gram1146_run24 : Option (Grid 11) := box36647_15_gram1146_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1146_run24_eq : (box36647_15_gram1146_run16.bind (run row36647Orientation.signs 8 0x60a5a0756075a765a08450747083807374828072607240728742704250428732769132708240712040a882a6749686a4)) = box36647_15_gram1146_run24 := by decide +kernel

private def box36647_15_gram1146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1146_run24.bind (run row36647Orientation.signs 8 0x60a5a0756075a765a08450747083807374828072607240728742704250428732))).map Grid.toRows)
private def box36647_15_gram1146_run32 : Option (Grid 11) := box36647_15_gram1146_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1146_run32_eq : (box36647_15_gram1146_run24.bind (run row36647Orientation.signs 8 0x60a5a0756075a765a08450747083807374828072607240728742704250428732)) = box36647_15_gram1146_run32 := by decide +kernel

private def box36647_15_gram1146_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1146_run32.bind (run row36647Orientation.signs 8 0x60a5a0756075a765a084507470838073))).map Grid.toRows)
private def box36647_15_gram1146_run40 : Option (Grid 11) := box36647_15_gram1146_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1146_run40_eq : (box36647_15_gram1146_run32.bind (run row36647Orientation.signs 8 0x60a5a0756075a765a084507470838073)) = box36647_15_gram1146_run40 := by decide +kernel

private theorem box36647_15_gram1146_run : box36647_15_gram1145_left.bind (run row36647Orientation.signs 48 0x60a5a0756075a765a08450747083807374828072607240728742704250428732769132708240712040a882a6749686a49154708380738742a0428042704276914051502182a980a982a642a6a4967496a4657165216598649564865461547691) = box36647_15_gram1146_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0x60a5a0756075a765a08450747083807374828072607240728742704250428732769132708240712040a882a6749686a49154708380738742a0428042704276914051502182a980a982a642a6a4967496a4657165216598649564865461547691 box36647_15_gram1146_run0_eq (run_from_eq row36647Orientation.signs 8 32 0x60a5a0756075a765a08450747083807374828072607240728742704250428732769132708240712040a882a6749686a49154708380738742a0428042704276914051502182a980a982a642a6a4967496 box36647_15_gram1146_run8_eq (run_from_eq row36647Orientation.signs 8 24 0x60a5a0756075a765a08450747083807374828072607240728742704250428732769132708240712040a882a6749686a49154708380738742a042804270427691 box36647_15_gram1146_run16_eq (run_from_eq row36647Orientation.signs 8 16 0x60a5a0756075a765a08450747083807374828072607240728742704250428732769132708240712040a882a6749686a4 box36647_15_gram1146_run24_eq (run_from_eq row36647Orientation.signs 8 8 0x60a5a0756075a765a08450747083807374828072607240728742704250428732 box36647_15_gram1146_run32_eq (box36647_15_gram1146_run40_eq)))))

def box36647_15_gram1146 : Tree 11 := .close 48 0x60a5a0756075a765a08450747083807374828072607240728742704250428732769132708240712040a882a6749686a49154708380738742a0428042704276914051502182a980a982a642a6a4967496a4657165216598649564865461547691
private theorem box36647_15_gram1146_checked : box36647_15_gram1146.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1145_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1146_run (by decide +kernel)

private def box36647_15_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1145_right.bind (run row36647Orientation.signs 8 0x2170712072107165708387428042769140517021502182a980a97495426571652165986495646154))).map Grid.toRows)
private def box36647_15_gram1147_run0 : Option (Grid 11) := box36647_15_gram1147_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1147_run0_eq : (box36647_15_gram1145_right.bind (run row36647Orientation.signs 8 0x2170712072107165708387428042769140517021502182a980a97495426571652165986495646154)) = box36647_15_gram1147_run0 := by decide +kernel

private def box36647_15_gram1147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1147_run0.bind (run row36647Orientation.signs 8 0x2170712072107165708387428042769140517021502182a9))).map Grid.toRows)
private def box36647_15_gram1147_run8 : Option (Grid 11) := box36647_15_gram1147_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1147_run8_eq : (box36647_15_gram1147_run0.bind (run row36647Orientation.signs 8 0x2170712072107165708387428042769140517021502182a9)) = box36647_15_gram1147_run8 := by decide +kernel

private def box36647_15_gram1147_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1147_run8.bind (run row36647Orientation.signs 4 0x2170712072107165))).map Grid.toRows)
private def box36647_15_gram1147_run16 : Option (Grid 11) := box36647_15_gram1147_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1147_run16_eq : (box36647_15_gram1147_run8.bind (run row36647Orientation.signs 4 0x2170712072107165)) = box36647_15_gram1147_run16 := by decide +kernel

private theorem box36647_15_gram1147_run : box36647_15_gram1145_right.bind (run row36647Orientation.signs 20 0x2170712072107165708387428042769140517021502182a980a97495426571652165986495646154) = box36647_15_gram1147_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x2170712072107165708387428042769140517021502182a980a97495426571652165986495646154 box36647_15_gram1147_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x2170712072107165708387428042769140517021502182a9 box36647_15_gram1147_run8_eq (box36647_15_gram1147_run16_eq))

def box36647_15_gram1147 : Tree 11 := .close 20 0x2170712072107165708387428042769140517021502182a980a97495426571652165986495646154
private theorem box36647_15_gram1147_checked : box36647_15_gram1147.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1145_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1147_run (by decide +kernel)

def box36647_15_gram1145 : Tree 11 := .split 43 0x86a97165986476917165769186a9716598647691716590a1769186a992a671547492a042a961405192a6749672a5a76592a49154a06260525042a7917691a961405150217195a4654265216595648254915461544251 4 6 (-194956254764688) box36647_15_gram1146 box36647_15_gram1147
private theorem box36647_15_gram1145_checked : box36647_15_gram1145.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1144_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1145_run box36647_15_gram1145_left_eq box36647_15_gram1145_right_eq box36647_15_gram1146_checked box36647_15_gram1147_checked

private def box36647_15_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1144_right.bind (run row36647Orientation.signs 8 0x86a971547042749676917154749676917154749676917154749272a5a7917154a961405192a6749692a49154a05250427691a9614051502142a6a465746521659564865482549154715461544251))).map Grid.toRows)
private def box36647_15_gram1148_run0 : Option (Grid 11) := box36647_15_gram1148_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1148_run0_eq : (box36647_15_gram1144_right.bind (run row36647Orientation.signs 8 0x86a971547042749676917154749676917154749676917154749272a5a7917154a961405192a6749692a49154a05250427691a9614051502142a6a465746521659564865482549154715461544251)) = box36647_15_gram1148_run0 := by decide +kernel

private def box36647_15_gram1148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1148_run0.bind (run row36647Orientation.signs 8 0x86a971547042749676917154749676917154749676917154749272a5a7917154a961405192a6749692a49154a05250427691a9614051502142a6a4657465))).map Grid.toRows)
private def box36647_15_gram1148_run8 : Option (Grid 11) := box36647_15_gram1148_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1148_run8_eq : (box36647_15_gram1148_run0.bind (run row36647Orientation.signs 8 0x86a971547042749676917154749676917154749676917154749272a5a7917154a961405192a6749692a49154a05250427691a9614051502142a6a4657465)) = box36647_15_gram1148_run8 := by decide +kernel

private def box36647_15_gram1148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1148_run8.bind (run row36647Orientation.signs 8 0x86a971547042749676917154749676917154749676917154749272a5a7917154a961405192a6749692a49154a052))).map Grid.toRows)
private def box36647_15_gram1148_run16 : Option (Grid 11) := box36647_15_gram1148_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1148_run16_eq : (box36647_15_gram1148_run8.bind (run row36647Orientation.signs 8 0x86a971547042749676917154749676917154749676917154749272a5a7917154a961405192a6749692a49154a052)) = box36647_15_gram1148_run16 := by decide +kernel

private def box36647_15_gram1148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1148_run16.bind (run row36647Orientation.signs 8 0x86a971547042749676917154749676917154749676917154749272a5a791))).map Grid.toRows)
private def box36647_15_gram1148_run24 : Option (Grid 11) := box36647_15_gram1148_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1148_run24_eq : (box36647_15_gram1148_run16.bind (run row36647Orientation.signs 8 0x86a971547042749676917154749676917154749676917154749272a5a791)) = box36647_15_gram1148_run24 := by decide +kernel

private def box36647_15_gram1148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1148_run24.bind (run row36647Orientation.signs 7 0x86a9715470427496769171547496))).map Grid.toRows)
private def box36647_15_gram1148_run32 : Option (Grid 11) := box36647_15_gram1148_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1148_run32_eq : (box36647_15_gram1148_run24.bind (run row36647Orientation.signs 7 0x86a9715470427496769171547496)) = box36647_15_gram1148_run32 := by decide +kernel

private theorem box36647_15_gram1148_run : box36647_15_gram1144_right.bind (run row36647Orientation.signs 39 0x86a971547042749676917154749676917154749676917154749272a5a7917154a961405192a6749692a49154a05250427691a9614051502142a6a465746521659564865482549154715461544251) = box36647_15_gram1148_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x86a971547042749676917154749676917154749676917154749272a5a7917154a961405192a6749692a49154a05250427691a9614051502142a6a465746521659564865482549154715461544251 box36647_15_gram1148_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x86a971547042749676917154749676917154749676917154749272a5a7917154a961405192a6749692a49154a05250427691a9614051502142a6a4657465 box36647_15_gram1148_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x86a971547042749676917154749676917154749676917154749272a5a7917154a961405192a6749692a49154a052 box36647_15_gram1148_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x86a971547042749676917154749676917154749676917154749272a5a791 box36647_15_gram1148_run24_eq (box36647_15_gram1148_run32_eq))))

private def box36647_15_gram1148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1148_run32 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram1148_left : Option (Grid 11) := box36647_15_gram1148_leftRows.map Grid.ofRows
private theorem box36647_15_gram1148_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1148_run32 0 0 4 6 (-194956254764688) false = box36647_15_gram1148_left := by decide +kernel

private def box36647_15_gram1148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1148_run32 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram1148_right : Option (Grid 11) := box36647_15_gram1148_rightRows.map Grid.ofRows
private theorem box36647_15_gram1148_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1148_run32 0 0 4 6 (-194956254764688) true = box36647_15_gram1148_right := by decide +kernel

private def box36647_15_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1148_left.bind (run row36647Orientation.signs 8 0x7043438243727042405182403240431040a882a6749686a480a4a08480738742a04270425042769140515021312082a982a642a6a4967496a4657165216598648654615476913270))).map Grid.toRows)
private def box36647_15_gram1149_run0 : Option (Grid 11) := box36647_15_gram1149_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1149_run0_eq : (box36647_15_gram1148_left.bind (run row36647Orientation.signs 8 0x7043438243727042405182403240431040a882a6749686a480a4a08480738742a04270425042769140515021312082a982a642a6a4967496a4657165216598648654615476913270)) = box36647_15_gram1149_run0 := by decide +kernel

private def box36647_15_gram1149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1149_run0.bind (run row36647Orientation.signs 8 0x7043438243727042405182403240431040a882a6749686a480a4a08480738742a04270425042769140515021312082a982a642a6a4967496))).map Grid.toRows)
private def box36647_15_gram1149_run8 : Option (Grid 11) := box36647_15_gram1149_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1149_run8_eq : (box36647_15_gram1149_run0.bind (run row36647Orientation.signs 8 0x7043438243727042405182403240431040a882a6749686a480a4a08480738742a04270425042769140515021312082a982a642a6a4967496)) = box36647_15_gram1149_run8 := by decide +kernel

private def box36647_15_gram1149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1149_run8.bind (run row36647Orientation.signs 8 0x7043438243727042405182403240431040a882a6749686a480a4a08480738742a042704250427691))).map Grid.toRows)
private def box36647_15_gram1149_run16 : Option (Grid 11) := box36647_15_gram1149_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1149_run16_eq : (box36647_15_gram1149_run8.bind (run row36647Orientation.signs 8 0x7043438243727042405182403240431040a882a6749686a480a4a08480738742a042704250427691)) = box36647_15_gram1149_run16 := by decide +kernel

private def box36647_15_gram1149_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1149_run16.bind (run row36647Orientation.signs 8 0x7043438243727042405182403240431040a882a6749686a4))).map Grid.toRows)
private def box36647_15_gram1149_run24 : Option (Grid 11) := box36647_15_gram1149_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1149_run24_eq : (box36647_15_gram1149_run16.bind (run row36647Orientation.signs 8 0x7043438243727042405182403240431040a882a6749686a4)) = box36647_15_gram1149_run24 := by decide +kernel

private def box36647_15_gram1149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1149_run24.bind (run row36647Orientation.signs 4 0x7043438243727042))).map Grid.toRows)
private def box36647_15_gram1149_run32 : Option (Grid 11) := box36647_15_gram1149_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1149_run32_eq : (box36647_15_gram1149_run24.bind (run row36647Orientation.signs 4 0x7043438243727042)) = box36647_15_gram1149_run32 := by decide +kernel

private theorem box36647_15_gram1149_run : box36647_15_gram1148_left.bind (run row36647Orientation.signs 36 0x7043438243727042405182403240431040a882a6749686a480a4a08480738742a04270425042769140515021312082a982a642a6a4967496a4657165216598648654615476913270) = box36647_15_gram1149_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x7043438243727042405182403240431040a882a6749686a480a4a08480738742a04270425042769140515021312082a982a642a6a4967496a4657165216598648654615476913270 box36647_15_gram1149_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x7043438243727042405182403240431040a882a6749686a480a4a08480738742a04270425042769140515021312082a982a642a6a4967496 box36647_15_gram1149_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x7043438243727042405182403240431040a882a6749686a480a4a08480738742a042704250427691 box36647_15_gram1149_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x7043438243727042405182403240431040a882a6749686a4 box36647_15_gram1149_run24_eq (box36647_15_gram1149_run32_eq))))

def box36647_15_gram1149 : Tree 11 := .close 36 0x7043438243727042405182403240431040a882a6749686a480a4a08480738742a04270425042769140515021312082a982a642a6a4967496a4657165216598648654615476913270
private theorem box36647_15_gram1149_checked : box36647_15_gram1149.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1148_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1149_run (by decide +kernel)

private def box36647_15_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1148_right.bind (run row36647Orientation.signs 8 0x807380728742704287328240324082a940a892a6749672a5a765986492547083807343728742a042804270427691a96140515021327086a982a67496a46542657165216586a49864956461547691))).map Grid.toRows)
private def box36647_15_gram1150_run0 : Option (Grid 11) := box36647_15_gram1150_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1150_run0_eq : (box36647_15_gram1148_right.bind (run row36647Orientation.signs 8 0x807380728742704287328240324082a940a892a6749672a5a765986492547083807343728742a042804270427691a96140515021327086a982a67496a46542657165216586a49864956461547691)) = box36647_15_gram1150_run0 := by decide +kernel

private def box36647_15_gram1150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1150_run0.bind (run row36647Orientation.signs 8 0x807380728742704287328240324082a940a892a6749672a5a765986492547083807343728742a042804270427691a96140515021327086a982a67496a465))).map Grid.toRows)
private def box36647_15_gram1150_run8 : Option (Grid 11) := box36647_15_gram1150_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1150_run8_eq : (box36647_15_gram1150_run0.bind (run row36647Orientation.signs 8 0x807380728742704287328240324082a940a892a6749672a5a765986492547083807343728742a042804270427691a96140515021327086a982a67496a465)) = box36647_15_gram1150_run8 := by decide +kernel

private def box36647_15_gram1150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1150_run8.bind (run row36647Orientation.signs 8 0x807380728742704287328240324082a940a892a6749672a5a765986492547083807343728742a042804270427691))).map Grid.toRows)
private def box36647_15_gram1150_run16 : Option (Grid 11) := box36647_15_gram1150_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1150_run16_eq : (box36647_15_gram1150_run8.bind (run row36647Orientation.signs 8 0x807380728742704287328240324082a940a892a6749672a5a765986492547083807343728742a042804270427691)) = box36647_15_gram1150_run16 := by decide +kernel

private def box36647_15_gram1150_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1150_run16.bind (run row36647Orientation.signs 8 0x807380728742704287328240324082a940a892a6749672a5a76598649254))).map Grid.toRows)
private def box36647_15_gram1150_run24 : Option (Grid 11) := box36647_15_gram1150_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1150_run24_eq : (box36647_15_gram1150_run16.bind (run row36647Orientation.signs 8 0x807380728742704287328240324082a940a892a6749672a5a76598649254)) = box36647_15_gram1150_run24 := by decide +kernel

private def box36647_15_gram1150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1150_run24.bind (run row36647Orientation.signs 7 0x8073807287427042873282403240))).map Grid.toRows)
private def box36647_15_gram1150_run32 : Option (Grid 11) := box36647_15_gram1150_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1150_run32_eq : (box36647_15_gram1150_run24.bind (run row36647Orientation.signs 7 0x8073807287427042873282403240)) = box36647_15_gram1150_run32 := by decide +kernel

private theorem box36647_15_gram1150_run : box36647_15_gram1148_right.bind (run row36647Orientation.signs 39 0x807380728742704287328240324082a940a892a6749672a5a765986492547083807343728742a042804270427691a96140515021327086a982a67496a46542657165216586a49864956461547691) = box36647_15_gram1150_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x807380728742704287328240324082a940a892a6749672a5a765986492547083807343728742a042804270427691a96140515021327086a982a67496a46542657165216586a49864956461547691 box36647_15_gram1150_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x807380728742704287328240324082a940a892a6749672a5a765986492547083807343728742a042804270427691a96140515021327086a982a67496a465 box36647_15_gram1150_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x807380728742704287328240324082a940a892a6749672a5a765986492547083807343728742a042804270427691 box36647_15_gram1150_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x807380728742704287328240324082a940a892a6749672a5a76598649254 box36647_15_gram1150_run24_eq (box36647_15_gram1150_run32_eq))))

def box36647_15_gram1150 : Tree 11 := .close 39 0x807380728742704287328240324082a940a892a6749672a5a765986492547083807343728742a042804270427691a96140515021327086a982a67496a46542657165216586a49864956461547691
private theorem box36647_15_gram1150_checked : box36647_15_gram1150.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1148_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1150_run (by decide +kernel)

def box36647_15_gram1148 : Tree 11 := .split 39 0x86a971547042749676917154749676917154749676917154749272a5a7917154a961405192a6749692a49154a05250427691a9614051502142a6a465746521659564865482549154715461544251 4 6 (-194956254764688) box36647_15_gram1149 box36647_15_gram1150
private theorem box36647_15_gram1148_checked : box36647_15_gram1148.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1144_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1148_run box36647_15_gram1148_left_eq box36647_15_gram1148_right_eq box36647_15_gram1149_checked box36647_15_gram1150_checked

def box36647_15_gram1144 : Tree 11 := .split 5 0x76947465a26595646152 4 5 (121284412105608) box36647_15_gram1145 box36647_15_gram1148
private theorem box36647_15_gram1144_checked : box36647_15_gram1144.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1138_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1144_run box36647_15_gram1144_left_eq box36647_15_gram1144_right_eq box36647_15_gram1145_checked box36647_15_gram1148_checked

def box36647_15_gram1138 : Tree 11 := .split 15 0x905121a661845042425181a921a9a964915442a6a496a465986495648654 5 6 (66030530111298) box36647_15_gram1139 box36647_15_gram1144
private theorem box36647_15_gram1138_checked : box36647_15_gram1138.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1137_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1138_run box36647_15_gram1138_left_eq box36647_15_gram1138_right_eq box36647_15_gram1139_checked box36647_15_gram1144_checked

private def box36647_15_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1137_right.bind (run row36647Orientation.signs 8 0xa961905182546154215461525042425121a661949154615221a992a642a6a96498649564))).map Grid.toRows)
private def box36647_15_gram1151_run0 : Option (Grid 11) := box36647_15_gram1151_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1151_run0_eq : (box36647_15_gram1137_right.bind (run row36647Orientation.signs 8 0xa961905182546154215461525042425121a661949154615221a992a642a6a96498649564)) = box36647_15_gram1151_run0 := by decide +kernel

private def box36647_15_gram1151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1151_run0.bind (run row36647Orientation.signs 8 0xa961905182546154215461525042425121a66194))).map Grid.toRows)
private def box36647_15_gram1151_run8 : Option (Grid 11) := box36647_15_gram1151_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1151_run8_eq : (box36647_15_gram1151_run0.bind (run row36647Orientation.signs 8 0xa961905182546154215461525042425121a66194)) = box36647_15_gram1151_run8 := by decide +kernel

private def box36647_15_gram1151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1151_run8.bind (run row36647Orientation.signs 2 0xa9619051))).map Grid.toRows)
private def box36647_15_gram1151_run16 : Option (Grid 11) := box36647_15_gram1151_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1151_run16_eq : (box36647_15_gram1151_run8.bind (run row36647Orientation.signs 2 0xa9619051)) = box36647_15_gram1151_run16 := by decide +kernel

private theorem box36647_15_gram1151_run : box36647_15_gram1137_right.bind (run row36647Orientation.signs 18 0xa961905182546154215461525042425121a661949154615221a992a642a6a96498649564) = box36647_15_gram1151_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0xa961905182546154215461525042425121a661949154615221a992a642a6a96498649564 box36647_15_gram1151_run0_eq (run_from_eq row36647Orientation.signs 8 2 0xa961905182546154215461525042425121a66194 box36647_15_gram1151_run8_eq (box36647_15_gram1151_run16_eq))

private def box36647_15_gram1151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1151_run16 0 0 5 6 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram1151_left : Option (Grid 11) := box36647_15_gram1151_leftRows.map Grid.ofRows
private theorem box36647_15_gram1151_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1151_run16 0 0 5 6 (66030530111298) false = box36647_15_gram1151_left := by decide +kernel

private def box36647_15_gram1151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1151_run16 0 0 5 6 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram1151_right : Option (Grid 11) := box36647_15_gram1151_rightRows.map Grid.ofRows
private theorem box36647_15_gram1151_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1151_run16 0 0 5 6 (66030530111298) true = box36647_15_gram1151_right := by decide +kernel

private def box36647_15_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1151_left.bind (run row36647Orientation.signs 8 0xa0848073a0528742704250425041a480824040a8a08480738742a0427042824040a8a084807387427042824074658073874270427691746571658042769182a980a992a67165a04290a17691a961405192a47654915471547492a062605250424051502192a67495a465a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_15_gram1152_run0 : Option (Grid 11) := box36647_15_gram1152_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1152_run0_eq : (box36647_15_gram1151_left.bind (run row36647Orientation.signs 8 0xa0848073a0528742704250425041a480824040a8a08480738742a0427042824040a8a084807387427042824074658073874270427691746571658042769182a980a992a67165a04290a17691a961405192a47654915471547492a062605250424051502192a67495a465a2654265a1652165956461546152)) = box36647_15_gram1152_run0 := by decide +kernel

private def box36647_15_gram1152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1152_run0.bind (run row36647Orientation.signs 8 0xa0848073a0528742704250425041a480824040a8a08480738742a0427042824040a8a084807387427042824074658073874270427691746571658042769182a980a992a67165a04290a17691a961405192a47654915471547492a062605250424051502192a67495))).map Grid.toRows)
private def box36647_15_gram1152_run8 : Option (Grid 11) := box36647_15_gram1152_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1152_run8_eq : (box36647_15_gram1152_run0.bind (run row36647Orientation.signs 8 0xa0848073a0528742704250425041a480824040a8a08480738742a0427042824040a8a084807387427042824074658073874270427691746571658042769182a980a992a67165a04290a17691a961405192a47654915471547492a062605250424051502192a67495)) = box36647_15_gram1152_run8 := by decide +kernel

private def box36647_15_gram1152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1152_run8.bind (run row36647Orientation.signs 8 0xa0848073a0528742704250425041a480824040a8a08480738742a0427042824040a8a084807387427042824074658073874270427691746571658042769182a980a992a67165a04290a17691a961405192a4765491547154))).map Grid.toRows)
private def box36647_15_gram1152_run16 : Option (Grid 11) := box36647_15_gram1152_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1152_run16_eq : (box36647_15_gram1152_run8.bind (run row36647Orientation.signs 8 0xa0848073a0528742704250425041a480824040a8a08480738742a0427042824040a8a084807387427042824074658073874270427691746571658042769182a980a992a67165a04290a17691a961405192a4765491547154)) = box36647_15_gram1152_run16 := by decide +kernel

private def box36647_15_gram1152_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1152_run16.bind (run row36647Orientation.signs 8 0xa0848073a0528742704250425041a480824040a8a08480738742a0427042824040a8a084807387427042824074658073874270427691746571658042769182a980a992a67165a042))).map Grid.toRows)
private def box36647_15_gram1152_run24 : Option (Grid 11) := box36647_15_gram1152_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1152_run24_eq : (box36647_15_gram1152_run16.bind (run row36647Orientation.signs 8 0xa0848073a0528742704250425041a480824040a8a08480738742a0427042824040a8a084807387427042824074658073874270427691746571658042769182a980a992a67165a042)) = box36647_15_gram1152_run24 := by decide +kernel

private def box36647_15_gram1152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1152_run24.bind (run row36647Orientation.signs 8 0xa0848073a0528742704250425041a480824040a8a08480738742a0427042824040a8a0848073874270428240746580738742704276917465))).map Grid.toRows)
private def box36647_15_gram1152_run32 : Option (Grid 11) := box36647_15_gram1152_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1152_run32_eq : (box36647_15_gram1152_run24.bind (run row36647Orientation.signs 8 0xa0848073a0528742704250425041a480824040a8a08480738742a0427042824040a8a0848073874270428240746580738742704276917465)) = box36647_15_gram1152_run32 := by decide +kernel

private def box36647_15_gram1152_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1152_run32.bind (run row36647Orientation.signs 8 0xa0848073a0528742704250425041a480824040a8a08480738742a0427042824040a8a08480738742))).map Grid.toRows)
private def box36647_15_gram1152_run40 : Option (Grid 11) := box36647_15_gram1152_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1152_run40_eq : (box36647_15_gram1152_run32.bind (run row36647Orientation.signs 8 0xa0848073a0528742704250425041a480824040a8a08480738742a0427042824040a8a08480738742)) = box36647_15_gram1152_run40 := by decide +kernel

private def box36647_15_gram1152_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1152_run40.bind (run row36647Orientation.signs 8 0xa0848073a0528742704250425041a480824040a8a0848073))).map Grid.toRows)
private def box36647_15_gram1152_run48 : Option (Grid 11) := box36647_15_gram1152_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1152_run48_eq : (box36647_15_gram1152_run40.bind (run row36647Orientation.signs 8 0xa0848073a0528742704250425041a480824040a8a0848073)) = box36647_15_gram1152_run48 := by decide +kernel

private def box36647_15_gram1152_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1152_run48.bind (run row36647Orientation.signs 4 0xa0848073a0528742))).map Grid.toRows)
private def box36647_15_gram1152_run56 : Option (Grid 11) := box36647_15_gram1152_run56Rows.map Grid.ofRows
private theorem box36647_15_gram1152_run56_eq : (box36647_15_gram1152_run48.bind (run row36647Orientation.signs 4 0xa0848073a0528742)) = box36647_15_gram1152_run56 := by decide +kernel

private theorem box36647_15_gram1152_run : box36647_15_gram1151_left.bind (run row36647Orientation.signs 60 0xa0848073a0528742704250425041a480824040a8a08480738742a0427042824040a8a084807387427042824074658073874270427691746571658042769182a980a992a67165a04290a17691a961405192a47654915471547492a062605250424051502192a67495a465a2654265a1652165956461546152) = box36647_15_gram1152_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0xa0848073a0528742704250425041a480824040a8a08480738742a0427042824040a8a084807387427042824074658073874270427691746571658042769182a980a992a67165a04290a17691a961405192a47654915471547492a062605250424051502192a67495a465a2654265a1652165956461546152 box36647_15_gram1152_run0_eq (run_from_eq row36647Orientation.signs 8 44 0xa0848073a0528742704250425041a480824040a8a08480738742a0427042824040a8a084807387427042824074658073874270427691746571658042769182a980a992a67165a04290a17691a961405192a47654915471547492a062605250424051502192a67495 box36647_15_gram1152_run8_eq (run_from_eq row36647Orientation.signs 8 36 0xa0848073a0528742704250425041a480824040a8a08480738742a0427042824040a8a084807387427042824074658073874270427691746571658042769182a980a992a67165a04290a17691a961405192a4765491547154 box36647_15_gram1152_run16_eq (run_from_eq row36647Orientation.signs 8 28 0xa0848073a0528742704250425041a480824040a8a08480738742a0427042824040a8a084807387427042824074658073874270427691746571658042769182a980a992a67165a042 box36647_15_gram1152_run24_eq (run_from_eq row36647Orientation.signs 8 20 0xa0848073a0528742704250425041a480824040a8a08480738742a0427042824040a8a0848073874270428240746580738742704276917465 box36647_15_gram1152_run32_eq (run_from_eq row36647Orientation.signs 8 12 0xa0848073a0528742704250425041a480824040a8a08480738742a0427042824040a8a08480738742 box36647_15_gram1152_run40_eq (run_from_eq row36647Orientation.signs 8 4 0xa0848073a0528742704250425041a480824040a8a0848073 box36647_15_gram1152_run48_eq (box36647_15_gram1152_run56_eq)))))))

def box36647_15_gram1152 : Tree 11 := .close 60 0xa0848073a0528742704250425041a480824040a8a08480738742a0427042824040a8a084807387427042824074658073874270427691746571658042769182a980a992a67165a04290a17691a961405192a47654915471547492a062605250424051502192a67495a465a2654265a1652165956461546152
private theorem box36647_15_gram1152_checked : box36647_15_gram1152.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1151_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1152_run (by decide +kernel)

private def box36647_15_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1151_right.bind (run row36647Orientation.signs 8 0x74657165769171657691716576917165769180a982a992a672a5a76571657492a042a7917691a96140519254915471549054a0626052504276514051502192a674957195a4657465a26542652165956461546152))).map Grid.toRows)
private def box36647_15_gram1153_run0 : Option (Grid 11) := box36647_15_gram1153_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1153_run0_eq : (box36647_15_gram1151_right.bind (run row36647Orientation.signs 8 0x74657165769171657691716576917165769180a982a992a672a5a76571657492a042a7917691a96140519254915471549054a0626052504276514051502192a674957195a4657465a26542652165956461546152)) = box36647_15_gram1153_run0 := by decide +kernel

private def box36647_15_gram1153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1153_run0.bind (run row36647Orientation.signs 8 0x74657165769171657691716576917165769180a982a992a672a5a76571657492a042a7917691a96140519254915471549054a0626052504276514051502192a674957195))).map Grid.toRows)
private def box36647_15_gram1153_run8 : Option (Grid 11) := box36647_15_gram1153_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1153_run8_eq : (box36647_15_gram1153_run0.bind (run row36647Orientation.signs 8 0x74657165769171657691716576917165769180a982a992a672a5a76571657492a042a7917691a96140519254915471549054a0626052504276514051502192a674957195)) = box36647_15_gram1153_run8 := by decide +kernel

private def box36647_15_gram1153_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1153_run8.bind (run row36647Orientation.signs 8 0x74657165769171657691716576917165769180a982a992a672a5a76571657492a042a7917691a96140519254915471549054a062))).map Grid.toRows)
private def box36647_15_gram1153_run16 : Option (Grid 11) := box36647_15_gram1153_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1153_run16_eq : (box36647_15_gram1153_run8.bind (run row36647Orientation.signs 8 0x74657165769171657691716576917165769180a982a992a672a5a76571657492a042a7917691a96140519254915471549054a062)) = box36647_15_gram1153_run16 := by decide +kernel

private def box36647_15_gram1153_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1153_run16.bind (run row36647Orientation.signs 8 0x74657165769171657691716576917165769180a982a992a672a5a76571657492a042a791))).map Grid.toRows)
private def box36647_15_gram1153_run24 : Option (Grid 11) := box36647_15_gram1153_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1153_run24_eq : (box36647_15_gram1153_run16.bind (run row36647Orientation.signs 8 0x74657165769171657691716576917165769180a982a992a672a5a76571657492a042a791)) = box36647_15_gram1153_run24 := by decide +kernel

private def box36647_15_gram1153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1153_run24.bind (run row36647Orientation.signs 8 0x74657165769171657691716576917165769180a9))).map Grid.toRows)
private def box36647_15_gram1153_run32 : Option (Grid 11) := box36647_15_gram1153_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1153_run32_eq : (box36647_15_gram1153_run24.bind (run row36647Orientation.signs 8 0x74657165769171657691716576917165769180a9)) = box36647_15_gram1153_run32 := by decide +kernel

private def box36647_15_gram1153_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1153_run32.bind (run row36647Orientation.signs 2 0x74657165))).map Grid.toRows)
private def box36647_15_gram1153_run40 : Option (Grid 11) := box36647_15_gram1153_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1153_run40_eq : (box36647_15_gram1153_run32.bind (run row36647Orientation.signs 2 0x74657165)) = box36647_15_gram1153_run40 := by decide +kernel

private theorem box36647_15_gram1153_run : box36647_15_gram1151_right.bind (run row36647Orientation.signs 42 0x74657165769171657691716576917165769180a982a992a672a5a76571657492a042a7917691a96140519254915471549054a0626052504276514051502192a674957195a4657465a26542652165956461546152) = box36647_15_gram1153_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x74657165769171657691716576917165769180a982a992a672a5a76571657492a042a7917691a96140519254915471549054a0626052504276514051502192a674957195a4657465a26542652165956461546152 box36647_15_gram1153_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x74657165769171657691716576917165769180a982a992a672a5a76571657492a042a7917691a96140519254915471549054a0626052504276514051502192a674957195 box36647_15_gram1153_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x74657165769171657691716576917165769180a982a992a672a5a76571657492a042a7917691a96140519254915471549054a062 box36647_15_gram1153_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x74657165769171657691716576917165769180a982a992a672a5a76571657492a042a791 box36647_15_gram1153_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x74657165769171657691716576917165769180a9 box36647_15_gram1153_run32_eq (box36647_15_gram1153_run40_eq)))))

private def box36647_15_gram1153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1153_run40 0 0 4 5 (121284412105608) false).map Grid.toRows)
private def box36647_15_gram1153_left : Option (Grid 11) := box36647_15_gram1153_leftRows.map Grid.ofRows
private theorem box36647_15_gram1153_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1153_run40 0 0 4 5 (121284412105608) false = box36647_15_gram1153_left := by decide +kernel

private def box36647_15_gram1153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1153_run40 0 0 4 5 (121284412105608) true).map Grid.toRows)
private def box36647_15_gram1153_right : Option (Grid 11) := box36647_15_gram1153_rightRows.map Grid.ofRows
private theorem box36647_15_gram1153_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1153_run40 0 0 4 5 (121284412105608) true = box36647_15_gram1153_right := by decide +kernel

private def box36647_15_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1153_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240515021a465746542652165825461544251))).map Grid.toRows)
private def box36647_15_gram1154_run0 : Option (Grid 11) := box36647_15_gram1154_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1154_run0_eq : (box36647_15_gram1153_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240515021a465746542652165825461544251)) = box36647_15_gram1154_run0 := by decide +kernel

private def box36647_15_gram1154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1154_run0.bind (run row36647Orientation.signs 7 0x40a8a08480738742a04270424051))).map Grid.toRows)
private def box36647_15_gram1154_run8 : Option (Grid 11) := box36647_15_gram1154_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1154_run8_eq : (box36647_15_gram1154_run0.bind (run row36647Orientation.signs 7 0x40a8a08480738742a04270424051)) = box36647_15_gram1154_run8 := by decide +kernel

private theorem box36647_15_gram1154_run : box36647_15_gram1153_left.bind (run row36647Orientation.signs 15 0x40a8a08480738742a042704240515021a465746542652165825461544251) = box36647_15_gram1154_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x40a8a08480738742a042704240515021a465746542652165825461544251 box36647_15_gram1154_run0_eq (box36647_15_gram1154_run8_eq)

def box36647_15_gram1154 : Tree 11 := .close 15 0x40a8a08480738742a042704240515021a465746542652165825461544251
private theorem box36647_15_gram1154_checked : box36647_15_gram1154.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1153_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1154_run (by decide +kernel)

private def box36647_15_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1153_right.bind (run row36647Orientation.signs 8 0x6042425160514051504150212170724040a87165708380738742a04280427042769140515021824082a6a465746542657165216586549154615480738742804270425042769142514051))).map Grid.toRows)
private def box36647_15_gram1155_run0 : Option (Grid 11) := box36647_15_gram1155_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1155_run0_eq : (box36647_15_gram1153_right.bind (run row36647Orientation.signs 8 0x6042425160514051504150212170724040a87165708380738742a04280427042769140515021824082a6a465746542657165216586549154615480738742804270425042769142514051)) = box36647_15_gram1155_run0 := by decide +kernel

private def box36647_15_gram1155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1155_run0.bind (run row36647Orientation.signs 8 0x6042425160514051504150212170724040a87165708380738742a04280427042769140515021824082a6a4657465426571652165865491546154))).map Grid.toRows)
private def box36647_15_gram1155_run8 : Option (Grid 11) := box36647_15_gram1155_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1155_run8_eq : (box36647_15_gram1155_run0.bind (run row36647Orientation.signs 8 0x6042425160514051504150212170724040a87165708380738742a04280427042769140515021824082a6a4657465426571652165865491546154)) = box36647_15_gram1155_run8 := by decide +kernel

private def box36647_15_gram1155_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1155_run8.bind (run row36647Orientation.signs 8 0x6042425160514051504150212170724040a87165708380738742a04280427042769140515021824082a6))).map Grid.toRows)
private def box36647_15_gram1155_run16 : Option (Grid 11) := box36647_15_gram1155_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1155_run16_eq : (box36647_15_gram1155_run8.bind (run row36647Orientation.signs 8 0x6042425160514051504150212170724040a87165708380738742a04280427042769140515021824082a6)) = box36647_15_gram1155_run16 := by decide +kernel

private def box36647_15_gram1155_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1155_run16.bind (run row36647Orientation.signs 8 0x6042425160514051504150212170724040a87165708380738742))).map Grid.toRows)
private def box36647_15_gram1155_run24 : Option (Grid 11) := box36647_15_gram1155_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1155_run24_eq : (box36647_15_gram1155_run16.bind (run row36647Orientation.signs 8 0x6042425160514051504150212170724040a87165708380738742)) = box36647_15_gram1155_run24 := by decide +kernel

private def box36647_15_gram1155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1155_run24.bind (run row36647Orientation.signs 5 0x60424251605140515041))).map Grid.toRows)
private def box36647_15_gram1155_run32 : Option (Grid 11) := box36647_15_gram1155_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1155_run32_eq : (box36647_15_gram1155_run24.bind (run row36647Orientation.signs 5 0x60424251605140515041)) = box36647_15_gram1155_run32 := by decide +kernel

private theorem box36647_15_gram1155_run : box36647_15_gram1153_right.bind (run row36647Orientation.signs 37 0x6042425160514051504150212170724040a87165708380738742a04280427042769140515021824082a6a465746542657165216586549154615480738742804270425042769142514051) = box36647_15_gram1155_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x6042425160514051504150212170724040a87165708380738742a04280427042769140515021824082a6a465746542657165216586549154615480738742804270425042769142514051 box36647_15_gram1155_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x6042425160514051504150212170724040a87165708380738742a04280427042769140515021824082a6a4657465426571652165865491546154 box36647_15_gram1155_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x6042425160514051504150212170724040a87165708380738742a04280427042769140515021824082a6 box36647_15_gram1155_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x6042425160514051504150212170724040a87165708380738742 box36647_15_gram1155_run24_eq (box36647_15_gram1155_run32_eq))))

def box36647_15_gram1155 : Tree 11 := .close 37 0x6042425160514051504150212170724040a87165708380738742a04280427042769140515021824082a6a465746542657165216586549154615480738742804270425042769142514051
private theorem box36647_15_gram1155_checked : box36647_15_gram1155.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1153_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1155_run (by decide +kernel)

def box36647_15_gram1153 : Tree 11 := .split 42 0x74657165769171657691716576917165769180a982a992a672a5a76571657492a042a7917691a96140519254915471549054a0626052504276514051502192a674957195a4657465a26542652165956461546152 4 5 (121284412105608) box36647_15_gram1154 box36647_15_gram1155
private theorem box36647_15_gram1153_checked : box36647_15_gram1153.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1151_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1153_run box36647_15_gram1153_left_eq box36647_15_gram1153_right_eq box36647_15_gram1154_checked box36647_15_gram1155_checked

def box36647_15_gram1151 : Tree 11 := .split 18 0xa961905182546154215461525042425121a661949154615221a992a642a6a96498649564 5 6 (66030530111298) box36647_15_gram1152 box36647_15_gram1153
private theorem box36647_15_gram1151_checked : box36647_15_gram1151.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1137_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1151_run box36647_15_gram1151_left_eq box36647_15_gram1151_right_eq box36647_15_gram1152_checked box36647_15_gram1153_checked

def box36647_15_gram1137 : Tree 11 := .split 2 0x86549154 4 6 (-188816934543098) box36647_15_gram1138 box36647_15_gram1151
theorem box36647_15_gram1137_checked : box36647_15_gram1137.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1113_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1137_run box36647_15_gram1137_left_eq box36647_15_gram1137_right_eq box36647_15_gram1138_checked box36647_15_gram1151_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
