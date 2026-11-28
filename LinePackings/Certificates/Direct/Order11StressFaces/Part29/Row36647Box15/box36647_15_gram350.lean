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
private def box36647_15_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram326_right.bind (run row36647Orientation.signs 4 0x21a6615461949154))).map Grid.toRows)
private def box36647_15_gram350_run0 : Option (Grid 11) := box36647_15_gram350_run0Rows.map Grid.ofRows
private theorem box36647_15_gram350_run0_eq : (box36647_15_gram326_right.bind (run row36647Orientation.signs 4 0x21a6615461949154)) = box36647_15_gram350_run0 := by decide +kernel

private theorem box36647_15_gram350_run : box36647_15_gram326_right.bind (run row36647Orientation.signs 4 0x21a6615461949154) = box36647_15_gram350_run0 :=
  box36647_15_gram350_run0_eq

private def box36647_15_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram350_run0 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram350_left : Option (Grid 11) := box36647_15_gram350_leftRows.map Grid.ofRows
private theorem box36647_15_gram350_left_eq : splitChild? row36647Orientation.signs box36647_15_gram350_run0 0 0 4 6 (-188816934543098) false = box36647_15_gram350_left := by decide +kernel

private def box36647_15_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram350_run0 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram350_right : Option (Grid 11) := box36647_15_gram350_rightRows.map Grid.ofRows
private theorem box36647_15_gram350_right_eq : splitChild? row36647Orientation.signs box36647_15_gram350_run0 0 0 4 6 (-188816934543098) true = box36647_15_gram350_right := by decide +kernel

private def box36647_15_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram350_left.bind (run row36647Orientation.signs 6 0x905191545021216586949564))).map Grid.toRows)
private def box36647_15_gram351_run0 : Option (Grid 11) := box36647_15_gram351_run0Rows.map Grid.ofRows
private theorem box36647_15_gram351_run0_eq : (box36647_15_gram350_left.bind (run row36647Orientation.signs 6 0x905191545021216586949564)) = box36647_15_gram351_run0 := by decide +kernel

private theorem box36647_15_gram351_run : box36647_15_gram350_left.bind (run row36647Orientation.signs 6 0x905191545021216586949564) = box36647_15_gram351_run0 :=
  box36647_15_gram351_run0_eq

private def box36647_15_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram351_run0 0 0 5 6 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram351_left : Option (Grid 11) := box36647_15_gram351_leftRows.map Grid.ofRows
private theorem box36647_15_gram351_left_eq : splitChild? row36647Orientation.signs box36647_15_gram351_run0 0 0 5 6 (66030530111298) false = box36647_15_gram351_left := by decide +kernel

private def box36647_15_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram351_run0 0 0 5 6 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram351_right : Option (Grid 11) := box36647_15_gram351_rightRows.map Grid.ofRows
private theorem box36647_15_gram351_right_eq : splitChild? row36647Orientation.signs box36647_15_gram351_run0 0 0 5 6 (66030530111298) true = box36647_15_gram351_right := by decide +kernel

private def box36647_15_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram351_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_15_gram352_run0 : Option (Grid 11) := box36647_15_gram352_run0Rows.map Grid.ofRows
private theorem box36647_15_gram352_run0_eq : (box36647_15_gram351_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_15_gram352_run0 := by decide +kernel

private theorem box36647_15_gram352_run : box36647_15_gram351_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_15_gram352_run0 :=
  box36647_15_gram352_run0_eq

private def box36647_15_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram352_run0 0 0 4 5 (96727131219248) false).map Grid.toRows)
private def box36647_15_gram352_left : Option (Grid 11) := box36647_15_gram352_leftRows.map Grid.ofRows
private theorem box36647_15_gram352_left_eq : splitChild? row36647Orientation.signs box36647_15_gram352_run0 0 0 4 5 (96727131219248) false = box36647_15_gram352_left := by decide +kernel

private def box36647_15_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram352_run0 0 0 4 5 (96727131219248) true).map Grid.toRows)
private def box36647_15_gram352_right : Option (Grid 11) := box36647_15_gram352_rightRows.map Grid.ofRows
private theorem box36647_15_gram352_right_eq : splitChild? row36647Orientation.signs box36647_15_gram352_run0 0 0 4 5 (96727131219248) true = box36647_15_gram352_right := by decide +kernel

private def box36647_15_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram352_left.bind (run row36647Orientation.signs 8 0x90a186a4a9649154a0626052504240515021a4654265a1652165956461544251))).map Grid.toRows)
private def box36647_15_gram353_run0 : Option (Grid 11) := box36647_15_gram353_run0Rows.map Grid.ofRows
private theorem box36647_15_gram353_run0_eq : (box36647_15_gram352_left.bind (run row36647Orientation.signs 8 0x90a186a4a9649154a0626052504240515021a4654265a1652165956461544251)) = box36647_15_gram353_run0 := by decide +kernel

private def box36647_15_gram353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram353_run0.bind (run row36647Orientation.signs 8 0x90a186a4a9649154a062605250424051))).map Grid.toRows)
private def box36647_15_gram353_run8 : Option (Grid 11) := box36647_15_gram353_run8Rows.map Grid.ofRows
private theorem box36647_15_gram353_run8_eq : (box36647_15_gram353_run0.bind (run row36647Orientation.signs 8 0x90a186a4a9649154a062605250424051)) = box36647_15_gram353_run8 := by decide +kernel

private theorem box36647_15_gram353_run : box36647_15_gram352_left.bind (run row36647Orientation.signs 16 0x90a186a4a9649154a0626052504240515021a4654265a1652165956461544251) = box36647_15_gram353_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x90a186a4a9649154a0626052504240515021a4654265a1652165956461544251 box36647_15_gram353_run0_eq (box36647_15_gram353_run8_eq)

private def box36647_15_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram353_run8 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram353_left : Option (Grid 11) := box36647_15_gram353_leftRows.map Grid.ofRows
private theorem box36647_15_gram353_left_eq : splitChild? row36647Orientation.signs box36647_15_gram353_run8 0 0 4 6 (-194956254764688) false = box36647_15_gram353_left := by decide +kernel

private def box36647_15_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram353_run8 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram353_right : Option (Grid 11) := box36647_15_gram353_rightRows.map Grid.ofRows
private theorem box36647_15_gram353_right_eq : splitChild? row36647Orientation.signs box36647_15_gram353_run8 0 0 4 6 (-194956254764688) true = box36647_15_gram353_right := by decide +kernel

private def box36647_15_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram353_left.bind (run row36647Orientation.signs 8 0x408240728042407174517120721082a99864925471547083807387427042405182a980a97495926586a4a96498649564))).map Grid.toRows)
private def box36647_15_gram354_run0 : Option (Grid 11) := box36647_15_gram354_run0Rows.map Grid.ofRows
private theorem box36647_15_gram354_run0_eq : (box36647_15_gram353_left.bind (run row36647Orientation.signs 8 0x408240728042407174517120721082a99864925471547083807387427042405182a980a97495926586a4a96498649564)) = box36647_15_gram354_run0 := by decide +kernel

private def box36647_15_gram354_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram354_run0.bind (run row36647Orientation.signs 8 0x408240728042407174517120721082a998649254715470838073874270424051))).map Grid.toRows)
private def box36647_15_gram354_run8 : Option (Grid 11) := box36647_15_gram354_run8Rows.map Grid.ofRows
private theorem box36647_15_gram354_run8_eq : (box36647_15_gram354_run0.bind (run row36647Orientation.signs 8 0x408240728042407174517120721082a998649254715470838073874270424051)) = box36647_15_gram354_run8 := by decide +kernel

private def box36647_15_gram354_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram354_run8.bind (run row36647Orientation.signs 8 0x408240728042407174517120721082a9))).map Grid.toRows)
private def box36647_15_gram354_run16 : Option (Grid 11) := box36647_15_gram354_run16Rows.map Grid.ofRows
private theorem box36647_15_gram354_run16_eq : (box36647_15_gram354_run8.bind (run row36647Orientation.signs 8 0x408240728042407174517120721082a9)) = box36647_15_gram354_run16 := by decide +kernel

private theorem box36647_15_gram354_run : box36647_15_gram353_left.bind (run row36647Orientation.signs 24 0x408240728042407174517120721082a99864925471547083807387427042405182a980a97495926586a4a96498649564) = box36647_15_gram354_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x408240728042407174517120721082a99864925471547083807387427042405182a980a97495926586a4a96498649564 box36647_15_gram354_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x408240728042407174517120721082a998649254715470838073874270424051 box36647_15_gram354_run8_eq (box36647_15_gram354_run16_eq))

def box36647_15_gram354 : Tree 11 := .close 24 0x408240728042407174517120721082a99864925471547083807387427042405182a980a97495926586a4a96498649564
private theorem box36647_15_gram354_checked : box36647_15_gram354.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram353_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram354_run (by decide +kernel)

private def box36647_15_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram353_right.bind (run row36647Orientation.signs 8 0x40a8a098807387427042405182a980a97495926598649564))).map Grid.toRows)
private def box36647_15_gram355_run0 : Option (Grid 11) := box36647_15_gram355_run0Rows.map Grid.ofRows
private theorem box36647_15_gram355_run0_eq : (box36647_15_gram353_right.bind (run row36647Orientation.signs 8 0x40a8a098807387427042405182a980a97495926598649564)) = box36647_15_gram355_run0 := by decide +kernel

private def box36647_15_gram355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram355_run0.bind (run row36647Orientation.signs 4 0x40a8a09880738742))).map Grid.toRows)
private def box36647_15_gram355_run8 : Option (Grid 11) := box36647_15_gram355_run8Rows.map Grid.ofRows
private theorem box36647_15_gram355_run8_eq : (box36647_15_gram355_run0.bind (run row36647Orientation.signs 4 0x40a8a09880738742)) = box36647_15_gram355_run8 := by decide +kernel

private theorem box36647_15_gram355_run : box36647_15_gram353_right.bind (run row36647Orientation.signs 12 0x40a8a098807387427042405182a980a97495926598649564) = box36647_15_gram355_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x40a8a098807387427042405182a980a97495926598649564 box36647_15_gram355_run0_eq (box36647_15_gram355_run8_eq)

def box36647_15_gram355 : Tree 11 := .close 12 0x40a8a098807387427042405182a980a97495926598649564
private theorem box36647_15_gram355_checked : box36647_15_gram355.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram353_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram355_run (by decide +kernel)

def box36647_15_gram353 : Tree 11 := .split 16 0x90a186a4a9649154a0626052504240515021a4654265a1652165956461544251 4 6 (-194956254764688) box36647_15_gram354 box36647_15_gram355
private theorem box36647_15_gram353_checked : box36647_15_gram353.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram352_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram353_run box36647_15_gram353_left_eq box36647_15_gram353_right_eq box36647_15_gram354_checked box36647_15_gram355_checked

private def box36647_15_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram352_right.bind (run row36647Orientation.signs 8 0x90a186a4a9649154a052504240515021a46542652165956461544251))).map Grid.toRows)
private def box36647_15_gram356_run0 : Option (Grid 11) := box36647_15_gram356_run0Rows.map Grid.ofRows
private theorem box36647_15_gram356_run0_eq : (box36647_15_gram352_right.bind (run row36647Orientation.signs 8 0x90a186a4a9649154a052504240515021a46542652165956461544251)) = box36647_15_gram356_run0 := by decide +kernel

private def box36647_15_gram356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram356_run0.bind (run row36647Orientation.signs 6 0x90a186a4a9649154a0525042))).map Grid.toRows)
private def box36647_15_gram356_run8 : Option (Grid 11) := box36647_15_gram356_run8Rows.map Grid.ofRows
private theorem box36647_15_gram356_run8_eq : (box36647_15_gram356_run0.bind (run row36647Orientation.signs 6 0x90a186a4a9649154a0525042)) = box36647_15_gram356_run8 := by decide +kernel

private theorem box36647_15_gram356_run : box36647_15_gram352_right.bind (run row36647Orientation.signs 14 0x90a186a4a9649154a052504240515021a46542652165956461544251) = box36647_15_gram356_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x90a186a4a9649154a052504240515021a46542652165956461544251 box36647_15_gram356_run0_eq (box36647_15_gram356_run8_eq)

private def box36647_15_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram356_run8 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram356_left : Option (Grid 11) := box36647_15_gram356_leftRows.map Grid.ofRows
private theorem box36647_15_gram356_left_eq : splitChild? row36647Orientation.signs box36647_15_gram356_run8 0 0 4 6 (-194956254764688) false = box36647_15_gram356_left := by decide +kernel

private def box36647_15_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram356_run8 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram356_right : Option (Grid 11) := box36647_15_gram356_rightRows.map Grid.ofRows
private theorem box36647_15_gram356_right_eq : splitChild? row36647Orientation.signs box36647_15_gram356_run8 0 0 4 6 (-194956254764688) true = box36647_15_gram356_right := by decide +kernel

private def box36647_15_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram356_left.bind (run row36647Orientation.signs 8 0x7420421040a8a09870838073a06260528742704250424051502182a980a992a67495a4652165a9649864956486546154))).map Grid.toRows)
private def box36647_15_gram357_run0 : Option (Grid 11) := box36647_15_gram357_run0Rows.map Grid.ofRows
private theorem box36647_15_gram357_run0_eq : (box36647_15_gram356_left.bind (run row36647Orientation.signs 8 0x7420421040a8a09870838073a06260528742704250424051502182a980a992a67495a4652165a9649864956486546154)) = box36647_15_gram357_run0 := by decide +kernel

private def box36647_15_gram357_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram357_run0.bind (run row36647Orientation.signs 8 0x7420421040a8a09870838073a06260528742704250424051502182a980a992a6))).map Grid.toRows)
private def box36647_15_gram357_run8 : Option (Grid 11) := box36647_15_gram357_run8Rows.map Grid.ofRows
private theorem box36647_15_gram357_run8_eq : (box36647_15_gram357_run0.bind (run row36647Orientation.signs 8 0x7420421040a8a09870838073a06260528742704250424051502182a980a992a6)) = box36647_15_gram357_run8 := by decide +kernel

private def box36647_15_gram357_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram357_run8.bind (run row36647Orientation.signs 8 0x7420421040a8a09870838073a0626052))).map Grid.toRows)
private def box36647_15_gram357_run16 : Option (Grid 11) := box36647_15_gram357_run16Rows.map Grid.ofRows
private theorem box36647_15_gram357_run16_eq : (box36647_15_gram357_run8.bind (run row36647Orientation.signs 8 0x7420421040a8a09870838073a0626052)) = box36647_15_gram357_run16 := by decide +kernel

private theorem box36647_15_gram357_run : box36647_15_gram356_left.bind (run row36647Orientation.signs 24 0x7420421040a8a09870838073a06260528742704250424051502182a980a992a67495a4652165a9649864956486546154) = box36647_15_gram357_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x7420421040a8a09870838073a06260528742704250424051502182a980a992a67495a4652165a9649864956486546154 box36647_15_gram357_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x7420421040a8a09870838073a06260528742704250424051502182a980a992a6 box36647_15_gram357_run8_eq (box36647_15_gram357_run16_eq))

def box36647_15_gram357 : Tree 11 := .close 24 0x7420421040a8a09870838073a06260528742704250424051502182a980a992a67495a4652165a9649864956486546154
private theorem box36647_15_gram357_checked : box36647_15_gram357.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram356_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram357_run (by decide +kernel)

private def box36647_15_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram356_right.bind (run row36647Orientation.signs 8 0x40a8a084807387427042405182a980a97495926598649564))).map Grid.toRows)
private def box36647_15_gram358_run0 : Option (Grid 11) := box36647_15_gram358_run0Rows.map Grid.ofRows
private theorem box36647_15_gram358_run0_eq : (box36647_15_gram356_right.bind (run row36647Orientation.signs 8 0x40a8a084807387427042405182a980a97495926598649564)) = box36647_15_gram358_run0 := by decide +kernel

private def box36647_15_gram358_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram358_run0.bind (run row36647Orientation.signs 4 0x40a8a08480738742))).map Grid.toRows)
private def box36647_15_gram358_run8 : Option (Grid 11) := box36647_15_gram358_run8Rows.map Grid.ofRows
private theorem box36647_15_gram358_run8_eq : (box36647_15_gram358_run0.bind (run row36647Orientation.signs 4 0x40a8a08480738742)) = box36647_15_gram358_run8 := by decide +kernel

private theorem box36647_15_gram358_run : box36647_15_gram356_right.bind (run row36647Orientation.signs 12 0x40a8a084807387427042405182a980a97495926598649564) = box36647_15_gram358_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x40a8a084807387427042405182a980a97495926598649564 box36647_15_gram358_run0_eq (box36647_15_gram358_run8_eq)

def box36647_15_gram358 : Tree 11 := .close 12 0x40a8a084807387427042405182a980a97495926598649564
private theorem box36647_15_gram358_checked : box36647_15_gram358.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram356_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram358_run (by decide +kernel)

def box36647_15_gram356 : Tree 11 := .split 14 0x90a186a4a9649154a052504240515021a46542652165956461544251 4 6 (-194956254764688) box36647_15_gram357 box36647_15_gram358
private theorem box36647_15_gram356_checked : box36647_15_gram356.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram352_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram356_run box36647_15_gram356_left_eq box36647_15_gram356_right_eq box36647_15_gram357_checked box36647_15_gram358_checked

def box36647_15_gram352 : Tree 11 := .split 1 0xa265 4 5 (96727131219248) box36647_15_gram353 box36647_15_gram356
private theorem box36647_15_gram352_checked : box36647_15_gram352.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram351_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram352_run box36647_15_gram352_left_eq box36647_15_gram352_right_eq box36647_15_gram353_checked box36647_15_gram356_checked

private def box36647_15_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram351_right.bind (run row36647Orientation.signs 4 0x7495a26595646152))).map Grid.toRows)
private def box36647_15_gram359_run0 : Option (Grid 11) := box36647_15_gram359_run0Rows.map Grid.ofRows
private theorem box36647_15_gram359_run0_eq : (box36647_15_gram351_right.bind (run row36647Orientation.signs 4 0x7495a26595646152)) = box36647_15_gram359_run0 := by decide +kernel

private theorem box36647_15_gram359_run : box36647_15_gram351_right.bind (run row36647Orientation.signs 4 0x7495a26595646152) = box36647_15_gram359_run0 :=
  box36647_15_gram359_run0_eq

private def box36647_15_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram359_run0 0 0 4 5 (96727131219248) false).map Grid.toRows)
private def box36647_15_gram359_left : Option (Grid 11) := box36647_15_gram359_leftRows.map Grid.ofRows
private theorem box36647_15_gram359_left_eq : splitChild? row36647Orientation.signs box36647_15_gram359_run0 0 0 4 5 (96727131219248) false = box36647_15_gram359_left := by decide +kernel

private def box36647_15_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram359_run0 0 0 4 5 (96727131219248) true).map Grid.toRows)
private def box36647_15_gram359_right : Option (Grid 11) := box36647_15_gram359_rightRows.map Grid.ofRows
private theorem box36647_15_gram359_right_eq : splitChild? row36647Orientation.signs box36647_15_gram359_run0 0 0 4 5 (96727131219248) true = box36647_15_gram359_right := by decide +kernel

private def box36647_15_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram359_left.bind (run row36647Orientation.signs 8 0x72a5a765a79176919154a0525042a961405150217195a4654265216595647654915461544251))).map Grid.toRows)
private def box36647_15_gram360_run0 : Option (Grid 11) := box36647_15_gram360_run0Rows.map Grid.ofRows
private theorem box36647_15_gram360_run0_eq : (box36647_15_gram359_left.bind (run row36647Orientation.signs 8 0x72a5a765a79176919154a0525042a961405150217195a4654265216595647654915461544251)) = box36647_15_gram360_run0 := by decide +kernel

private def box36647_15_gram360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram360_run0.bind (run row36647Orientation.signs 8 0x72a5a765a79176919154a0525042a961405150217195))).map Grid.toRows)
private def box36647_15_gram360_run8 : Option (Grid 11) := box36647_15_gram360_run8Rows.map Grid.ofRows
private theorem box36647_15_gram360_run8_eq : (box36647_15_gram360_run0.bind (run row36647Orientation.signs 8 0x72a5a765a79176919154a0525042a961405150217195)) = box36647_15_gram360_run8 := by decide +kernel

private def box36647_15_gram360_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram360_run8.bind (run row36647Orientation.signs 3 0x72a5a765a791))).map Grid.toRows)
private def box36647_15_gram360_run16 : Option (Grid 11) := box36647_15_gram360_run16Rows.map Grid.ofRows
private theorem box36647_15_gram360_run16_eq : (box36647_15_gram360_run8.bind (run row36647Orientation.signs 3 0x72a5a765a791)) = box36647_15_gram360_run16 := by decide +kernel

private theorem box36647_15_gram360_run : box36647_15_gram359_left.bind (run row36647Orientation.signs 19 0x72a5a765a79176919154a0525042a961405150217195a4654265216595647654915461544251) = box36647_15_gram360_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x72a5a765a79176919154a0525042a961405150217195a4654265216595647654915461544251 box36647_15_gram360_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x72a5a765a79176919154a0525042a961405150217195 box36647_15_gram360_run8_eq (box36647_15_gram360_run16_eq))

private def box36647_15_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram360_run16 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram360_left : Option (Grid 11) := box36647_15_gram360_leftRows.map Grid.ofRows
private theorem box36647_15_gram360_left_eq : splitChild? row36647Orientation.signs box36647_15_gram360_run16 0 0 4 6 (-194956254764688) false = box36647_15_gram360_left := by decide +kernel

private def box36647_15_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram360_run16 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram360_right : Option (Grid 11) := box36647_15_gram360_rightRows.map Grid.ofRows
private theorem box36647_15_gram360_right_eq : splitChild? row36647Orientation.signs box36647_15_gram360_run16 0 0 4 6 (-194956254764688) true = box36647_15_gram360_right := by decide +kernel

private def box36647_15_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram360_left.bind (run row36647Orientation.signs 8 0x40a88073a0628742704260a14051821082a981a980a990a8a098a084a96498648073a052605287427042504290a14051502182a942a67495a465216586a48694a964986495646154))).map Grid.toRows)
private def box36647_15_gram361_run0 : Option (Grid 11) := box36647_15_gram361_run0Rows.map Grid.ofRows
private theorem box36647_15_gram361_run0_eq : (box36647_15_gram360_left.bind (run row36647Orientation.signs 8 0x40a88073a0628742704260a14051821082a981a980a990a8a098a084a96498648073a052605287427042504290a14051502182a942a67495a465216586a48694a964986495646154)) = box36647_15_gram361_run0 := by decide +kernel

private def box36647_15_gram361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram361_run0.bind (run row36647Orientation.signs 8 0x40a88073a0628742704260a14051821082a981a980a990a8a098a084a96498648073a052605287427042504290a14051502182a942a67495))).map Grid.toRows)
private def box36647_15_gram361_run8 : Option (Grid 11) := box36647_15_gram361_run8Rows.map Grid.ofRows
private theorem box36647_15_gram361_run8_eq : (box36647_15_gram361_run0.bind (run row36647Orientation.signs 8 0x40a88073a0628742704260a14051821082a981a980a990a8a098a084a96498648073a052605287427042504290a14051502182a942a67495)) = box36647_15_gram361_run8 := by decide +kernel

private def box36647_15_gram361_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram361_run8.bind (run row36647Orientation.signs 8 0x40a88073a0628742704260a14051821082a981a980a990a8a098a084a96498648073a05260528742))).map Grid.toRows)
private def box36647_15_gram361_run16 : Option (Grid 11) := box36647_15_gram361_run16Rows.map Grid.ofRows
private theorem box36647_15_gram361_run16_eq : (box36647_15_gram361_run8.bind (run row36647Orientation.signs 8 0x40a88073a0628742704260a14051821082a981a980a990a8a098a084a96498648073a05260528742)) = box36647_15_gram361_run16 := by decide +kernel

private def box36647_15_gram361_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram361_run16.bind (run row36647Orientation.signs 8 0x40a88073a0628742704260a14051821082a981a980a990a8))).map Grid.toRows)
private def box36647_15_gram361_run24 : Option (Grid 11) := box36647_15_gram361_run24Rows.map Grid.ofRows
private theorem box36647_15_gram361_run24_eq : (box36647_15_gram361_run16.bind (run row36647Orientation.signs 8 0x40a88073a0628742704260a14051821082a981a980a990a8)) = box36647_15_gram361_run24 := by decide +kernel

private def box36647_15_gram361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram361_run24.bind (run row36647Orientation.signs 4 0x40a88073a0628742))).map Grid.toRows)
private def box36647_15_gram361_run32 : Option (Grid 11) := box36647_15_gram361_run32Rows.map Grid.ofRows
private theorem box36647_15_gram361_run32_eq : (box36647_15_gram361_run24.bind (run row36647Orientation.signs 4 0x40a88073a0628742)) = box36647_15_gram361_run32 := by decide +kernel

private theorem box36647_15_gram361_run : box36647_15_gram360_left.bind (run row36647Orientation.signs 36 0x40a88073a0628742704260a14051821082a981a980a990a8a098a084a96498648073a052605287427042504290a14051502182a942a67495a465216586a48694a964986495646154) = box36647_15_gram361_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x40a88073a0628742704260a14051821082a981a980a990a8a098a084a96498648073a052605287427042504290a14051502182a942a67495a465216586a48694a964986495646154 box36647_15_gram361_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x40a88073a0628742704260a14051821082a981a980a990a8a098a084a96498648073a052605287427042504290a14051502182a942a67495 box36647_15_gram361_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x40a88073a0628742704260a14051821082a981a980a990a8a098a084a96498648073a05260528742 box36647_15_gram361_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x40a88073a0628742704260a14051821082a981a980a990a8 box36647_15_gram361_run24_eq (box36647_15_gram361_run32_eq))))

def box36647_15_gram361 : Tree 11 := .close 36 0x40a88073a0628742704260a14051821082a981a980a990a8a098a084a96498648073a052605287427042504290a14051502182a942a67495a465216586a48694a964986495646154
private theorem box36647_15_gram361_checked : box36647_15_gram361.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram360_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram361_run (by decide +kernel)

private def box36647_15_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram360_right.bind (run row36647Orientation.signs 8 0x40a8a084807387427042405182a642a67495a4659564))).map Grid.toRows)
private def box36647_15_gram362_run0 : Option (Grid 11) := box36647_15_gram362_run0Rows.map Grid.ofRows
private theorem box36647_15_gram362_run0_eq : (box36647_15_gram360_right.bind (run row36647Orientation.signs 8 0x40a8a084807387427042405182a642a67495a4659564)) = box36647_15_gram362_run0 := by decide +kernel

private def box36647_15_gram362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram362_run0.bind (run row36647Orientation.signs 3 0x40a8a0848073))).map Grid.toRows)
private def box36647_15_gram362_run8 : Option (Grid 11) := box36647_15_gram362_run8Rows.map Grid.ofRows
private theorem box36647_15_gram362_run8_eq : (box36647_15_gram362_run0.bind (run row36647Orientation.signs 3 0x40a8a0848073)) = box36647_15_gram362_run8 := by decide +kernel

private theorem box36647_15_gram362_run : box36647_15_gram360_right.bind (run row36647Orientation.signs 11 0x40a8a084807387427042405182a642a67495a4659564) = box36647_15_gram362_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x40a8a084807387427042405182a642a67495a4659564 box36647_15_gram362_run0_eq (box36647_15_gram362_run8_eq)

def box36647_15_gram362 : Tree 11 := .close 11 0x40a8a084807387427042405182a642a67495a4659564
private theorem box36647_15_gram362_checked : box36647_15_gram362.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram360_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram362_run (by decide +kernel)

def box36647_15_gram360 : Tree 11 := .split 19 0x72a5a765a79176919154a0525042a961405150217195a4654265216595647654915461544251 4 6 (-194956254764688) box36647_15_gram361 box36647_15_gram362
private theorem box36647_15_gram360_checked : box36647_15_gram360.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram359_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram360_run box36647_15_gram360_left_eq box36647_15_gram360_right_eq box36647_15_gram361_checked box36647_15_gram362_checked

private def box36647_15_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram359_right.bind (run row36647Orientation.signs 8 0x90a1a96172a5a76586a49154a0525042a7917691a961405150217195a46542652165956476549154815461544251))).map Grid.toRows)
private def box36647_15_gram363_run0 : Option (Grid 11) := box36647_15_gram363_run0Rows.map Grid.ofRows
private theorem box36647_15_gram363_run0_eq : (box36647_15_gram359_right.bind (run row36647Orientation.signs 8 0x90a1a96172a5a76586a49154a0525042a7917691a961405150217195a46542652165956476549154815461544251)) = box36647_15_gram363_run0 := by decide +kernel

private def box36647_15_gram363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram363_run0.bind (run row36647Orientation.signs 8 0x90a1a96172a5a76586a49154a0525042a7917691a961405150217195a465))).map Grid.toRows)
private def box36647_15_gram363_run8 : Option (Grid 11) := box36647_15_gram363_run8Rows.map Grid.ofRows
private theorem box36647_15_gram363_run8_eq : (box36647_15_gram363_run0.bind (run row36647Orientation.signs 8 0x90a1a96172a5a76586a49154a0525042a7917691a961405150217195a465)) = box36647_15_gram363_run8 := by decide +kernel

private def box36647_15_gram363_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram363_run8.bind (run row36647Orientation.signs 7 0x90a1a96172a5a76586a49154a052))).map Grid.toRows)
private def box36647_15_gram363_run16 : Option (Grid 11) := box36647_15_gram363_run16Rows.map Grid.ofRows
private theorem box36647_15_gram363_run16_eq : (box36647_15_gram363_run8.bind (run row36647Orientation.signs 7 0x90a1a96172a5a76586a49154a052)) = box36647_15_gram363_run16 := by decide +kernel

private theorem box36647_15_gram363_run : box36647_15_gram359_right.bind (run row36647Orientation.signs 23 0x90a1a96172a5a76586a49154a0525042a7917691a961405150217195a46542652165956476549154815461544251) = box36647_15_gram363_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x90a1a96172a5a76586a49154a0525042a7917691a961405150217195a46542652165956476549154815461544251 box36647_15_gram363_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x90a1a96172a5a76586a49154a0525042a7917691a961405150217195a465 box36647_15_gram363_run8_eq (box36647_15_gram363_run16_eq))

private def box36647_15_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram363_run16 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram363_left : Option (Grid 11) := box36647_15_gram363_leftRows.map Grid.ofRows
private theorem box36647_15_gram363_left_eq : splitChild? row36647Orientation.signs box36647_15_gram363_run16 0 0 4 6 (-194956254764688) false = box36647_15_gram363_left := by decide +kernel

private def box36647_15_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram363_run16 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram363_right : Option (Grid 11) := box36647_15_gram363_rightRows.map Grid.ofRows
private theorem box36647_15_gram363_right_eq : splitChild? row36647Orientation.signs box36647_15_gram363_run16 0 0 4 6 (-194956254764688) true = box36647_15_gram363_right := by decide +kernel

private def box36647_15_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram363_left.bind (run row36647Orientation.signs 8 0x8472745287428732824072403240431082a940a8a09892a69864708380738742a0427042a9614051821081a980a990a886a4a084a96498649254915480738742a0427042504240515021312086a980a982a67495a465216586a49864956486546154))).map Grid.toRows)
private def box36647_15_gram364_run0 : Option (Grid 11) := box36647_15_gram364_run0Rows.map Grid.ofRows
private theorem box36647_15_gram364_run0_eq : (box36647_15_gram363_left.bind (run row36647Orientation.signs 8 0x8472745287428732824072403240431082a940a8a09892a69864708380738742a0427042a9614051821081a980a990a886a4a084a96498649254915480738742a0427042504240515021312086a980a982a67495a465216586a49864956486546154)) = box36647_15_gram364_run0 := by decide +kernel

private def box36647_15_gram364_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram364_run0.bind (run row36647Orientation.signs 8 0x8472745287428732824072403240431082a940a8a09892a69864708380738742a0427042a9614051821081a980a990a886a4a084a96498649254915480738742a0427042504240515021312086a980a982a6))).map Grid.toRows)
private def box36647_15_gram364_run8 : Option (Grid 11) := box36647_15_gram364_run8Rows.map Grid.ofRows
private theorem box36647_15_gram364_run8_eq : (box36647_15_gram364_run0.bind (run row36647Orientation.signs 8 0x8472745287428732824072403240431082a940a8a09892a69864708380738742a0427042a9614051821081a980a990a886a4a084a96498649254915480738742a0427042504240515021312086a980a982a6)) = box36647_15_gram364_run8 := by decide +kernel

private def box36647_15_gram364_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram364_run8.bind (run row36647Orientation.signs 8 0x8472745287428732824072403240431082a940a8a09892a69864708380738742a0427042a9614051821081a980a990a886a4a084a96498649254915480738742a042))).map Grid.toRows)
private def box36647_15_gram364_run16 : Option (Grid 11) := box36647_15_gram364_run16Rows.map Grid.ofRows
private theorem box36647_15_gram364_run16_eq : (box36647_15_gram364_run8.bind (run row36647Orientation.signs 8 0x8472745287428732824072403240431082a940a8a09892a69864708380738742a0427042a9614051821081a980a990a886a4a084a96498649254915480738742a042)) = box36647_15_gram364_run16 := by decide +kernel

private def box36647_15_gram364_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram364_run16.bind (run row36647Orientation.signs 8 0x8472745287428732824072403240431082a940a8a09892a69864708380738742a0427042a9614051821081a980a990a886a4))).map Grid.toRows)
private def box36647_15_gram364_run24 : Option (Grid 11) := box36647_15_gram364_run24Rows.map Grid.ofRows
private theorem box36647_15_gram364_run24_eq : (box36647_15_gram364_run16.bind (run row36647Orientation.signs 8 0x8472745287428732824072403240431082a940a8a09892a69864708380738742a0427042a9614051821081a980a990a886a4)) = box36647_15_gram364_run24 := by decide +kernel

private def box36647_15_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram364_run24.bind (run row36647Orientation.signs 8 0x8472745287428732824072403240431082a940a8a09892a69864708380738742a042))).map Grid.toRows)
private def box36647_15_gram364_run32 : Option (Grid 11) := box36647_15_gram364_run32Rows.map Grid.ofRows
private theorem box36647_15_gram364_run32_eq : (box36647_15_gram364_run24.bind (run row36647Orientation.signs 8 0x8472745287428732824072403240431082a940a8a09892a69864708380738742a042)) = box36647_15_gram364_run32 := by decide +kernel

private def box36647_15_gram364_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram364_run32.bind (run row36647Orientation.signs 8 0x8472745287428732824072403240431082a9))).map Grid.toRows)
private def box36647_15_gram364_run40 : Option (Grid 11) := box36647_15_gram364_run40Rows.map Grid.ofRows
private theorem box36647_15_gram364_run40_eq : (box36647_15_gram364_run32.bind (run row36647Orientation.signs 8 0x8472745287428732824072403240431082a9)) = box36647_15_gram364_run40 := by decide +kernel

private def box36647_15_gram364_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram364_run40.bind (run row36647Orientation.signs 1 0x8472))).map Grid.toRows)
private def box36647_15_gram364_run48 : Option (Grid 11) := box36647_15_gram364_run48Rows.map Grid.ofRows
private theorem box36647_15_gram364_run48_eq : (box36647_15_gram364_run40.bind (run row36647Orientation.signs 1 0x8472)) = box36647_15_gram364_run48 := by decide +kernel

private theorem box36647_15_gram364_run : box36647_15_gram363_left.bind (run row36647Orientation.signs 49 0x8472745287428732824072403240431082a940a8a09892a69864708380738742a0427042a9614051821081a980a990a886a4a084a96498649254915480738742a0427042504240515021312086a980a982a67495a465216586a49864956486546154) = box36647_15_gram364_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x8472745287428732824072403240431082a940a8a09892a69864708380738742a0427042a9614051821081a980a990a886a4a084a96498649254915480738742a0427042504240515021312086a980a982a67495a465216586a49864956486546154 box36647_15_gram364_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x8472745287428732824072403240431082a940a8a09892a69864708380738742a0427042a9614051821081a980a990a886a4a084a96498649254915480738742a0427042504240515021312086a980a982a6 box36647_15_gram364_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x8472745287428732824072403240431082a940a8a09892a69864708380738742a0427042a9614051821081a980a990a886a4a084a96498649254915480738742a042 box36647_15_gram364_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x8472745287428732824072403240431082a940a8a09892a69864708380738742a0427042a9614051821081a980a990a886a4 box36647_15_gram364_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x8472745287428732824072403240431082a940a8a09892a69864708380738742a042 box36647_15_gram364_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x8472745287428732824072403240431082a9 box36647_15_gram364_run40_eq (box36647_15_gram364_run48_eq))))))

def box36647_15_gram364 : Tree 11 := .close 49 0x8472745287428732824072403240431082a940a8a09892a69864708380738742a0427042a9614051821081a980a990a886a4a084a96498649254915480738742a0427042504240515021312086a980a982a67495a465216586a49864956486546154
private theorem box36647_15_gram364_checked : box36647_15_gram364.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram363_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram364_run (by decide +kernel)

private def box36647_15_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram363_right.bind (run row36647Orientation.signs 8 0x40a8a084807387427042405182a942a6749598649564))).map Grid.toRows)
private def box36647_15_gram365_run0 : Option (Grid 11) := box36647_15_gram365_run0Rows.map Grid.ofRows
private theorem box36647_15_gram365_run0_eq : (box36647_15_gram363_right.bind (run row36647Orientation.signs 8 0x40a8a084807387427042405182a942a6749598649564)) = box36647_15_gram365_run0 := by decide +kernel

private def box36647_15_gram365_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram365_run0.bind (run row36647Orientation.signs 3 0x40a8a0848073))).map Grid.toRows)
private def box36647_15_gram365_run8 : Option (Grid 11) := box36647_15_gram365_run8Rows.map Grid.ofRows
private theorem box36647_15_gram365_run8_eq : (box36647_15_gram365_run0.bind (run row36647Orientation.signs 3 0x40a8a0848073)) = box36647_15_gram365_run8 := by decide +kernel

private theorem box36647_15_gram365_run : box36647_15_gram363_right.bind (run row36647Orientation.signs 11 0x40a8a084807387427042405182a942a6749598649564) = box36647_15_gram365_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x40a8a084807387427042405182a942a6749598649564 box36647_15_gram365_run0_eq (box36647_15_gram365_run8_eq)

def box36647_15_gram365 : Tree 11 := .close 11 0x40a8a084807387427042405182a942a6749598649564
private theorem box36647_15_gram365_checked : box36647_15_gram365.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram363_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram365_run (by decide +kernel)

def box36647_15_gram363 : Tree 11 := .split 23 0x90a1a96172a5a76586a49154a0525042a7917691a961405150217195a46542652165956476549154815461544251 4 6 (-194956254764688) box36647_15_gram364 box36647_15_gram365
private theorem box36647_15_gram363_checked : box36647_15_gram363.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram359_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram363_run box36647_15_gram363_left_eq box36647_15_gram363_right_eq box36647_15_gram364_checked box36647_15_gram365_checked

def box36647_15_gram359 : Tree 11 := .split 4 0x7495a26595646152 4 5 (96727131219248) box36647_15_gram360 box36647_15_gram363
private theorem box36647_15_gram359_checked : box36647_15_gram359.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram351_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram359_run box36647_15_gram359_left_eq box36647_15_gram359_right_eq box36647_15_gram360_checked box36647_15_gram363_checked

def box36647_15_gram351 : Tree 11 := .split 6 0x905191545021216586949564 5 6 (66030530111298) box36647_15_gram352 box36647_15_gram359
private theorem box36647_15_gram351_checked : box36647_15_gram351.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram350_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram351_run box36647_15_gram351_left_eq box36647_15_gram351_right_eq box36647_15_gram352_checked box36647_15_gram359_checked

private theorem box36647_15_gram366_run : box36647_15_gram350_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram350_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram350_right

private def box36647_15_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram350_right 0 0 5 6 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram366_left : Option (Grid 11) := box36647_15_gram366_leftRows.map Grid.ofRows
private theorem box36647_15_gram366_left_eq : splitChild? row36647Orientation.signs box36647_15_gram350_right 0 0 5 6 (66030530111298) false = box36647_15_gram366_left := by decide +kernel

private def box36647_15_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram350_right 0 0 5 6 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram366_right : Option (Grid 11) := box36647_15_gram366_rightRows.map Grid.ofRows
private theorem box36647_15_gram366_right_eq : splitChild? row36647Orientation.signs box36647_15_gram350_right 0 0 5 6 (66030530111298) true = box36647_15_gram366_right := by decide +kernel

private def box36647_15_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram366_left.bind (run row36647Orientation.signs 8 0x986486a4a9645021a465a2654265216595646154))).map Grid.toRows)
private def box36647_15_gram367_run0 : Option (Grid 11) := box36647_15_gram367_run0Rows.map Grid.ofRows
private theorem box36647_15_gram367_run0_eq : (box36647_15_gram366_left.bind (run row36647Orientation.signs 8 0x986486a4a9645021a465a2654265216595646154)) = box36647_15_gram367_run0 := by decide +kernel

private def box36647_15_gram367_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram367_run0.bind (run row36647Orientation.signs 2 0x986486a4))).map Grid.toRows)
private def box36647_15_gram367_run8 : Option (Grid 11) := box36647_15_gram367_run8Rows.map Grid.ofRows
private theorem box36647_15_gram367_run8_eq : (box36647_15_gram367_run0.bind (run row36647Orientation.signs 2 0x986486a4)) = box36647_15_gram367_run8 := by decide +kernel

private theorem box36647_15_gram367_run : box36647_15_gram366_left.bind (run row36647Orientation.signs 10 0x986486a4a9645021a465a2654265216595646154) = box36647_15_gram367_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x986486a4a9645021a465a2654265216595646154 box36647_15_gram367_run0_eq (box36647_15_gram367_run8_eq)

private def box36647_15_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram367_run8 0 0 4 5 (96727131219248) false).map Grid.toRows)
private def box36647_15_gram367_left : Option (Grid 11) := box36647_15_gram367_leftRows.map Grid.ofRows
private theorem box36647_15_gram367_left_eq : splitChild? row36647Orientation.signs box36647_15_gram367_run8 0 0 4 5 (96727131219248) false = box36647_15_gram367_left := by decide +kernel

private def box36647_15_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram367_run8 0 0 4 5 (96727131219248) true).map Grid.toRows)
private def box36647_15_gram367_right : Option (Grid 11) := box36647_15_gram367_rightRows.map Grid.ofRows
private theorem box36647_15_gram367_right_eq : splitChild? row36647Orientation.signs box36647_15_gram367_run8 0 0 4 5 (96727131219248) true = box36647_15_gram367_right := by decide +kernel

private def box36647_15_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram367_left.bind (run row36647Orientation.signs 8 0x40a880a4a0848073a06260528742704250424051502182a97495a46542652165956492546154504242514051))).map Grid.toRows)
private def box36647_15_gram368_run0 : Option (Grid 11) := box36647_15_gram368_run0Rows.map Grid.ofRows
private theorem box36647_15_gram368_run0_eq : (box36647_15_gram367_left.bind (run row36647Orientation.signs 8 0x40a880a4a0848073a06260528742704250424051502182a97495a46542652165956492546154504242514051)) = box36647_15_gram368_run0 := by decide +kernel

private def box36647_15_gram368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram368_run0.bind (run row36647Orientation.signs 8 0x40a880a4a0848073a06260528742704250424051502182a97495a465))).map Grid.toRows)
private def box36647_15_gram368_run8 : Option (Grid 11) := box36647_15_gram368_run8Rows.map Grid.ofRows
private theorem box36647_15_gram368_run8_eq : (box36647_15_gram368_run0.bind (run row36647Orientation.signs 8 0x40a880a4a0848073a06260528742704250424051502182a97495a465)) = box36647_15_gram368_run8 := by decide +kernel

private def box36647_15_gram368_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram368_run8.bind (run row36647Orientation.signs 6 0x40a880a4a0848073a0626052))).map Grid.toRows)
private def box36647_15_gram368_run16 : Option (Grid 11) := box36647_15_gram368_run16Rows.map Grid.ofRows
private theorem box36647_15_gram368_run16_eq : (box36647_15_gram368_run8.bind (run row36647Orientation.signs 6 0x40a880a4a0848073a0626052)) = box36647_15_gram368_run16 := by decide +kernel

private theorem box36647_15_gram368_run : box36647_15_gram367_left.bind (run row36647Orientation.signs 22 0x40a880a4a0848073a06260528742704250424051502182a97495a46542652165956492546154504242514051) = box36647_15_gram368_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x40a880a4a0848073a06260528742704250424051502182a97495a46542652165956492546154504242514051 box36647_15_gram368_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x40a880a4a0848073a06260528742704250424051502182a97495a465 box36647_15_gram368_run8_eq (box36647_15_gram368_run16_eq))

def box36647_15_gram368 : Tree 11 := .close 22 0x40a880a4a0848073a06260528742704250424051502182a97495a46542652165956492546154504242514051
private theorem box36647_15_gram368_checked : box36647_15_gram368.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram367_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram368_run (by decide +kernel)

private def box36647_15_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram367_right.bind (run row36647Orientation.signs 8 0x40a8a0848073a062605287427042405182a97495426595649254504242514051))).map Grid.toRows)
private def box36647_15_gram369_run0 : Option (Grid 11) := box36647_15_gram369_run0Rows.map Grid.ofRows
private theorem box36647_15_gram369_run0_eq : (box36647_15_gram367_right.bind (run row36647Orientation.signs 8 0x40a8a0848073a062605287427042405182a97495426595649254504242514051)) = box36647_15_gram369_run0 := by decide +kernel

private def box36647_15_gram369_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram369_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073a0626052874270424051))).map Grid.toRows)
private def box36647_15_gram369_run8 : Option (Grid 11) := box36647_15_gram369_run8Rows.map Grid.ofRows
private theorem box36647_15_gram369_run8_eq : (box36647_15_gram369_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073a0626052874270424051)) = box36647_15_gram369_run8 := by decide +kernel

private theorem box36647_15_gram369_run : box36647_15_gram367_right.bind (run row36647Orientation.signs 16 0x40a8a0848073a062605287427042405182a97495426595649254504242514051) = box36647_15_gram369_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x40a8a0848073a062605287427042405182a97495426595649254504242514051 box36647_15_gram369_run0_eq (box36647_15_gram369_run8_eq)

def box36647_15_gram369 : Tree 11 := .close 16 0x40a8a0848073a062605287427042405182a97495426595649254504242514051
private theorem box36647_15_gram369_checked : box36647_15_gram369.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram367_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram369_run (by decide +kernel)

def box36647_15_gram367 : Tree 11 := .split 10 0x986486a4a9645021a465a2654265216595646154 4 5 (96727131219248) box36647_15_gram368 box36647_15_gram369
private theorem box36647_15_gram367_checked : box36647_15_gram367.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram366_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram367_run box36647_15_gram367_left_eq box36647_15_gram367_right_eq box36647_15_gram368_checked box36647_15_gram369_checked

private def box36647_15_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram366_right.bind (run row36647Orientation.signs 8 0x9864a9619154502182a6a26542652165956461546152))).map Grid.toRows)
private def box36647_15_gram370_run0 : Option (Grid 11) := box36647_15_gram370_run0Rows.map Grid.ofRows
private theorem box36647_15_gram370_run0_eq : (box36647_15_gram366_right.bind (run row36647Orientation.signs 8 0x9864a9619154502182a6a26542652165956461546152)) = box36647_15_gram370_run0 := by decide +kernel

private def box36647_15_gram370_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram370_run0.bind (run row36647Orientation.signs 3 0x9864a9619154))).map Grid.toRows)
private def box36647_15_gram370_run8 : Option (Grid 11) := box36647_15_gram370_run8Rows.map Grid.ofRows
private theorem box36647_15_gram370_run8_eq : (box36647_15_gram370_run0.bind (run row36647Orientation.signs 3 0x9864a9619154)) = box36647_15_gram370_run8 := by decide +kernel

private theorem box36647_15_gram370_run : box36647_15_gram366_right.bind (run row36647Orientation.signs 11 0x9864a9619154502182a6a26542652165956461546152) = box36647_15_gram370_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x9864a9619154502182a6a26542652165956461546152 box36647_15_gram370_run0_eq (box36647_15_gram370_run8_eq)

private def box36647_15_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram370_run8 0 0 4 5 (96727131219248) false).map Grid.toRows)
private def box36647_15_gram370_left : Option (Grid 11) := box36647_15_gram370_leftRows.map Grid.ofRows
private theorem box36647_15_gram370_left_eq : splitChild? row36647Orientation.signs box36647_15_gram370_run8 0 0 4 5 (96727131219248) false = box36647_15_gram370_left := by decide +kernel

private def box36647_15_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram370_run8 0 0 4 5 (96727131219248) true).map Grid.toRows)
private def box36647_15_gram370_right : Option (Grid 11) := box36647_15_gram370_rightRows.map Grid.ofRows
private theorem box36647_15_gram370_right_eq : splitChild? row36647Orientation.signs box36647_15_gram370_run8 0 0 4 5 (96727131219248) true = box36647_15_gram370_right := by decide +kernel

private def box36647_15_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram370_left.bind (run row36647Orientation.signs 8 0x40a8a0848073a0626052874270424051804182a981a97495a465426595649254504242514051))).map Grid.toRows)
private def box36647_15_gram371_run0 : Option (Grid 11) := box36647_15_gram371_run0Rows.map Grid.ofRows
private theorem box36647_15_gram371_run0_eq : (box36647_15_gram370_left.bind (run row36647Orientation.signs 8 0x40a8a0848073a0626052874270424051804182a981a97495a465426595649254504242514051)) = box36647_15_gram371_run0 := by decide +kernel

private def box36647_15_gram371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram371_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073a0626052874270424051804182a981a9))).map Grid.toRows)
private def box36647_15_gram371_run8 : Option (Grid 11) := box36647_15_gram371_run8Rows.map Grid.ofRows
private theorem box36647_15_gram371_run8_eq : (box36647_15_gram371_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073a0626052874270424051804182a981a9)) = box36647_15_gram371_run8 := by decide +kernel

private def box36647_15_gram371_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram371_run8.bind (run row36647Orientation.signs 3 0x40a8a0848073))).map Grid.toRows)
private def box36647_15_gram371_run16 : Option (Grid 11) := box36647_15_gram371_run16Rows.map Grid.ofRows
private theorem box36647_15_gram371_run16_eq : (box36647_15_gram371_run8.bind (run row36647Orientation.signs 3 0x40a8a0848073)) = box36647_15_gram371_run16 := by decide +kernel

private theorem box36647_15_gram371_run : box36647_15_gram370_left.bind (run row36647Orientation.signs 19 0x40a8a0848073a0626052874270424051804182a981a97495a465426595649254504242514051) = box36647_15_gram371_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x40a8a0848073a0626052874270424051804182a981a97495a465426595649254504242514051 box36647_15_gram371_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x40a8a0848073a0626052874270424051804182a981a9 box36647_15_gram371_run8_eq (box36647_15_gram371_run16_eq))

def box36647_15_gram371 : Tree 11 := .close 19 0x40a8a0848073a0626052874270424051804182a981a97495a465426595649254504242514051
private theorem box36647_15_gram371_checked : box36647_15_gram371.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram370_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram371_run (by decide +kernel)

private def box36647_15_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram370_right.bind (run row36647Orientation.signs 8 0x40a8a0848073a0528742704250424051804181a97495a465426582a495648254a452504242514051))).map Grid.toRows)
private def box36647_15_gram372_run0 : Option (Grid 11) := box36647_15_gram372_run0Rows.map Grid.ofRows
private theorem box36647_15_gram372_run0_eq : (box36647_15_gram370_right.bind (run row36647Orientation.signs 8 0x40a8a0848073a0528742704250424051804181a97495a465426582a495648254a452504242514051)) = box36647_15_gram372_run0 := by decide +kernel

private def box36647_15_gram372_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram372_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073a0528742704250424051804181a97495a465))).map Grid.toRows)
private def box36647_15_gram372_run8 : Option (Grid 11) := box36647_15_gram372_run8Rows.map Grid.ofRows
private theorem box36647_15_gram372_run8_eq : (box36647_15_gram372_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073a0528742704250424051804181a97495a465)) = box36647_15_gram372_run8 := by decide +kernel

private def box36647_15_gram372_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram372_run8.bind (run row36647Orientation.signs 4 0x40a8a0848073a052))).map Grid.toRows)
private def box36647_15_gram372_run16 : Option (Grid 11) := box36647_15_gram372_run16Rows.map Grid.ofRows
private theorem box36647_15_gram372_run16_eq : (box36647_15_gram372_run8.bind (run row36647Orientation.signs 4 0x40a8a0848073a052)) = box36647_15_gram372_run16 := by decide +kernel

private theorem box36647_15_gram372_run : box36647_15_gram370_right.bind (run row36647Orientation.signs 20 0x40a8a0848073a0528742704250424051804181a97495a465426582a495648254a452504242514051) = box36647_15_gram372_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x40a8a0848073a0528742704250424051804181a97495a465426582a495648254a452504242514051 box36647_15_gram372_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x40a8a0848073a0528742704250424051804181a97495a465 box36647_15_gram372_run8_eq (box36647_15_gram372_run16_eq))

def box36647_15_gram372 : Tree 11 := .close 20 0x40a8a0848073a0528742704250424051804181a97495a465426582a495648254a452504242514051
private theorem box36647_15_gram372_checked : box36647_15_gram372.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram370_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram372_run (by decide +kernel)

def box36647_15_gram370 : Tree 11 := .split 11 0x9864a9619154502182a6a26542652165956461546152 4 5 (96727131219248) box36647_15_gram371 box36647_15_gram372
private theorem box36647_15_gram370_checked : box36647_15_gram370.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram366_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram370_run box36647_15_gram370_left_eq box36647_15_gram370_right_eq box36647_15_gram371_checked box36647_15_gram372_checked

def box36647_15_gram366 : Tree 11 := .split 0 0x0 5 6 (66030530111298) box36647_15_gram367 box36647_15_gram370
private theorem box36647_15_gram366_checked : box36647_15_gram366.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram350_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram366_run box36647_15_gram366_left_eq box36647_15_gram366_right_eq box36647_15_gram367_checked box36647_15_gram370_checked

def box36647_15_gram350 : Tree 11 := .split 4 0x21a6615461949154 4 6 (-188816934543098) box36647_15_gram351 box36647_15_gram366
theorem box36647_15_gram350_checked : box36647_15_gram350.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram326_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram350_run box36647_15_gram350_left_eq box36647_15_gram350_right_eq box36647_15_gram351_checked box36647_15_gram366_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
