module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5125 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5125_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5125Pattern row5125Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box5125_12_start : Option (Grid 12) := box5125_12_startRows.map Grid.ofRows
private theorem box5125_12_start_eq : (some (angleStart row5125Pattern row5125Cuts (208221114021707, 208590549928640))) = box5125_12_start := by decide +kernel

private def box5125_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_start.bind (run row5125Orientation.signs 8 0x517371434371326140312130321054a9a173516371434371326121303210))).map Grid.toRows)
private def box5125_12_gram0_run0 : Option (Grid 12) := box5125_12_gram0_run0Rows.map Grid.ofRows
private theorem box5125_12_gram0_run0_eq : (box5125_12_start.bind (run row5125Orientation.signs 8 0x517371434371326140312130321054a9a173516371434371326121303210)) = box5125_12_gram0_run0 := by decide +kernel

private def box5125_12_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram0_run0.bind (run row5125Orientation.signs 7 0x5173714343713261403121303210))).map Grid.toRows)
private def box5125_12_gram0_run8 : Option (Grid 12) := box5125_12_gram0_run8Rows.map Grid.ofRows
private theorem box5125_12_gram0_run8_eq : (box5125_12_gram0_run0.bind (run row5125Orientation.signs 7 0x5173714343713261403121303210)) = box5125_12_gram0_run8 := by decide +kernel

private theorem box5125_12_gram0_run : box5125_12_start.bind (run row5125Orientation.signs 15 0x517371434371326140312130321054a9a173516371434371326121303210) = box5125_12_gram0_run8 :=
  run_from_eq row5125Orientation.signs 8 7 0x517371434371326140312130321054a9a173516371434371326121303210 box5125_12_gram0_run0_eq (box5125_12_gram0_run8_eq)

private def box5125_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram0_run8 0 0 6 9 (-117589355706549) false).map Grid.toRows)
private def box5125_12_gram0_left : Option (Grid 12) := box5125_12_gram0_leftRows.map Grid.ofRows
private theorem box5125_12_gram0_left_eq : splitChild? row5125Orientation.signs box5125_12_gram0_run8 0 0 6 9 (-117589355706549) false = box5125_12_gram0_left := by decide +kernel

private def box5125_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram0_run8 0 0 6 9 (-117589355706549) true).map Grid.toRows)
private def box5125_12_gram0_right : Option (Grid 12) := box5125_12_gram0_rightRows.map Grid.ofRows
private theorem box5125_12_gram0_right_eq : splitChild? row5125Orientation.signs box5125_12_gram0_run8 0 0 6 9 (-117589355706549) true = box5125_12_gram0_right := by decide +kernel

private def box5125_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram0_left.bind (run row5125Orientation.signs 8 0x93212130421032102130321032612130321064a9a6959365326121303210))).map Grid.toRows)
private def box5125_12_gram1_run0 : Option (Grid 12) := box5125_12_gram1_run0Rows.map Grid.ofRows
private theorem box5125_12_gram1_run0_eq : (box5125_12_gram0_left.bind (run row5125Orientation.signs 8 0x93212130421032102130321032612130321064a9a6959365326121303210)) = box5125_12_gram1_run0 := by decide +kernel

private def box5125_12_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram1_run0.bind (run row5125Orientation.signs 7 0x9321213042103210213032103261))).map Grid.toRows)
private def box5125_12_gram1_run8 : Option (Grid 12) := box5125_12_gram1_run8Rows.map Grid.ofRows
private theorem box5125_12_gram1_run8_eq : (box5125_12_gram1_run0.bind (run row5125Orientation.signs 7 0x9321213042103210213032103261)) = box5125_12_gram1_run8 := by decide +kernel

private theorem box5125_12_gram1_run : box5125_12_gram0_left.bind (run row5125Orientation.signs 15 0x93212130421032102130321032612130321064a9a6959365326121303210) = box5125_12_gram1_run8 :=
  run_from_eq row5125Orientation.signs 8 7 0x93212130421032102130321032612130321064a9a6959365326121303210 box5125_12_gram1_run0_eq (box5125_12_gram1_run8_eq)

private def box5125_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram1_run8 0 0 10 11 (94364686109110) false).map Grid.toRows)
private def box5125_12_gram1_left : Option (Grid 12) := box5125_12_gram1_leftRows.map Grid.ofRows
private theorem box5125_12_gram1_left_eq : splitChild? row5125Orientation.signs box5125_12_gram1_run8 0 0 10 11 (94364686109110) false = box5125_12_gram1_left := by decide +kernel

private def box5125_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram1_run8 0 0 10 11 (94364686109110) true).map Grid.toRows)
private def box5125_12_gram1_right : Option (Grid 12) := box5125_12_gram1_rightRows.map Grid.ofRows
private theorem box5125_12_gram1_right_eq : splitChild? row5125Orientation.signs box5125_12_gram1_run8 0 0 10 11 (94364686109110) true = box5125_12_gram1_right := by decide +kernel

private def box5125_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram1_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9))).map Grid.toRows)
private def box5125_12_gram2_run0 : Option (Grid 12) := box5125_12_gram2_run0Rows.map Grid.ofRows
private theorem box5125_12_gram2_run0_eq : (box5125_12_gram1_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9)) = box5125_12_gram2_run0 := by decide +kernel

private theorem box5125_12_gram2_run : box5125_12_gram1_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9) = box5125_12_gram2_run0 :=
  box5125_12_gram2_run0_eq

private def box5125_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram2_run0 0 0 6 9 (-163089952817595) false).map Grid.toRows)
private def box5125_12_gram2_left : Option (Grid 12) := box5125_12_gram2_leftRows.map Grid.ofRows
private theorem box5125_12_gram2_left_eq : splitChild? row5125Orientation.signs box5125_12_gram2_run0 0 0 6 9 (-163089952817595) false = box5125_12_gram2_left := by decide +kernel

private def box5125_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram2_run0 0 0 6 9 (-163089952817595) true).map Grid.toRows)
private def box5125_12_gram2_right : Option (Grid 12) := box5125_12_gram2_rightRows.map Grid.ofRows
private theorem box5125_12_gram2_right_eq : splitChild? row5125Orientation.signs box5125_12_gram2_run0 0 0 6 9 (-163089952817595) true = box5125_12_gram2_right := by decide +kernel

private def box5125_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram2_left.bind (run row5125Orientation.signs 5 0xb3a9b397a397b3969365))).map Grid.toRows)
private def box5125_12_gram3_run0 : Option (Grid 12) := box5125_12_gram3_run0Rows.map Grid.ofRows
private theorem box5125_12_gram3_run0_eq : (box5125_12_gram2_left.bind (run row5125Orientation.signs 5 0xb3a9b397a397b3969365)) = box5125_12_gram3_run0 := by decide +kernel

private theorem box5125_12_gram3_run : box5125_12_gram2_left.bind (run row5125Orientation.signs 5 0xb3a9b397a397b3969365) = box5125_12_gram3_run0 :=
  box5125_12_gram3_run0_eq

def box5125_12_gram3 : Tree 12 := .close 5 0xb3a9b397a397b3969365
private theorem box5125_12_gram3_checked : box5125_12_gram3.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box5125_12_gram3_run (by decide +kernel)

private def box5125_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram2_right.bind (run row5125Orientation.signs 3 0x76a5659776b9))).map Grid.toRows)
private def box5125_12_gram4_run0 : Option (Grid 12) := box5125_12_gram4_run0Rows.map Grid.ofRows
private theorem box5125_12_gram4_run0_eq : (box5125_12_gram2_right.bind (run row5125Orientation.signs 3 0x76a5659776b9)) = box5125_12_gram4_run0 := by decide +kernel

private theorem box5125_12_gram4_run : box5125_12_gram2_right.bind (run row5125Orientation.signs 3 0x76a5659776b9) = box5125_12_gram4_run0 :=
  box5125_12_gram4_run0_eq

private def box5125_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram4_run0 0 0 10 11 (60476423796784) false).map Grid.toRows)
private def box5125_12_gram4_left : Option (Grid 12) := box5125_12_gram4_leftRows.map Grid.ofRows
private theorem box5125_12_gram4_left_eq : splitChild? row5125Orientation.signs box5125_12_gram4_run0 0 0 10 11 (60476423796784) false = box5125_12_gram4_left := by decide +kernel

private def box5125_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram4_run0 0 0 10 11 (60476423796784) true).map Grid.toRows)
private def box5125_12_gram4_right : Option (Grid 12) := box5125_12_gram4_rightRows.map Grid.ofRows
private theorem box5125_12_gram4_right_eq : splitChild? row5125Orientation.signs box5125_12_gram4_run0 0 0 10 11 (60476423796784) true = box5125_12_gram4_right := by decide +kernel

private def box5125_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram4_left.bind (run row5125Orientation.signs 2 0x76b9b7a9))).map Grid.toRows)
private def box5125_12_gram5_run0 : Option (Grid 12) := box5125_12_gram5_run0Rows.map Grid.ofRows
private theorem box5125_12_gram5_run0_eq : (box5125_12_gram4_left.bind (run row5125Orientation.signs 2 0x76b9b7a9)) = box5125_12_gram5_run0 := by decide +kernel

private theorem box5125_12_gram5_run : box5125_12_gram4_left.bind (run row5125Orientation.signs 2 0x76b9b7a9) = box5125_12_gram5_run0 :=
  box5125_12_gram5_run0_eq

def box5125_12_gram5 : Tree 12 := .close 2 0x76b9b7a9
private theorem box5125_12_gram5_checked : box5125_12_gram5.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box5125_12_gram5_run (by decide +kernel)

private def box5125_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram4_right.bind (run row5125Orientation.signs 8 0xa065a0645063a0435362a0625062603232414031a6b943b9a4b893b753a76597a3974296b3769376a276a076407696a576a5a675b36565737063607276b964b9b7a9b4a9))).map Grid.toRows)
private def box5125_12_gram6_run0 : Option (Grid 12) := box5125_12_gram6_run0Rows.map Grid.ofRows
private theorem box5125_12_gram6_run0_eq : (box5125_12_gram4_right.bind (run row5125Orientation.signs 8 0xa065a0645063a0435362a0625062603232414031a6b943b9a4b893b753a76597a3974296b3769376a276a076407696a576a5a675b36565737063607276b964b9b7a9b4a9)) = box5125_12_gram6_run0 := by decide +kernel

private def box5125_12_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram6_run0.bind (run row5125Orientation.signs 8 0xa065a0645063a0435362a0625062603232414031a6b943b9a4b893b753a76597a3974296b3769376a276a076407696a576a5a675))).map Grid.toRows)
private def box5125_12_gram6_run8 : Option (Grid 12) := box5125_12_gram6_run8Rows.map Grid.ofRows
private theorem box5125_12_gram6_run8_eq : (box5125_12_gram6_run0.bind (run row5125Orientation.signs 8 0xa065a0645063a0435362a0625062603232414031a6b943b9a4b893b753a76597a3974296b3769376a276a076407696a576a5a675)) = box5125_12_gram6_run8 := by decide +kernel

private def box5125_12_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram6_run8.bind (run row5125Orientation.signs 8 0xa065a0645063a0435362a0625062603232414031a6b943b9a4b893b753a76597a3974296))).map Grid.toRows)
private def box5125_12_gram6_run16 : Option (Grid 12) := box5125_12_gram6_run16Rows.map Grid.ofRows
private theorem box5125_12_gram6_run16_eq : (box5125_12_gram6_run8.bind (run row5125Orientation.signs 8 0xa065a0645063a0435362a0625062603232414031a6b943b9a4b893b753a76597a3974296)) = box5125_12_gram6_run16 := by decide +kernel

private def box5125_12_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram6_run16.bind (run row5125Orientation.signs 8 0xa065a0645063a0435362a0625062603232414031))).map Grid.toRows)
private def box5125_12_gram6_run24 : Option (Grid 12) := box5125_12_gram6_run24Rows.map Grid.ofRows
private theorem box5125_12_gram6_run24_eq : (box5125_12_gram6_run16.bind (run row5125Orientation.signs 8 0xa065a0645063a0435362a0625062603232414031)) = box5125_12_gram6_run24 := by decide +kernel

private def box5125_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram6_run24.bind (run row5125Orientation.signs 2 0xa065a064))).map Grid.toRows)
private def box5125_12_gram6_run32 : Option (Grid 12) := box5125_12_gram6_run32Rows.map Grid.ofRows
private theorem box5125_12_gram6_run32_eq : (box5125_12_gram6_run24.bind (run row5125Orientation.signs 2 0xa065a064)) = box5125_12_gram6_run32 := by decide +kernel

private theorem box5125_12_gram6_run : box5125_12_gram4_right.bind (run row5125Orientation.signs 34 0xa065a0645063a0435362a0625062603232414031a6b943b9a4b893b753a76597a3974296b3769376a276a076407696a576a5a675b36565737063607276b964b9b7a9b4a9) = box5125_12_gram6_run32 :=
  run_from_eq row5125Orientation.signs 8 26 0xa065a0645063a0435362a0625062603232414031a6b943b9a4b893b753a76597a3974296b3769376a276a076407696a576a5a675b36565737063607276b964b9b7a9b4a9 box5125_12_gram6_run0_eq (run_from_eq row5125Orientation.signs 8 18 0xa065a0645063a0435362a0625062603232414031a6b943b9a4b893b753a76597a3974296b3769376a276a076407696a576a5a675 box5125_12_gram6_run8_eq (run_from_eq row5125Orientation.signs 8 10 0xa065a0645063a0435362a0625062603232414031a6b943b9a4b893b753a76597a3974296 box5125_12_gram6_run16_eq (run_from_eq row5125Orientation.signs 8 2 0xa065a0645063a0435362a0625062603232414031 box5125_12_gram6_run24_eq (box5125_12_gram6_run32_eq))))

def box5125_12_gram6 : Tree 12 := .close 34 0xa065a0645063a0435362a0625062603232414031a6b943b9a4b893b753a76597a3974296b3769376a276a076407696a576a5a675b36565737063607276b964b9b7a9b4a9
private theorem box5125_12_gram6_checked : box5125_12_gram6.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box5125_12_gram6_run (by decide +kernel)

def box5125_12_gram4 : Tree 12 := .split 3 0x76a5659776b9 10 11 (60476423796784) box5125_12_gram5 box5125_12_gram6
private theorem box5125_12_gram4_checked : box5125_12_gram4.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box5125_12_gram4_run box5125_12_gram4_left_eq box5125_12_gram4_right_eq box5125_12_gram5_checked box5125_12_gram6_checked

def box5125_12_gram2 : Tree 12 := .split 2 0xb7a5b5a9 6 9 (-163089952817595) box5125_12_gram3 box5125_12_gram4
private theorem box5125_12_gram2_checked : box5125_12_gram2.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box5125_12_gram2_run box5125_12_gram2_left_eq box5125_12_gram2_right_eq box5125_12_gram3_checked box5125_12_gram4_checked

private def box5125_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram1_right.bind (run row5125Orientation.signs 8 0x403143214270437240723241429574a954a9a4b854b7ba75b7a9b4a9))).map Grid.toRows)
private def box5125_12_gram7_run0 : Option (Grid 12) := box5125_12_gram7_run0Rows.map Grid.ofRows
private theorem box5125_12_gram7_run0_eq : (box5125_12_gram1_right.bind (run row5125Orientation.signs 8 0x403143214270437240723241429574a954a9a4b854b7ba75b7a9b4a9)) = box5125_12_gram7_run0 := by decide +kernel

private def box5125_12_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram7_run0.bind (run row5125Orientation.signs 6 0x403143214270437240723241))).map Grid.toRows)
private def box5125_12_gram7_run8 : Option (Grid 12) := box5125_12_gram7_run8Rows.map Grid.ofRows
private theorem box5125_12_gram7_run8_eq : (box5125_12_gram7_run0.bind (run row5125Orientation.signs 6 0x403143214270437240723241)) = box5125_12_gram7_run8 := by decide +kernel

private theorem box5125_12_gram7_run : box5125_12_gram1_right.bind (run row5125Orientation.signs 14 0x403143214270437240723241429574a954a9a4b854b7ba75b7a9b4a9) = box5125_12_gram7_run8 :=
  run_from_eq row5125Orientation.signs 8 6 0x403143214270437240723241429574a954a9a4b854b7ba75b7a9b4a9 box5125_12_gram7_run0_eq (box5125_12_gram7_run8_eq)

def box5125_12_gram7 : Tree 12 := .close 14 0x403143214270437240723241429574a954a9a4b854b7ba75b7a9b4a9
private theorem box5125_12_gram7_checked : box5125_12_gram7.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box5125_12_gram7_run (by decide +kernel)

def box5125_12_gram1 : Tree 12 := .split 15 0x93212130421032102130321032612130321064a9a6959365326121303210 10 11 (94364686109110) box5125_12_gram2 box5125_12_gram7
private theorem box5125_12_gram1_checked : box5125_12_gram1.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box5125_12_gram1_run box5125_12_gram1_left_eq box5125_12_gram1_right_eq box5125_12_gram2_checked box5125_12_gram7_checked

private def box5125_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram0_right.bind (run row5125Orientation.signs 8 0x762121304210603232612130321021303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5125_12_gram8_run0 : Option (Grid 12) := box5125_12_gram8_run0Rows.map Grid.ofRows
private theorem box5125_12_gram8_run0_eq : (box5125_12_gram0_right.bind (run row5125Orientation.signs 8 0x762121304210603232612130321021303210326121303210326121303210326121303210326121303210)) = box5125_12_gram8_run0 := by decide +kernel

private def box5125_12_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram8_run0.bind (run row5125Orientation.signs 8 0x7621213042106032326121303210213032103261213032103261))).map Grid.toRows)
private def box5125_12_gram8_run8 : Option (Grid 12) := box5125_12_gram8_run8Rows.map Grid.ofRows
private theorem box5125_12_gram8_run8_eq : (box5125_12_gram8_run0.bind (run row5125Orientation.signs 8 0x7621213042106032326121303210213032103261213032103261)) = box5125_12_gram8_run8 := by decide +kernel

private def box5125_12_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram8_run8.bind (run row5125Orientation.signs 5 0x76212130421060323261))).map Grid.toRows)
private def box5125_12_gram8_run16 : Option (Grid 12) := box5125_12_gram8_run16Rows.map Grid.ofRows
private theorem box5125_12_gram8_run16_eq : (box5125_12_gram8_run8.bind (run row5125Orientation.signs 5 0x76212130421060323261)) = box5125_12_gram8_run16 := by decide +kernel

private theorem box5125_12_gram8_run : box5125_12_gram0_right.bind (run row5125Orientation.signs 21 0x762121304210603232612130321021303210326121303210326121303210326121303210326121303210) = box5125_12_gram8_run16 :=
  run_from_eq row5125Orientation.signs 8 13 0x762121304210603232612130321021303210326121303210326121303210326121303210326121303210 box5125_12_gram8_run0_eq (run_from_eq row5125Orientation.signs 8 5 0x7621213042106032326121303210213032103261213032103261 box5125_12_gram8_run8_eq (box5125_12_gram8_run16_eq))

private def box5125_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram8_run16 0 0 10 11 (94364686109110) false).map Grid.toRows)
private def box5125_12_gram8_left : Option (Grid 12) := box5125_12_gram8_leftRows.map Grid.ofRows
private theorem box5125_12_gram8_left_eq : splitChild? row5125Orientation.signs box5125_12_gram8_run16 0 0 10 11 (94364686109110) false = box5125_12_gram8_left := by decide +kernel

private def box5125_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram8_run16 0 0 10 11 (94364686109110) true).map Grid.toRows)
private def box5125_12_gram8_right : Option (Grid 12) := box5125_12_gram8_rightRows.map Grid.ofRows
private theorem box5125_12_gram8_right_eq : splitChild? row5125Orientation.signs box5125_12_gram8_run16 0 0 10 11 (94364686109110) true = box5125_12_gram8_right := by decide +kernel

private def box5125_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5))).map Grid.toRows)
private def box5125_12_gram9_run0 : Option (Grid 12) := box5125_12_gram9_run0Rows.map Grid.ofRows
private theorem box5125_12_gram9_run0_eq : (box5125_12_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5)) = box5125_12_gram9_run0 := by decide +kernel

private theorem box5125_12_gram9_run : box5125_12_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5) = box5125_12_gram9_run0 :=
  box5125_12_gram9_run0_eq

private def box5125_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram9_run0 0 0 6 9 (-72088758595504) false).map Grid.toRows)
private def box5125_12_gram9_left : Option (Grid 12) := box5125_12_gram9_leftRows.map Grid.ofRows
private theorem box5125_12_gram9_left_eq : splitChild? row5125Orientation.signs box5125_12_gram9_run0 0 0 6 9 (-72088758595504) false = box5125_12_gram9_left := by decide +kernel

private def box5125_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram9_run0 0 0 6 9 (-72088758595504) true).map Grid.toRows)
private def box5125_12_gram9_right : Option (Grid 12) := box5125_12_gram9_rightRows.map Grid.ofRows
private theorem box5125_12_gram9_right_eq : splitChild? row5125Orientation.signs box5125_12_gram9_run0 0 0 6 9 (-72088758595504) true = box5125_12_gram9_right := by decide +kernel

private def box5125_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram9_left.bind (run row5125Orientation.signs 2 0xa697a695))).map Grid.toRows)
private def box5125_12_gram10_run0 : Option (Grid 12) := box5125_12_gram10_run0Rows.map Grid.ofRows
private theorem box5125_12_gram10_run0_eq : (box5125_12_gram9_left.bind (run row5125Orientation.signs 2 0xa697a695)) = box5125_12_gram10_run0 := by decide +kernel

private theorem box5125_12_gram10_run : box5125_12_gram9_left.bind (run row5125Orientation.signs 2 0xa697a695) = box5125_12_gram10_run0 :=
  box5125_12_gram10_run0_eq

private def box5125_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram10_run0 0 0 10 11 (60476423796784) false).map Grid.toRows)
private def box5125_12_gram10_left : Option (Grid 12) := box5125_12_gram10_leftRows.map Grid.ofRows
private theorem box5125_12_gram10_left_eq : splitChild? row5125Orientation.signs box5125_12_gram10_run0 0 0 10 11 (60476423796784) false = box5125_12_gram10_left := by decide +kernel

private def box5125_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram10_run0 0 0 10 11 (60476423796784) true).map Grid.toRows)
private def box5125_12_gram10_right : Option (Grid 12) := box5125_12_gram10_rightRows.map Grid.ofRows
private theorem box5125_12_gram10_right_eq : splitChild? row5125Orientation.signs box5125_12_gram10_run0 0 0 10 11 (60476423796784) true = box5125_12_gram10_right := by decide +kernel

private def box5125_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram10_left.bind (run row5125Orientation.signs 8 0x3064647340636043403143214270421043b9b3967063403143b993a7b396a396429676a592a5b365a26564b993a7a39696baa6b974b993b7a6976597b487b37676b9b7a9b7a5))).map Grid.toRows)
private def box5125_12_gram11_run0 : Option (Grid 12) := box5125_12_gram11_run0Rows.map Grid.ofRows
private theorem box5125_12_gram11_run0_eq : (box5125_12_gram10_left.bind (run row5125Orientation.signs 8 0x3064647340636043403143214270421043b9b3967063403143b993a7b396a396429676a592a5b365a26564b993a7a39696baa6b974b993b7a6976597b487b37676b9b7a9b7a5)) = box5125_12_gram11_run0 := by decide +kernel

private def box5125_12_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram11_run0.bind (run row5125Orientation.signs 8 0x3064647340636043403143214270421043b9b3967063403143b993a7b396a396429676a592a5b365a26564b993a7a39696baa6b974b9))).map Grid.toRows)
private def box5125_12_gram11_run8 : Option (Grid 12) := box5125_12_gram11_run8Rows.map Grid.ofRows
private theorem box5125_12_gram11_run8_eq : (box5125_12_gram11_run0.bind (run row5125Orientation.signs 8 0x3064647340636043403143214270421043b9b3967063403143b993a7b396a396429676a592a5b365a26564b993a7a39696baa6b974b9)) = box5125_12_gram11_run8 := by decide +kernel

private def box5125_12_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram11_run8.bind (run row5125Orientation.signs 8 0x3064647340636043403143214270421043b9b3967063403143b993a7b396a396429676a592a5))).map Grid.toRows)
private def box5125_12_gram11_run16 : Option (Grid 12) := box5125_12_gram11_run16Rows.map Grid.ofRows
private theorem box5125_12_gram11_run16_eq : (box5125_12_gram11_run8.bind (run row5125Orientation.signs 8 0x3064647340636043403143214270421043b9b3967063403143b993a7b396a396429676a592a5)) = box5125_12_gram11_run16 := by decide +kernel

private def box5125_12_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram11_run16.bind (run row5125Orientation.signs 8 0x3064647340636043403143214270421043b9b3967063))).map Grid.toRows)
private def box5125_12_gram11_run24 : Option (Grid 12) := box5125_12_gram11_run24Rows.map Grid.ofRows
private theorem box5125_12_gram11_run24_eq : (box5125_12_gram11_run16.bind (run row5125Orientation.signs 8 0x3064647340636043403143214270421043b9b3967063)) = box5125_12_gram11_run24 := by decide +kernel

private def box5125_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram11_run24.bind (run row5125Orientation.signs 3 0x306464734063))).map Grid.toRows)
private def box5125_12_gram11_run32 : Option (Grid 12) := box5125_12_gram11_run32Rows.map Grid.ofRows
private theorem box5125_12_gram11_run32_eq : (box5125_12_gram11_run24.bind (run row5125Orientation.signs 3 0x306464734063)) = box5125_12_gram11_run32 := by decide +kernel

private theorem box5125_12_gram11_run : box5125_12_gram10_left.bind (run row5125Orientation.signs 35 0x3064647340636043403143214270421043b9b3967063403143b993a7b396a396429676a592a5b365a26564b993a7a39696baa6b974b993b7a6976597b487b37676b9b7a9b7a5) = box5125_12_gram11_run32 :=
  run_from_eq row5125Orientation.signs 8 27 0x3064647340636043403143214270421043b9b3967063403143b993a7b396a396429676a592a5b365a26564b993a7a39696baa6b974b993b7a6976597b487b37676b9b7a9b7a5 box5125_12_gram11_run0_eq (run_from_eq row5125Orientation.signs 8 19 0x3064647340636043403143214270421043b9b3967063403143b993a7b396a396429676a592a5b365a26564b993a7a39696baa6b974b9 box5125_12_gram11_run8_eq (run_from_eq row5125Orientation.signs 8 11 0x3064647340636043403143214270421043b9b3967063403143b993a7b396a396429676a592a5 box5125_12_gram11_run16_eq (run_from_eq row5125Orientation.signs 8 3 0x3064647340636043403143214270421043b9b3967063 box5125_12_gram11_run24_eq (box5125_12_gram11_run32_eq))))

def box5125_12_gram11 : Tree 12 := .close 35 0x3064647340636043403143214270421043b9b3967063403143b993a7b396a396429676a592a5b365a26564b993a7a39696baa6b974b993b7a6976597b487b37676b9b7a9b7a5
private theorem box5125_12_gram11_checked : box5125_12_gram11.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box5125_12_gram11_run (by decide +kernel)

private def box5125_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram10_right.bind (run row5125Orientation.signs 8 0xa4b8a2b592b5a174917485baa6b974b9b7a9b5a9b4a9))).map Grid.toRows)
private def box5125_12_gram12_run0 : Option (Grid 12) := box5125_12_gram12_run0Rows.map Grid.ofRows
private theorem box5125_12_gram12_run0_eq : (box5125_12_gram10_right.bind (run row5125Orientation.signs 8 0xa4b8a2b592b5a174917485baa6b974b9b7a9b5a9b4a9)) = box5125_12_gram12_run0 := by decide +kernel

private def box5125_12_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram12_run0.bind (run row5125Orientation.signs 3 0xa4b8a2b592b5))).map Grid.toRows)
private def box5125_12_gram12_run8 : Option (Grid 12) := box5125_12_gram12_run8Rows.map Grid.ofRows
private theorem box5125_12_gram12_run8_eq : (box5125_12_gram12_run0.bind (run row5125Orientation.signs 3 0xa4b8a2b592b5)) = box5125_12_gram12_run8 := by decide +kernel

private theorem box5125_12_gram12_run : box5125_12_gram10_right.bind (run row5125Orientation.signs 11 0xa4b8a2b592b5a174917485baa6b974b9b7a9b5a9b4a9) = box5125_12_gram12_run8 :=
  run_from_eq row5125Orientation.signs 8 3 0xa4b8a2b592b5a174917485baa6b974b9b7a9b5a9b4a9 box5125_12_gram12_run0_eq (box5125_12_gram12_run8_eq)

private def box5125_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram12_run8 0 0 6 9 (-94839057151027) false).map Grid.toRows)
private def box5125_12_gram12_left : Option (Grid 12) := box5125_12_gram12_leftRows.map Grid.ofRows
private theorem box5125_12_gram12_left_eq : splitChild? row5125Orientation.signs box5125_12_gram12_run8 0 0 6 9 (-94839057151027) false = box5125_12_gram12_left := by decide +kernel

private def box5125_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram12_run8 0 0 6 9 (-94839057151027) true).map Grid.toRows)
private def box5125_12_gram12_right : Option (Grid 12) := box5125_12_gram12_rightRows.map Grid.ofRows
private theorem box5125_12_gram12_right_eq : splitChild? row5125Orientation.signs box5125_12_gram12_run8 0 0 6 9 (-94839057151027) true = box5125_12_gram12_right := by decide +kernel

private def box5125_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram12_left.bind (run row5125Orientation.signs 8 0x604242616431403143214270421042b7b261403143b9b396b165b18493a751a6a3968165a1645164a19265a993a7a3964296937692a5b365b265a265706386baa6b976b964b976a965a964a9a695))).map Grid.toRows)
private def box5125_12_gram13_run0 : Option (Grid 12) := box5125_12_gram13_run0Rows.map Grid.ofRows
private theorem box5125_12_gram13_run0_eq : (box5125_12_gram12_left.bind (run row5125Orientation.signs 8 0x604242616431403143214270421042b7b261403143b9b396b165b18493a751a6a3968165a1645164a19265a993a7a3964296937692a5b365b265a265706386baa6b976b964b976a965a964a9a695)) = box5125_12_gram13_run0 := by decide +kernel

private def box5125_12_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram13_run0.bind (run row5125Orientation.signs 8 0x604242616431403143214270421042b7b261403143b9b396b165b18493a751a6a3968165a1645164a19265a993a7a3964296937692a5b365b265a2657063))).map Grid.toRows)
private def box5125_12_gram13_run8 : Option (Grid 12) := box5125_12_gram13_run8Rows.map Grid.ofRows
private theorem box5125_12_gram13_run8_eq : (box5125_12_gram13_run0.bind (run row5125Orientation.signs 8 0x604242616431403143214270421042b7b261403143b9b396b165b18493a751a6a3968165a1645164a19265a993a7a3964296937692a5b365b265a2657063)) = box5125_12_gram13_run8 := by decide +kernel

private def box5125_12_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram13_run8.bind (run row5125Orientation.signs 8 0x604242616431403143214270421042b7b261403143b9b396b165b18493a751a6a3968165a1645164a19265a993a7))).map Grid.toRows)
private def box5125_12_gram13_run16 : Option (Grid 12) := box5125_12_gram13_run16Rows.map Grid.ofRows
private theorem box5125_12_gram13_run16_eq : (box5125_12_gram13_run8.bind (run row5125Orientation.signs 8 0x604242616431403143214270421042b7b261403143b9b396b165b18493a751a6a3968165a1645164a19265a993a7)) = box5125_12_gram13_run16 := by decide +kernel

private def box5125_12_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram13_run16.bind (run row5125Orientation.signs 8 0x604242616431403143214270421042b7b261403143b9b396b165b18493a7))).map Grid.toRows)
private def box5125_12_gram13_run24 : Option (Grid 12) := box5125_12_gram13_run24Rows.map Grid.ofRows
private theorem box5125_12_gram13_run24_eq : (box5125_12_gram13_run16.bind (run row5125Orientation.signs 8 0x604242616431403143214270421042b7b261403143b9b396b165b18493a7)) = box5125_12_gram13_run24 := by decide +kernel

private def box5125_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram13_run24.bind (run row5125Orientation.signs 7 0x6042426164314031432142704210))).map Grid.toRows)
private def box5125_12_gram13_run32 : Option (Grid 12) := box5125_12_gram13_run32Rows.map Grid.ofRows
private theorem box5125_12_gram13_run32_eq : (box5125_12_gram13_run24.bind (run row5125Orientation.signs 7 0x6042426164314031432142704210)) = box5125_12_gram13_run32 := by decide +kernel

private theorem box5125_12_gram13_run : box5125_12_gram12_left.bind (run row5125Orientation.signs 39 0x604242616431403143214270421042b7b261403143b9b396b165b18493a751a6a3968165a1645164a19265a993a7a3964296937692a5b365b265a265706386baa6b976b964b976a965a964a9a695) = box5125_12_gram13_run32 :=
  run_from_eq row5125Orientation.signs 8 31 0x604242616431403143214270421042b7b261403143b9b396b165b18493a751a6a3968165a1645164a19265a993a7a3964296937692a5b365b265a265706386baa6b976b964b976a965a964a9a695 box5125_12_gram13_run0_eq (run_from_eq row5125Orientation.signs 8 23 0x604242616431403143214270421042b7b261403143b9b396b165b18493a751a6a3968165a1645164a19265a993a7a3964296937692a5b365b265a2657063 box5125_12_gram13_run8_eq (run_from_eq row5125Orientation.signs 8 15 0x604242616431403143214270421042b7b261403143b9b396b165b18493a751a6a3968165a1645164a19265a993a7 box5125_12_gram13_run16_eq (run_from_eq row5125Orientation.signs 8 7 0x604242616431403143214270421042b7b261403143b9b396b165b18493a7 box5125_12_gram13_run24_eq (box5125_12_gram13_run32_eq))))

def box5125_12_gram13 : Tree 12 := .close 39 0x604242616431403143214270421042b7b261403143b9b396b165b18493a751a6a3968165a1645164a19265a993a7a3964296937692a5b365b265a265706386baa6b976b964b976a965a964a9a695
private theorem box5125_12_gram13_checked : box5125_12_gram13.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box5125_12_gram13_run (by decide +kernel)

private def box5125_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram12_right.bind (run row5125Orientation.signs 8 0x93b7b39693b7b39693b7b39693b7b39693b7b39693b7b396403193b7b396437193b7716376b9))).map Grid.toRows)
private def box5125_12_gram14_run0 : Option (Grid 12) := box5125_12_gram14_run0Rows.map Grid.ofRows
private theorem box5125_12_gram14_run0_eq : (box5125_12_gram12_right.bind (run row5125Orientation.signs 8 0x93b7b39693b7b39693b7b39693b7b39693b7b39693b7b396403193b7b396437193b7716376b9)) = box5125_12_gram14_run0 := by decide +kernel

private def box5125_12_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram14_run0.bind (run row5125Orientation.signs 8 0x93b7b39693b7b39693b7b39693b7b39693b7b39693b7))).map Grid.toRows)
private def box5125_12_gram14_run8 : Option (Grid 12) := box5125_12_gram14_run8Rows.map Grid.ofRows
private theorem box5125_12_gram14_run8_eq : (box5125_12_gram14_run0.bind (run row5125Orientation.signs 8 0x93b7b39693b7b39693b7b39693b7b39693b7b39693b7)) = box5125_12_gram14_run8 := by decide +kernel

private def box5125_12_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram14_run8.bind (run row5125Orientation.signs 3 0x93b7b39693b7))).map Grid.toRows)
private def box5125_12_gram14_run16 : Option (Grid 12) := box5125_12_gram14_run16Rows.map Grid.ofRows
private theorem box5125_12_gram14_run16_eq : (box5125_12_gram14_run8.bind (run row5125Orientation.signs 3 0x93b7b39693b7)) = box5125_12_gram14_run16 := by decide +kernel

private theorem box5125_12_gram14_run : box5125_12_gram12_right.bind (run row5125Orientation.signs 19 0x93b7b39693b7b39693b7b39693b7b39693b7b39693b7b396403193b7b396437193b7716376b9) = box5125_12_gram14_run16 :=
  run_from_eq row5125Orientation.signs 8 11 0x93b7b39693b7b39693b7b39693b7b39693b7b39693b7b396403193b7b396437193b7716376b9 box5125_12_gram14_run0_eq (run_from_eq row5125Orientation.signs 8 3 0x93b7b39693b7b39693b7b39693b7b39693b7b39693b7 box5125_12_gram14_run8_eq (box5125_12_gram14_run16_eq))

private def box5125_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram14_run16 0 0 10 11 (77420554952947) false).map Grid.toRows)
private def box5125_12_gram14_left : Option (Grid 12) := box5125_12_gram14_leftRows.map Grid.ofRows
private theorem box5125_12_gram14_left_eq : splitChild? row5125Orientation.signs box5125_12_gram14_run16 0 0 10 11 (77420554952947) false = box5125_12_gram14_left := by decide +kernel

private def box5125_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram14_run16 0 0 10 11 (77420554952947) true).map Grid.toRows)
private def box5125_12_gram14_right : Option (Grid 12) := box5125_12_gram14_rightRows.map Grid.ofRows
private theorem box5125_12_gram14_right_eq : splitChild? row5125Orientation.signs box5125_12_gram14_run16 0 0 10 11 (77420554952947) true = box5125_12_gram14_right := by decide +kernel

private def box5125_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram14_left.bind (run row5125Orientation.signs 8 0x518686b58194519498ba65a9548791a6987587ba85baa6b9b7a9b5a9))).map Grid.toRows)
private def box5125_12_gram15_run0 : Option (Grid 12) := box5125_12_gram15_run0Rows.map Grid.ofRows
private theorem box5125_12_gram15_run0_eq : (box5125_12_gram14_left.bind (run row5125Orientation.signs 8 0x518686b58194519498ba65a9548791a6987587ba85baa6b9b7a9b5a9)) = box5125_12_gram15_run0 := by decide +kernel

private def box5125_12_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram15_run0.bind (run row5125Orientation.signs 6 0x518686b58194519498ba65a9))).map Grid.toRows)
private def box5125_12_gram15_run8 : Option (Grid 12) := box5125_12_gram15_run8Rows.map Grid.ofRows
private theorem box5125_12_gram15_run8_eq : (box5125_12_gram15_run0.bind (run row5125Orientation.signs 6 0x518686b58194519498ba65a9)) = box5125_12_gram15_run8 := by decide +kernel

private theorem box5125_12_gram15_run : box5125_12_gram14_left.bind (run row5125Orientation.signs 14 0x518686b58194519498ba65a9548791a6987587ba85baa6b9b7a9b5a9) = box5125_12_gram15_run8 :=
  run_from_eq row5125Orientation.signs 8 6 0x518686b58194519498ba65a9548791a6987587ba85baa6b9b7a9b5a9 box5125_12_gram15_run0_eq (box5125_12_gram15_run8_eq)

def box5125_12_gram15 : Tree 12 := .close 14 0x518686b58194519498ba65a9548791a6987587ba85baa6b9b7a9b5a9
private theorem box5125_12_gram15_checked : box5125_12_gram15.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box5125_12_gram15_run (by decide +kernel)

private def box5125_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram14_right.bind (run row5125Orientation.signs 8 0xa210a0b8a196b076a0b580b5b085b0a4b094809450949184907480746074647390634063a07250624031431098ba74b964b965a9b4a954a9a4b854b893b7b3968196b07640769875917460747163b06398ba87ba86ba85baa6b976b974b964b9b7a9b5a9b4a9a4b893b7a097b396a2b59063))).map Grid.toRows)
private def box5125_12_gram16_run0 : Option (Grid 12) := box5125_12_gram16_run0Rows.map Grid.ofRows
private theorem box5125_12_gram16_run0_eq : (box5125_12_gram14_right.bind (run row5125Orientation.signs 8 0xa210a0b8a196b076a0b580b5b085b0a4b094809450949184907480746074647390634063a07250624031431098ba74b964b965a9b4a954a9a4b854b893b7b3968196b07640769875917460747163b06398ba87ba86ba85baa6b976b974b964b9b7a9b5a9b4a9a4b893b7a097b396a2b59063)) = box5125_12_gram16_run0 := by decide +kernel

private def box5125_12_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram16_run0.bind (run row5125Orientation.signs 8 0xa210a0b8a196b076a0b580b5b085b0a4b094809450949184907480746074647390634063a07250624031431098ba74b964b965a9b4a954a9a4b854b893b7b3968196b07640769875917460747163b06398ba87ba86ba85baa6b976b974b964b9b7a9))).map Grid.toRows)
private def box5125_12_gram16_run8 : Option (Grid 12) := box5125_12_gram16_run8Rows.map Grid.ofRows
private theorem box5125_12_gram16_run8_eq : (box5125_12_gram16_run0.bind (run row5125Orientation.signs 8 0xa210a0b8a196b076a0b580b5b085b0a4b094809450949184907480746074647390634063a07250624031431098ba74b964b965a9b4a954a9a4b854b893b7b3968196b07640769875917460747163b06398ba87ba86ba85baa6b976b974b964b9b7a9)) = box5125_12_gram16_run8 := by decide +kernel

private def box5125_12_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram16_run8.bind (run row5125Orientation.signs 8 0xa210a0b8a196b076a0b580b5b085b0a4b094809450949184907480746074647390634063a07250624031431098ba74b964b965a9b4a954a9a4b854b893b7b3968196b07640769875917460747163b06398ba))).map Grid.toRows)
private def box5125_12_gram16_run16 : Option (Grid 12) := box5125_12_gram16_run16Rows.map Grid.ofRows
private theorem box5125_12_gram16_run16_eq : (box5125_12_gram16_run8.bind (run row5125Orientation.signs 8 0xa210a0b8a196b076a0b580b5b085b0a4b094809450949184907480746074647390634063a07250624031431098ba74b964b965a9b4a954a9a4b854b893b7b3968196b07640769875917460747163b06398ba)) = box5125_12_gram16_run16 := by decide +kernel

private def box5125_12_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram16_run16.bind (run row5125Orientation.signs 8 0xa210a0b8a196b076a0b580b5b085b0a4b094809450949184907480746074647390634063a07250624031431098ba74b964b965a9b4a954a9a4b854b893b7b3968196))).map Grid.toRows)
private def box5125_12_gram16_run24 : Option (Grid 12) := box5125_12_gram16_run24Rows.map Grid.ofRows
private theorem box5125_12_gram16_run24_eq : (box5125_12_gram16_run16.bind (run row5125Orientation.signs 8 0xa210a0b8a196b076a0b580b5b085b0a4b094809450949184907480746074647390634063a07250624031431098ba74b964b965a9b4a954a9a4b854b893b7b3968196)) = box5125_12_gram16_run24 := by decide +kernel

private def box5125_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram16_run24.bind (run row5125Orientation.signs 8 0xa210a0b8a196b076a0b580b5b085b0a4b094809450949184907480746074647390634063a07250624031431098ba74b964b9))).map Grid.toRows)
private def box5125_12_gram16_run32 : Option (Grid 12) := box5125_12_gram16_run32Rows.map Grid.ofRows
private theorem box5125_12_gram16_run32_eq : (box5125_12_gram16_run24.bind (run row5125Orientation.signs 8 0xa210a0b8a196b076a0b580b5b085b0a4b094809450949184907480746074647390634063a07250624031431098ba74b964b9)) = box5125_12_gram16_run32 := by decide +kernel

private def box5125_12_gram16_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram16_run32.bind (run row5125Orientation.signs 8 0xa210a0b8a196b076a0b580b5b085b0a4b09480945094918490748074607464739063))).map Grid.toRows)
private def box5125_12_gram16_run40 : Option (Grid 12) := box5125_12_gram16_run40Rows.map Grid.ofRows
private theorem box5125_12_gram16_run40_eq : (box5125_12_gram16_run32.bind (run row5125Orientation.signs 8 0xa210a0b8a196b076a0b580b5b085b0a4b09480945094918490748074607464739063)) = box5125_12_gram16_run40 := by decide +kernel

private def box5125_12_gram16_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram16_run40.bind (run row5125Orientation.signs 8 0xa210a0b8a196b076a0b580b5b085b0a4b094))).map Grid.toRows)
private def box5125_12_gram16_run48 : Option (Grid 12) := box5125_12_gram16_run48Rows.map Grid.ofRows
private theorem box5125_12_gram16_run48_eq : (box5125_12_gram16_run40.bind (run row5125Orientation.signs 8 0xa210a0b8a196b076a0b580b5b085b0a4b094)) = box5125_12_gram16_run48 := by decide +kernel

private def box5125_12_gram16_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram16_run48.bind (run row5125Orientation.signs 1 0xa210))).map Grid.toRows)
private def box5125_12_gram16_run56 : Option (Grid 12) := box5125_12_gram16_run56Rows.map Grid.ofRows
private theorem box5125_12_gram16_run56_eq : (box5125_12_gram16_run48.bind (run row5125Orientation.signs 1 0xa210)) = box5125_12_gram16_run56 := by decide +kernel

private theorem box5125_12_gram16_run : box5125_12_gram14_right.bind (run row5125Orientation.signs 57 0xa210a0b8a196b076a0b580b5b085b0a4b094809450949184907480746074647390634063a07250624031431098ba74b964b965a9b4a954a9a4b854b893b7b3968196b07640769875917460747163b06398ba87ba86ba85baa6b976b974b964b9b7a9b5a9b4a9a4b893b7a097b396a2b59063) = box5125_12_gram16_run56 :=
  run_from_eq row5125Orientation.signs 8 49 0xa210a0b8a196b076a0b580b5b085b0a4b094809450949184907480746074647390634063a07250624031431098ba74b964b965a9b4a954a9a4b854b893b7b3968196b07640769875917460747163b06398ba87ba86ba85baa6b976b974b964b9b7a9b5a9b4a9a4b893b7a097b396a2b59063 box5125_12_gram16_run0_eq (run_from_eq row5125Orientation.signs 8 41 0xa210a0b8a196b076a0b580b5b085b0a4b094809450949184907480746074647390634063a07250624031431098ba74b964b965a9b4a954a9a4b854b893b7b3968196b07640769875917460747163b06398ba87ba86ba85baa6b976b974b964b9b7a9 box5125_12_gram16_run8_eq (run_from_eq row5125Orientation.signs 8 33 0xa210a0b8a196b076a0b580b5b085b0a4b094809450949184907480746074647390634063a07250624031431098ba74b964b965a9b4a954a9a4b854b893b7b3968196b07640769875917460747163b06398ba box5125_12_gram16_run16_eq (run_from_eq row5125Orientation.signs 8 25 0xa210a0b8a196b076a0b580b5b085b0a4b094809450949184907480746074647390634063a07250624031431098ba74b964b965a9b4a954a9a4b854b893b7b3968196 box5125_12_gram16_run24_eq (run_from_eq row5125Orientation.signs 8 17 0xa210a0b8a196b076a0b580b5b085b0a4b094809450949184907480746074647390634063a07250624031431098ba74b964b9 box5125_12_gram16_run32_eq (run_from_eq row5125Orientation.signs 8 9 0xa210a0b8a196b076a0b580b5b085b0a4b09480945094918490748074607464739063 box5125_12_gram16_run40_eq (run_from_eq row5125Orientation.signs 8 1 0xa210a0b8a196b076a0b580b5b085b0a4b094 box5125_12_gram16_run48_eq (box5125_12_gram16_run56_eq)))))))

def box5125_12_gram16 : Tree 12 := .close 57 0xa210a0b8a196b076a0b580b5b085b0a4b094809450949184907480746074647390634063a07250624031431098ba74b964b965a9b4a954a9a4b854b893b7b3968196b07640769875917460747163b06398ba87ba86ba85baa6b976b974b964b9b7a9b5a9b4a9a4b893b7a097b396a2b59063
private theorem box5125_12_gram16_checked : box5125_12_gram16.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box5125_12_gram16_run (by decide +kernel)

def box5125_12_gram14 : Tree 12 := .split 19 0x93b7b39693b7b39693b7b39693b7b39693b7b39693b7b396403193b7b396437193b7716376b9 10 11 (77420554952947) box5125_12_gram15 box5125_12_gram16
private theorem box5125_12_gram14_checked : box5125_12_gram14.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box5125_12_gram14_run box5125_12_gram14_left_eq box5125_12_gram14_right_eq box5125_12_gram15_checked box5125_12_gram16_checked

def box5125_12_gram12 : Tree 12 := .split 11 0xa4b8a2b592b5a174917485baa6b974b9b7a9b5a9b4a9 6 9 (-94839057151027) box5125_12_gram13 box5125_12_gram14
private theorem box5125_12_gram12_checked : box5125_12_gram12.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box5125_12_gram12_run box5125_12_gram12_left_eq box5125_12_gram12_right_eq box5125_12_gram13_checked box5125_12_gram14_checked

def box5125_12_gram10 : Tree 12 := .split 2 0xa697a695 10 11 (60476423796784) box5125_12_gram11 box5125_12_gram12
private theorem box5125_12_gram10_checked : box5125_12_gram10.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box5125_12_gram10_run box5125_12_gram10_left_eq box5125_12_gram10_right_eq box5125_12_gram11_checked box5125_12_gram12_checked

private def box5125_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram9_right.bind (run row5125Orientation.signs 1 0xa697))).map Grid.toRows)
private def box5125_12_gram17_run0 : Option (Grid 12) := box5125_12_gram17_run0Rows.map Grid.ofRows
private theorem box5125_12_gram17_run0_eq : (box5125_12_gram9_right.bind (run row5125Orientation.signs 1 0xa697)) = box5125_12_gram17_run0 := by decide +kernel

private theorem box5125_12_gram17_run : box5125_12_gram9_right.bind (run row5125Orientation.signs 1 0xa697) = box5125_12_gram17_run0 :=
  box5125_12_gram17_run0_eq

private def box5125_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram17_run0 0 0 10 11 (60476423796784) false).map Grid.toRows)
private def box5125_12_gram17_left : Option (Grid 12) := box5125_12_gram17_leftRows.map Grid.ofRows
private theorem box5125_12_gram17_left_eq : splitChild? row5125Orientation.signs box5125_12_gram17_run0 0 0 10 11 (60476423796784) false = box5125_12_gram17_left := by decide +kernel

private def box5125_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram17_run0 0 0 10 11 (60476423796784) true).map Grid.toRows)
private def box5125_12_gram17_right : Option (Grid 12) := box5125_12_gram17_rightRows.map Grid.ofRows
private theorem box5125_12_gram17_right_eq : splitChild? row5125Orientation.signs box5125_12_gram17_run0 0 0 10 11 (60476423796784) true = box5125_12_gram17_right := by decide +kernel

private def box5125_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram17_left.bind (run row5125Orientation.signs 8 0x74b993b7b48782b587ba85bab7a9b5a9b7a5))).map Grid.toRows)
private def box5125_12_gram18_run0 : Option (Grid 12) := box5125_12_gram18_run0Rows.map Grid.ofRows
private theorem box5125_12_gram18_run0_eq : (box5125_12_gram17_left.bind (run row5125Orientation.signs 8 0x74b993b7b48782b587ba85bab7a9b5a9b7a5)) = box5125_12_gram18_run0 := by decide +kernel

private def box5125_12_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram18_run0.bind (run row5125Orientation.signs 1 0x74b9))).map Grid.toRows)
private def box5125_12_gram18_run8 : Option (Grid 12) := box5125_12_gram18_run8Rows.map Grid.ofRows
private theorem box5125_12_gram18_run8_eq : (box5125_12_gram18_run0.bind (run row5125Orientation.signs 1 0x74b9)) = box5125_12_gram18_run8 := by decide +kernel

private theorem box5125_12_gram18_run : box5125_12_gram17_left.bind (run row5125Orientation.signs 9 0x74b993b7b48782b587ba85bab7a9b5a9b7a5) = box5125_12_gram18_run8 :=
  run_from_eq row5125Orientation.signs 8 1 0x74b993b7b48782b587ba85bab7a9b5a9b7a5 box5125_12_gram18_run0_eq (box5125_12_gram18_run8_eq)

private def box5125_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram18_run8 0 0 6 9 (-49338460039981) false).map Grid.toRows)
private def box5125_12_gram18_left : Option (Grid 12) := box5125_12_gram18_leftRows.map Grid.ofRows
private theorem box5125_12_gram18_left_eq : splitChild? row5125Orientation.signs box5125_12_gram18_run8 0 0 6 9 (-49338460039981) false = box5125_12_gram18_left := by decide +kernel

private def box5125_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram18_run8 0 0 6 9 (-49338460039981) true).map Grid.toRows)
private def box5125_12_gram18_right : Option (Grid 12) := box5125_12_gram18_rightRows.map Grid.ofRows
private theorem box5125_12_gram18_right_eq : splitChild? row5125Orientation.signs box5125_12_gram18_run8 0 0 6 9 (-49338460039981) true = box5125_12_gram18_right := by decide +kernel

private def box5125_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram18_left.bind (run row5125Orientation.signs 8 0xb39693a7a39693a7a39693a7a39693a7a39693a7a396421093a7a3968041403193a7a396b1768174b173437193a7b396a3967143437193a791a6a3967163a6b976b964b993b7b396))).map Grid.toRows)
private def box5125_12_gram19_run0 : Option (Grid 12) := box5125_12_gram19_run0Rows.map Grid.ofRows
private theorem box5125_12_gram19_run0_eq : (box5125_12_gram18_left.bind (run row5125Orientation.signs 8 0xb39693a7a39693a7a39693a7a39693a7a39693a7a396421093a7a3968041403193a7a396b1768174b173437193a7b396a3967143437193a791a6a3967163a6b976b964b993b7b396)) = box5125_12_gram19_run0 := by decide +kernel

private def box5125_12_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram19_run0.bind (run row5125Orientation.signs 8 0xb39693a7a39693a7a39693a7a39693a7a39693a7a396421093a7a3968041403193a7a396b1768174b173437193a7b396a3967143437193a7))).map Grid.toRows)
private def box5125_12_gram19_run8 : Option (Grid 12) := box5125_12_gram19_run8Rows.map Grid.ofRows
private theorem box5125_12_gram19_run8_eq : (box5125_12_gram19_run0.bind (run row5125Orientation.signs 8 0xb39693a7a39693a7a39693a7a39693a7a39693a7a396421093a7a3968041403193a7a396b1768174b173437193a7b396a3967143437193a7)) = box5125_12_gram19_run8 := by decide +kernel

private def box5125_12_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram19_run8.bind (run row5125Orientation.signs 8 0xb39693a7a39693a7a39693a7a39693a7a39693a7a396421093a7a3968041403193a7a396b1768174))).map Grid.toRows)
private def box5125_12_gram19_run16 : Option (Grid 12) := box5125_12_gram19_run16Rows.map Grid.ofRows
private theorem box5125_12_gram19_run16_eq : (box5125_12_gram19_run8.bind (run row5125Orientation.signs 8 0xb39693a7a39693a7a39693a7a39693a7a39693a7a396421093a7a3968041403193a7a396b1768174)) = box5125_12_gram19_run16 := by decide +kernel

private def box5125_12_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram19_run16.bind (run row5125Orientation.signs 8 0xb39693a7a39693a7a39693a7a39693a7a39693a7a3964210))).map Grid.toRows)
private def box5125_12_gram19_run24 : Option (Grid 12) := box5125_12_gram19_run24Rows.map Grid.ofRows
private theorem box5125_12_gram19_run24_eq : (box5125_12_gram19_run16.bind (run row5125Orientation.signs 8 0xb39693a7a39693a7a39693a7a39693a7a39693a7a3964210)) = box5125_12_gram19_run24 := by decide +kernel

private def box5125_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram19_run24.bind (run row5125Orientation.signs 4 0xb39693a7a39693a7))).map Grid.toRows)
private def box5125_12_gram19_run32 : Option (Grid 12) := box5125_12_gram19_run32Rows.map Grid.ofRows
private theorem box5125_12_gram19_run32_eq : (box5125_12_gram19_run24.bind (run row5125Orientation.signs 4 0xb39693a7a39693a7)) = box5125_12_gram19_run32 := by decide +kernel

private theorem box5125_12_gram19_run : box5125_12_gram18_left.bind (run row5125Orientation.signs 36 0xb39693a7a39693a7a39693a7a39693a7a39693a7a396421093a7a3968041403193a7a396b1768174b173437193a7b396a3967143437193a791a6a3967163a6b976b964b993b7b396) = box5125_12_gram19_run32 :=
  run_from_eq row5125Orientation.signs 8 28 0xb39693a7a39693a7a39693a7a39693a7a39693a7a396421093a7a3968041403193a7a396b1768174b173437193a7b396a3967143437193a791a6a3967163a6b976b964b993b7b396 box5125_12_gram19_run0_eq (run_from_eq row5125Orientation.signs 8 20 0xb39693a7a39693a7a39693a7a39693a7a39693a7a396421093a7a3968041403193a7a396b1768174b173437193a7b396a3967143437193a7 box5125_12_gram19_run8_eq (run_from_eq row5125Orientation.signs 8 12 0xb39693a7a39693a7a39693a7a39693a7a39693a7a396421093a7a3968041403193a7a396b1768174 box5125_12_gram19_run16_eq (run_from_eq row5125Orientation.signs 8 4 0xb39693a7a39693a7a39693a7a39693a7a39693a7a3964210 box5125_12_gram19_run24_eq (box5125_12_gram19_run32_eq))))

private def box5125_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram19_run32 0 0 10 11 (43532292640621) false).map Grid.toRows)
private def box5125_12_gram19_left : Option (Grid 12) := box5125_12_gram19_leftRows.map Grid.ofRows
private theorem box5125_12_gram19_left_eq : splitChild? row5125Orientation.signs box5125_12_gram19_run32 0 0 10 11 (43532292640621) false = box5125_12_gram19_left := by decide +kernel

private def box5125_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram19_run32 0 0 10 11 (43532292640621) true).map Grid.toRows)
private def box5125_12_gram19_right : Option (Grid 12) := box5125_12_gram19_rightRows.map Grid.ofRows
private theorem box5125_12_gram19_right_eq : splitChild? row5125Orientation.signs box5125_12_gram19_run32 0 0 10 11 (43532292640621) true = box5125_12_gram19_right := by decide +kernel

private def box5125_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram19_left.bind (run row5125Orientation.signs 8 0x642142706430431042ba61ba40baa4b974b964b943b9b4a9a097a1b6b396a0b5a265b0a4b184a174b0639063a461b261a641a031a4b965a993a7a097b487a487b0875087b1a6b396a3964296a1968196407686b5b265b1849174817480746473906370638172827198ba87ba86ba85ba65baa6b976b974b9b7a9b5a993a7a3b5))).map Grid.toRows)
private def box5125_12_gram20_run0 : Option (Grid 12) := box5125_12_gram20_run0Rows.map Grid.ofRows
private theorem box5125_12_gram20_run0_eq : (box5125_12_gram19_left.bind (run row5125Orientation.signs 8 0x642142706430431042ba61ba40baa4b974b964b943b9b4a9a097a1b6b396a0b5a265b0a4b184a174b0639063a461b261a641a031a4b965a993a7a097b487a487b0875087b1a6b396a3964296a1968196407686b5b265b1849174817480746473906370638172827198ba87ba86ba85ba65baa6b976b974b9b7a9b5a993a7a3b5)) = box5125_12_gram20_run0 := by decide +kernel

private def box5125_12_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram20_run0.bind (run row5125Orientation.signs 8 0x642142706430431042ba61ba40baa4b974b964b943b9b4a9a097a1b6b396a0b5a265b0a4b184a174b0639063a461b261a641a031a4b965a993a7a097b487a487b0875087b1a6b396a3964296a1968196407686b5b265b1849174817480746473906370638172827198ba87ba86ba85ba))).map Grid.toRows)
private def box5125_12_gram20_run8 : Option (Grid 12) := box5125_12_gram20_run8Rows.map Grid.ofRows
private theorem box5125_12_gram20_run8_eq : (box5125_12_gram20_run0.bind (run row5125Orientation.signs 8 0x642142706430431042ba61ba40baa4b974b964b943b9b4a9a097a1b6b396a0b5a265b0a4b184a174b0639063a461b261a641a031a4b965a993a7a097b487a487b0875087b1a6b396a3964296a1968196407686b5b265b1849174817480746473906370638172827198ba87ba86ba85ba)) = box5125_12_gram20_run8 := by decide +kernel

private def box5125_12_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram20_run8.bind (run row5125Orientation.signs 8 0x642142706430431042ba61ba40baa4b974b964b943b9b4a9a097a1b6b396a0b5a265b0a4b184a174b0639063a461b261a641a031a4b965a993a7a097b487a487b0875087b1a6b396a3964296a1968196407686b5b265b1849174817480746473))).map Grid.toRows)
private def box5125_12_gram20_run16 : Option (Grid 12) := box5125_12_gram20_run16Rows.map Grid.ofRows
private theorem box5125_12_gram20_run16_eq : (box5125_12_gram20_run8.bind (run row5125Orientation.signs 8 0x642142706430431042ba61ba40baa4b974b964b943b9b4a9a097a1b6b396a0b5a265b0a4b184a174b0639063a461b261a641a031a4b965a993a7a097b487a487b0875087b1a6b396a3964296a1968196407686b5b265b1849174817480746473)) = box5125_12_gram20_run16 := by decide +kernel

private def box5125_12_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram20_run16.bind (run row5125Orientation.signs 8 0x642142706430431042ba61ba40baa4b974b964b943b9b4a9a097a1b6b396a0b5a265b0a4b184a174b0639063a461b261a641a031a4b965a993a7a097b487a487b0875087b1a6b396a3964296a1968196))).map Grid.toRows)
private def box5125_12_gram20_run24 : Option (Grid 12) := box5125_12_gram20_run24Rows.map Grid.ofRows
private theorem box5125_12_gram20_run24_eq : (box5125_12_gram20_run16.bind (run row5125Orientation.signs 8 0x642142706430431042ba61ba40baa4b974b964b943b9b4a9a097a1b6b396a0b5a265b0a4b184a174b0639063a461b261a641a031a4b965a993a7a097b487a487b0875087b1a6b396a3964296a1968196)) = box5125_12_gram20_run24 := by decide +kernel

private def box5125_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram20_run24.bind (run row5125Orientation.signs 8 0x642142706430431042ba61ba40baa4b974b964b943b9b4a9a097a1b6b396a0b5a265b0a4b184a174b0639063a461b261a641a031a4b965a993a7a097b487a487))).map Grid.toRows)
private def box5125_12_gram20_run32 : Option (Grid 12) := box5125_12_gram20_run32Rows.map Grid.ofRows
private theorem box5125_12_gram20_run32_eq : (box5125_12_gram20_run24.bind (run row5125Orientation.signs 8 0x642142706430431042ba61ba40baa4b974b964b943b9b4a9a097a1b6b396a0b5a265b0a4b184a174b0639063a461b261a641a031a4b965a993a7a097b487a487)) = box5125_12_gram20_run32 := by decide +kernel

private def box5125_12_gram20_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram20_run32.bind (run row5125Orientation.signs 8 0x642142706430431042ba61ba40baa4b974b964b943b9b4a9a097a1b6b396a0b5a265b0a4b184a174b0639063a461b261))).map Grid.toRows)
private def box5125_12_gram20_run40 : Option (Grid 12) := box5125_12_gram20_run40Rows.map Grid.ofRows
private theorem box5125_12_gram20_run40_eq : (box5125_12_gram20_run32.bind (run row5125Orientation.signs 8 0x642142706430431042ba61ba40baa4b974b964b943b9b4a9a097a1b6b396a0b5a265b0a4b184a174b0639063a461b261)) = box5125_12_gram20_run40 := by decide +kernel

private def box5125_12_gram20_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram20_run40.bind (run row5125Orientation.signs 8 0x642142706430431042ba61ba40baa4b974b964b943b9b4a9a097a1b6b396a0b5))).map Grid.toRows)
private def box5125_12_gram20_run48 : Option (Grid 12) := box5125_12_gram20_run48Rows.map Grid.ofRows
private theorem box5125_12_gram20_run48_eq : (box5125_12_gram20_run40.bind (run row5125Orientation.signs 8 0x642142706430431042ba61ba40baa4b974b964b943b9b4a9a097a1b6b396a0b5)) = box5125_12_gram20_run48 := by decide +kernel

private def box5125_12_gram20_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram20_run48.bind (run row5125Orientation.signs 8 0x642142706430431042ba61ba40baa4b9))).map Grid.toRows)
private def box5125_12_gram20_run56 : Option (Grid 12) := box5125_12_gram20_run56Rows.map Grid.ofRows
private theorem box5125_12_gram20_run56_eq : (box5125_12_gram20_run48.bind (run row5125Orientation.signs 8 0x642142706430431042ba61ba40baa4b9)) = box5125_12_gram20_run56 := by decide +kernel

private theorem box5125_12_gram20_run : box5125_12_gram19_left.bind (run row5125Orientation.signs 64 0x642142706430431042ba61ba40baa4b974b964b943b9b4a9a097a1b6b396a0b5a265b0a4b184a174b0639063a461b261a641a031a4b965a993a7a097b487a487b0875087b1a6b396a3964296a1968196407686b5b265b1849174817480746473906370638172827198ba87ba86ba85ba65baa6b976b974b9b7a9b5a993a7a3b5) = box5125_12_gram20_run56 :=
  run_from_eq row5125Orientation.signs 8 56 0x642142706430431042ba61ba40baa4b974b964b943b9b4a9a097a1b6b396a0b5a265b0a4b184a174b0639063a461b261a641a031a4b965a993a7a097b487a487b0875087b1a6b396a3964296a1968196407686b5b265b1849174817480746473906370638172827198ba87ba86ba85ba65baa6b976b974b9b7a9b5a993a7a3b5 box5125_12_gram20_run0_eq (run_from_eq row5125Orientation.signs 8 48 0x642142706430431042ba61ba40baa4b974b964b943b9b4a9a097a1b6b396a0b5a265b0a4b184a174b0639063a461b261a641a031a4b965a993a7a097b487a487b0875087b1a6b396a3964296a1968196407686b5b265b1849174817480746473906370638172827198ba87ba86ba85ba box5125_12_gram20_run8_eq (run_from_eq row5125Orientation.signs 8 40 0x642142706430431042ba61ba40baa4b974b964b943b9b4a9a097a1b6b396a0b5a265b0a4b184a174b0639063a461b261a641a031a4b965a993a7a097b487a487b0875087b1a6b396a3964296a1968196407686b5b265b1849174817480746473 box5125_12_gram20_run16_eq (run_from_eq row5125Orientation.signs 8 32 0x642142706430431042ba61ba40baa4b974b964b943b9b4a9a097a1b6b396a0b5a265b0a4b184a174b0639063a461b261a641a031a4b965a993a7a097b487a487b0875087b1a6b396a3964296a1968196 box5125_12_gram20_run24_eq (run_from_eq row5125Orientation.signs 8 24 0x642142706430431042ba61ba40baa4b974b964b943b9b4a9a097a1b6b396a0b5a265b0a4b184a174b0639063a461b261a641a031a4b965a993a7a097b487a487 box5125_12_gram20_run32_eq (run_from_eq row5125Orientation.signs 8 16 0x642142706430431042ba61ba40baa4b974b964b943b9b4a9a097a1b6b396a0b5a265b0a4b184a174b0639063a461b261 box5125_12_gram20_run40_eq (run_from_eq row5125Orientation.signs 8 8 0x642142706430431042ba61ba40baa4b974b964b943b9b4a9a097a1b6b396a0b5 box5125_12_gram20_run48_eq (box5125_12_gram20_run56_eq)))))))

def box5125_12_gram20 : Tree 12 := .close 64 0x642142706430431042ba61ba40baa4b974b964b943b9b4a9a097a1b6b396a0b5a265b0a4b184a174b0639063a461b261a641a031a4b965a993a7a097b487a487b0875087b1a6b396a3964296a1968196407686b5b265b1849174817480746473906370638172827198ba87ba86ba85ba65baa6b976b974b9b7a9b5a993a7a3b5
private theorem box5125_12_gram20_checked : box5125_12_gram20.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box5125_12_gram20_run (by decide +kernel)

private def box5125_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram19_right.bind (run row5125Orientation.signs 8 0x8741743181ba71b9a1b8b1a8a19681968194918498bab1a6a196819698759174716398ba87ba86ba85baa6b976b974b9b7a9b5a9))).map Grid.toRows)
private def box5125_12_gram21_run0 : Option (Grid 12) := box5125_12_gram21_run0Rows.map Grid.ofRows
private theorem box5125_12_gram21_run0_eq : (box5125_12_gram19_right.bind (run row5125Orientation.signs 8 0x8741743181ba71b9a1b8b1a8a19681968194918498bab1a6a196819698759174716398ba87ba86ba85baa6b976b974b9b7a9b5a9)) = box5125_12_gram21_run0 := by decide +kernel

private def box5125_12_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram21_run0.bind (run row5125Orientation.signs 8 0x8741743181ba71b9a1b8b1a8a19681968194918498bab1a6a196819698759174716398ba))).map Grid.toRows)
private def box5125_12_gram21_run8 : Option (Grid 12) := box5125_12_gram21_run8Rows.map Grid.ofRows
private theorem box5125_12_gram21_run8_eq : (box5125_12_gram21_run0.bind (run row5125Orientation.signs 8 0x8741743181ba71b9a1b8b1a8a19681968194918498bab1a6a196819698759174716398ba)) = box5125_12_gram21_run8 := by decide +kernel

private def box5125_12_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram21_run8.bind (run row5125Orientation.signs 8 0x8741743181ba71b9a1b8b1a8a196819681949184))).map Grid.toRows)
private def box5125_12_gram21_run16 : Option (Grid 12) := box5125_12_gram21_run16Rows.map Grid.ofRows
private theorem box5125_12_gram21_run16_eq : (box5125_12_gram21_run8.bind (run row5125Orientation.signs 8 0x8741743181ba71b9a1b8b1a8a196819681949184)) = box5125_12_gram21_run16 := by decide +kernel

private def box5125_12_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram21_run16.bind (run row5125Orientation.signs 2 0x87417431))).map Grid.toRows)
private def box5125_12_gram21_run24 : Option (Grid 12) := box5125_12_gram21_run24Rows.map Grid.ofRows
private theorem box5125_12_gram21_run24_eq : (box5125_12_gram21_run16.bind (run row5125Orientation.signs 2 0x87417431)) = box5125_12_gram21_run24 := by decide +kernel

private theorem box5125_12_gram21_run : box5125_12_gram19_right.bind (run row5125Orientation.signs 26 0x8741743181ba71b9a1b8b1a8a19681968194918498bab1a6a196819698759174716398ba87ba86ba85baa6b976b974b9b7a9b5a9) = box5125_12_gram21_run24 :=
  run_from_eq row5125Orientation.signs 8 18 0x8741743181ba71b9a1b8b1a8a19681968194918498bab1a6a196819698759174716398ba87ba86ba85baa6b976b974b9b7a9b5a9 box5125_12_gram21_run0_eq (run_from_eq row5125Orientation.signs 8 10 0x8741743181ba71b9a1b8b1a8a19681968194918498bab1a6a196819698759174716398ba box5125_12_gram21_run8_eq (run_from_eq row5125Orientation.signs 8 2 0x8741743181ba71b9a1b8b1a8a196819681949184 box5125_12_gram21_run16_eq (box5125_12_gram21_run24_eq)))

def box5125_12_gram21 : Tree 12 := .close 26 0x8741743181ba71b9a1b8b1a8a19681968194918498bab1a6a196819698759174716398ba87ba86ba85baa6b976b974b9b7a9b5a9
private theorem box5125_12_gram21_checked : box5125_12_gram21.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box5125_12_gram21_run (by decide +kernel)

def box5125_12_gram19 : Tree 12 := .split 36 0xb39693a7a39693a7a39693a7a39693a7a39693a7a396421093a7a3968041403193a7a396b1768174b173437193a7b396a3967143437193a791a6a3967163a6b976b964b993b7b396 10 11 (43532292640621) box5125_12_gram20 box5125_12_gram21
private theorem box5125_12_gram19_checked : box5125_12_gram19.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box5125_12_gram19_run box5125_12_gram19_left_eq box5125_12_gram19_right_eq box5125_12_gram20_checked box5125_12_gram21_checked

private def box5125_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram18_right.bind (run row5125Orientation.signs 8 0x651051ba65a9b1a6a695a175b18481746173b153714351625062605260324371326150316521213065a951a7a69781757143516243713261762165a9a1969174b173617371635163a6b976b965b9))).map Grid.toRows)
private def box5125_12_gram22_run0 : Option (Grid 12) := box5125_12_gram22_run0Rows.map Grid.ofRows
private theorem box5125_12_gram22_run0_eq : (box5125_12_gram18_right.bind (run row5125Orientation.signs 8 0x651051ba65a9b1a6a695a175b18481746173b153714351625062605260324371326150316521213065a951a7a69781757143516243713261762165a9a1969174b173617371635163a6b976b965b9)) = box5125_12_gram22_run0 := by decide +kernel

private def box5125_12_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram22_run0.bind (run row5125Orientation.signs 8 0x651051ba65a9b1a6a695a175b18481746173b153714351625062605260324371326150316521213065a951a7a69781757143516243713261762165a9a196))).map Grid.toRows)
private def box5125_12_gram22_run8 : Option (Grid 12) := box5125_12_gram22_run8Rows.map Grid.ofRows
private theorem box5125_12_gram22_run8_eq : (box5125_12_gram22_run0.bind (run row5125Orientation.signs 8 0x651051ba65a9b1a6a695a175b18481746173b153714351625062605260324371326150316521213065a951a7a69781757143516243713261762165a9a196)) = box5125_12_gram22_run8 := by decide +kernel

private def box5125_12_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram22_run8.bind (run row5125Orientation.signs 8 0x651051ba65a9b1a6a695a175b18481746173b153714351625062605260324371326150316521213065a951a7a697))).map Grid.toRows)
private def box5125_12_gram22_run16 : Option (Grid 12) := box5125_12_gram22_run16Rows.map Grid.ofRows
private theorem box5125_12_gram22_run16_eq : (box5125_12_gram22_run8.bind (run row5125Orientation.signs 8 0x651051ba65a9b1a6a695a175b18481746173b153714351625062605260324371326150316521213065a951a7a697)) = box5125_12_gram22_run16 := by decide +kernel

private def box5125_12_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram22_run16.bind (run row5125Orientation.signs 8 0x651051ba65a9b1a6a695a175b18481746173b15371435162506260526032))).map Grid.toRows)
private def box5125_12_gram22_run24 : Option (Grid 12) := box5125_12_gram22_run24Rows.map Grid.ofRows
private theorem box5125_12_gram22_run24_eq : (box5125_12_gram22_run16.bind (run row5125Orientation.signs 8 0x651051ba65a9b1a6a695a175b18481746173b15371435162506260526032)) = box5125_12_gram22_run24 := by decide +kernel

private def box5125_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram22_run24.bind (run row5125Orientation.signs 7 0x651051ba65a9b1a6a695a175b184))).map Grid.toRows)
private def box5125_12_gram22_run32 : Option (Grid 12) := box5125_12_gram22_run32Rows.map Grid.ofRows
private theorem box5125_12_gram22_run32_eq : (box5125_12_gram22_run24.bind (run row5125Orientation.signs 7 0x651051ba65a9b1a6a695a175b184)) = box5125_12_gram22_run32 := by decide +kernel

private theorem box5125_12_gram22_run : box5125_12_gram18_right.bind (run row5125Orientation.signs 39 0x651051ba65a9b1a6a695a175b18481746173b153714351625062605260324371326150316521213065a951a7a69781757143516243713261762165a9a1969174b173617371635163a6b976b965b9) = box5125_12_gram22_run32 :=
  run_from_eq row5125Orientation.signs 8 31 0x651051ba65a9b1a6a695a175b18481746173b153714351625062605260324371326150316521213065a951a7a69781757143516243713261762165a9a1969174b173617371635163a6b976b965b9 box5125_12_gram22_run0_eq (run_from_eq row5125Orientation.signs 8 23 0x651051ba65a9b1a6a695a175b18481746173b153714351625062605260324371326150316521213065a951a7a69781757143516243713261762165a9a196 box5125_12_gram22_run8_eq (run_from_eq row5125Orientation.signs 8 15 0x651051ba65a9b1a6a695a175b18481746173b153714351625062605260324371326150316521213065a951a7a697 box5125_12_gram22_run16_eq (run_from_eq row5125Orientation.signs 8 7 0x651051ba65a9b1a6a695a175b18481746173b15371435162506260526032 box5125_12_gram22_run24_eq (box5125_12_gram22_run32_eq))))

def box5125_12_gram22 : Tree 12 := .close 39 0x651051ba65a9b1a6a695a175b18481746173b153714351625062605260324371326150316521213065a951a7a69781757143516243713261762165a9a1969174b173617371635163a6b976b965b9
private theorem box5125_12_gram22_checked : box5125_12_gram22.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box5125_12_gram22_run (by decide +kernel)

def box5125_12_gram18 : Tree 12 := .split 9 0x74b993b7b48782b587ba85bab7a9b5a9b7a5 6 9 (-49338460039981) box5125_12_gram19 box5125_12_gram22
private theorem box5125_12_gram18_checked : box5125_12_gram18.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box5125_12_gram18_run box5125_12_gram18_left_eq box5125_12_gram18_right_eq box5125_12_gram19_checked box5125_12_gram22_checked

private def box5125_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram17_right.bind (run row5125Orientation.signs 8 0x6173714343713261643140316173714343717163a6b976b9b7a9b4a9))).map Grid.toRows)
private def box5125_12_gram23_run0 : Option (Grid 12) := box5125_12_gram23_run0Rows.map Grid.ofRows
private theorem box5125_12_gram23_run0_eq : (box5125_12_gram17_right.bind (run row5125Orientation.signs 8 0x6173714343713261643140316173714343717163a6b976b9b7a9b4a9)) = box5125_12_gram23_run0 := by decide +kernel

private def box5125_12_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram23_run0.bind (run row5125Orientation.signs 6 0x617371434371326164314031))).map Grid.toRows)
private def box5125_12_gram23_run8 : Option (Grid 12) := box5125_12_gram23_run8Rows.map Grid.ofRows
private theorem box5125_12_gram23_run8_eq : (box5125_12_gram23_run0.bind (run row5125Orientation.signs 6 0x617371434371326164314031)) = box5125_12_gram23_run8 := by decide +kernel

private theorem box5125_12_gram23_run : box5125_12_gram17_right.bind (run row5125Orientation.signs 14 0x6173714343713261643140316173714343717163a6b976b9b7a9b4a9) = box5125_12_gram23_run8 :=
  run_from_eq row5125Orientation.signs 8 6 0x6173714343713261643140316173714343717163a6b976b9b7a9b4a9 box5125_12_gram23_run0_eq (box5125_12_gram23_run8_eq)

private def box5125_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram23_run8 0 0 6 9 (-49338460039981) false).map Grid.toRows)
private def box5125_12_gram23_left : Option (Grid 12) := box5125_12_gram23_leftRows.map Grid.ofRows
private theorem box5125_12_gram23_left_eq : splitChild? row5125Orientation.signs box5125_12_gram23_run8 0 0 6 9 (-49338460039981) false = box5125_12_gram23_left := by decide +kernel

private def box5125_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram23_run8 0 0 6 9 (-49338460039981) true).map Grid.toRows)
private def box5125_12_gram23_right : Option (Grid 12) := box5125_12_gram23_rightRows.map Grid.ofRows
private theorem box5125_12_gram23_right_eq : splitChild? row5125Orientation.signs box5125_12_gram23_run8 0 0 6 9 (-49338460039981) true = box5125_12_gram23_right := by decide +kernel

private def box5125_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram23_left.bind (run row5125Orientation.signs 8 0x51a7a196a69776212130321032612130321032612130321064b99163326121303210))).map Grid.toRows)
private def box5125_12_gram24_run0 : Option (Grid 12) := box5125_12_gram24_run0Rows.map Grid.ofRows
private theorem box5125_12_gram24_run0_eq : (box5125_12_gram23_left.bind (run row5125Orientation.signs 8 0x51a7a196a69776212130321032612130321032612130321064b99163326121303210)) = box5125_12_gram24_run0 := by decide +kernel

private def box5125_12_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram24_run0.bind (run row5125Orientation.signs 8 0x51a7a196a697762121303210326121303210))).map Grid.toRows)
private def box5125_12_gram24_run8 : Option (Grid 12) := box5125_12_gram24_run8Rows.map Grid.ofRows
private theorem box5125_12_gram24_run8_eq : (box5125_12_gram24_run0.bind (run row5125Orientation.signs 8 0x51a7a196a697762121303210326121303210)) = box5125_12_gram24_run8 := by decide +kernel

private def box5125_12_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram24_run8.bind (run row5125Orientation.signs 1 0x51a7))).map Grid.toRows)
private def box5125_12_gram24_run16 : Option (Grid 12) := box5125_12_gram24_run16Rows.map Grid.ofRows
private theorem box5125_12_gram24_run16_eq : (box5125_12_gram24_run8.bind (run row5125Orientation.signs 1 0x51a7)) = box5125_12_gram24_run16 := by decide +kernel

private theorem box5125_12_gram24_run : box5125_12_gram23_left.bind (run row5125Orientation.signs 17 0x51a7a196a69776212130321032612130321032612130321064b99163326121303210) = box5125_12_gram24_run16 :=
  run_from_eq row5125Orientation.signs 8 9 0x51a7a196a69776212130321032612130321032612130321064b99163326121303210 box5125_12_gram24_run0_eq (run_from_eq row5125Orientation.signs 8 1 0x51a7a196a697762121303210326121303210 box5125_12_gram24_run8_eq (box5125_12_gram24_run16_eq))

private def box5125_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram24_run16 0 0 10 11 (77420554952947) false).map Grid.toRows)
private def box5125_12_gram24_left : Option (Grid 12) := box5125_12_gram24_leftRows.map Grid.ofRows
private theorem box5125_12_gram24_left_eq : splitChild? row5125Orientation.signs box5125_12_gram24_run16 0 0 10 11 (77420554952947) false = box5125_12_gram24_left := by decide +kernel

private def box5125_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_12_gram24_run16 0 0 10 11 (77420554952947) true).map Grid.toRows)
private def box5125_12_gram24_right : Option (Grid 12) := box5125_12_gram24_rightRows.map Grid.ofRows
private theorem box5125_12_gram24_right_eq : splitChild? row5125Orientation.signs box5125_12_gram24_run16 0 0 10 11 (77420554952947) true = box5125_12_gram24_right := by decide +kernel

private def box5125_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram24_left.bind (run row5125Orientation.signs 8 0xb7424291b26192614261b251643143214270421064b951a9b1a8b498a196b176407642958194b184918492616431403198ba51a75487a196819698759174437198ba87ba86ba85baa6b974b9b7a9b5a9))).map Grid.toRows)
private def box5125_12_gram25_run0 : Option (Grid 12) := box5125_12_gram25_run0Rows.map Grid.ofRows
private theorem box5125_12_gram25_run0_eq : (box5125_12_gram24_left.bind (run row5125Orientation.signs 8 0xb7424291b26192614261b251643143214270421064b951a9b1a8b498a196b176407642958194b184918492616431403198ba51a75487a196819698759174437198ba87ba86ba85baa6b974b9b7a9b5a9)) = box5125_12_gram25_run0 := by decide +kernel

private def box5125_12_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram25_run0.bind (run row5125Orientation.signs 8 0xb7424291b26192614261b251643143214270421064b951a9b1a8b498a196b176407642958194b184918492616431403198ba51a75487a1968196987591744371))).map Grid.toRows)
private def box5125_12_gram25_run8 : Option (Grid 12) := box5125_12_gram25_run8Rows.map Grid.ofRows
private theorem box5125_12_gram25_run8_eq : (box5125_12_gram25_run0.bind (run row5125Orientation.signs 8 0xb7424291b26192614261b251643143214270421064b951a9b1a8b498a196b176407642958194b184918492616431403198ba51a75487a1968196987591744371)) = box5125_12_gram25_run8 := by decide +kernel

private def box5125_12_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram25_run8.bind (run row5125Orientation.signs 8 0xb7424291b26192614261b251643143214270421064b951a9b1a8b498a196b176407642958194b1849184926164314031))).map Grid.toRows)
private def box5125_12_gram25_run16 : Option (Grid 12) := box5125_12_gram25_run16Rows.map Grid.ofRows
private theorem box5125_12_gram25_run16_eq : (box5125_12_gram25_run8.bind (run row5125Orientation.signs 8 0xb7424291b26192614261b251643143214270421064b951a9b1a8b498a196b176407642958194b1849184926164314031)) = box5125_12_gram25_run16 := by decide +kernel

private def box5125_12_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram25_run16.bind (run row5125Orientation.signs 8 0xb7424291b26192614261b251643143214270421064b951a9b1a8b498a196b176))).map Grid.toRows)
private def box5125_12_gram25_run24 : Option (Grid 12) := box5125_12_gram25_run24Rows.map Grid.ofRows
private theorem box5125_12_gram25_run24_eq : (box5125_12_gram25_run16.bind (run row5125Orientation.signs 8 0xb7424291b26192614261b251643143214270421064b951a9b1a8b498a196b176)) = box5125_12_gram25_run24 := by decide +kernel

private def box5125_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram25_run24.bind (run row5125Orientation.signs 8 0xb7424291b26192614261b25164314321))).map Grid.toRows)
private def box5125_12_gram25_run32 : Option (Grid 12) := box5125_12_gram25_run32Rows.map Grid.ofRows
private theorem box5125_12_gram25_run32_eq : (box5125_12_gram25_run24.bind (run row5125Orientation.signs 8 0xb7424291b26192614261b25164314321)) = box5125_12_gram25_run32 := by decide +kernel

private theorem box5125_12_gram25_run : box5125_12_gram24_left.bind (run row5125Orientation.signs 40 0xb7424291b26192614261b251643143214270421064b951a9b1a8b498a196b176407642958194b184918492616431403198ba51a75487a196819698759174437198ba87ba86ba85baa6b974b9b7a9b5a9) = box5125_12_gram25_run32 :=
  run_from_eq row5125Orientation.signs 8 32 0xb7424291b26192614261b251643143214270421064b951a9b1a8b498a196b176407642958194b184918492616431403198ba51a75487a196819698759174437198ba87ba86ba85baa6b974b9b7a9b5a9 box5125_12_gram25_run0_eq (run_from_eq row5125Orientation.signs 8 24 0xb7424291b26192614261b251643143214270421064b951a9b1a8b498a196b176407642958194b184918492616431403198ba51a75487a1968196987591744371 box5125_12_gram25_run8_eq (run_from_eq row5125Orientation.signs 8 16 0xb7424291b26192614261b251643143214270421064b951a9b1a8b498a196b176407642958194b1849184926164314031 box5125_12_gram25_run16_eq (run_from_eq row5125Orientation.signs 8 8 0xb7424291b26192614261b251643143214270421064b951a9b1a8b498a196b176 box5125_12_gram25_run24_eq (box5125_12_gram25_run32_eq))))

def box5125_12_gram25 : Tree 12 := .close 40 0xb7424291b26192614261b251643143214270421064b951a9b1a8b498a196b176407642958194b184918492616431403198ba51a75487a196819698759174437198ba87ba86ba85baa6b974b9b7a9b5a9
private theorem box5125_12_gram25_checked : box5125_12_gram25.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box5125_12_gram25_run (by decide +kernel)

private def box5125_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram24_right.bind (run row5125Orientation.signs 8 0x4261425164704270421064a954a9a4b854b85187407687b5817460746173716351637143437185baa6b976b965b974b9b7a9b5a9b4a964a9a4b8))).map Grid.toRows)
private def box5125_12_gram26_run0 : Option (Grid 12) := box5125_12_gram26_run0Rows.map Grid.ofRows
private theorem box5125_12_gram26_run0_eq : (box5125_12_gram24_right.bind (run row5125Orientation.signs 8 0x4261425164704270421064a954a9a4b854b85187407687b5817460746173716351637143437185baa6b976b965b974b9b7a9b5a9b4a964a9a4b8)) = box5125_12_gram26_run0 := by decide +kernel

private def box5125_12_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram26_run0.bind (run row5125Orientation.signs 8 0x4261425164704270421064a954a9a4b854b85187407687b5817460746173716351637143437185baa6b9))).map Grid.toRows)
private def box5125_12_gram26_run8 : Option (Grid 12) := box5125_12_gram26_run8Rows.map Grid.ofRows
private theorem box5125_12_gram26_run8_eq : (box5125_12_gram26_run0.bind (run row5125Orientation.signs 8 0x4261425164704270421064a954a9a4b854b85187407687b5817460746173716351637143437185baa6b9)) = box5125_12_gram26_run8 := by decide +kernel

private def box5125_12_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram26_run8.bind (run row5125Orientation.signs 8 0x4261425164704270421064a954a9a4b854b85187407687b58174))).map Grid.toRows)
private def box5125_12_gram26_run16 : Option (Grid 12) := box5125_12_gram26_run16Rows.map Grid.ofRows
private theorem box5125_12_gram26_run16_eq : (box5125_12_gram26_run8.bind (run row5125Orientation.signs 8 0x4261425164704270421064a954a9a4b854b85187407687b58174)) = box5125_12_gram26_run16 := by decide +kernel

private def box5125_12_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram26_run16.bind (run row5125Orientation.signs 5 0x42614251647042704210))).map Grid.toRows)
private def box5125_12_gram26_run24 : Option (Grid 12) := box5125_12_gram26_run24Rows.map Grid.ofRows
private theorem box5125_12_gram26_run24_eq : (box5125_12_gram26_run16.bind (run row5125Orientation.signs 5 0x42614251647042704210)) = box5125_12_gram26_run24 := by decide +kernel

private theorem box5125_12_gram26_run : box5125_12_gram24_right.bind (run row5125Orientation.signs 29 0x4261425164704270421064a954a9a4b854b85187407687b5817460746173716351637143437185baa6b976b965b974b9b7a9b5a9b4a964a9a4b8) = box5125_12_gram26_run24 :=
  run_from_eq row5125Orientation.signs 8 21 0x4261425164704270421064a954a9a4b854b85187407687b5817460746173716351637143437185baa6b976b965b974b9b7a9b5a9b4a964a9a4b8 box5125_12_gram26_run0_eq (run_from_eq row5125Orientation.signs 8 13 0x4261425164704270421064a954a9a4b854b85187407687b5817460746173716351637143437185baa6b9 box5125_12_gram26_run8_eq (run_from_eq row5125Orientation.signs 8 5 0x4261425164704270421064a954a9a4b854b85187407687b58174 box5125_12_gram26_run16_eq (box5125_12_gram26_run24_eq)))

def box5125_12_gram26 : Tree 12 := .close 29 0x4261425164704270421064a954a9a4b854b85187407687b5817460746173716351637143437185baa6b976b965b974b9b7a9b5a9b4a964a9a4b8
private theorem box5125_12_gram26_checked : box5125_12_gram26.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box5125_12_gram26_run (by decide +kernel)

def box5125_12_gram24 : Tree 12 := .split 17 0x51a7a196a69776212130321032612130321032612130321064b99163326121303210 10 11 (77420554952947) box5125_12_gram25 box5125_12_gram26
private theorem box5125_12_gram24_checked : box5125_12_gram24.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box5125_12_gram24_run box5125_12_gram24_left_eq box5125_12_gram24_right_eq box5125_12_gram25_checked box5125_12_gram26_checked

private def box5125_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram23_right.bind (run row5125Orientation.signs 8 0x71a5a1757163516276b965a951a7a697a196916376212130))).map Grid.toRows)
private def box5125_12_gram27_run0 : Option (Grid 12) := box5125_12_gram27_run0Rows.map Grid.ofRows
private theorem box5125_12_gram27_run0_eq : (box5125_12_gram23_right.bind (run row5125Orientation.signs 8 0x71a5a1757163516276b965a951a7a697a196916376212130)) = box5125_12_gram27_run0 := by decide +kernel

private def box5125_12_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram27_run0.bind (run row5125Orientation.signs 4 0x71a5a17571635162))).map Grid.toRows)
private def box5125_12_gram27_run8 : Option (Grid 12) := box5125_12_gram27_run8Rows.map Grid.ofRows
private theorem box5125_12_gram27_run8_eq : (box5125_12_gram27_run0.bind (run row5125Orientation.signs 4 0x71a5a17571635162)) = box5125_12_gram27_run8 := by decide +kernel

private theorem box5125_12_gram27_run : box5125_12_gram23_right.bind (run row5125Orientation.signs 12 0x71a5a1757163516276b965a951a7a697a196916376212130) = box5125_12_gram27_run8 :=
  run_from_eq row5125Orientation.signs 8 4 0x71a5a1757163516276b965a951a7a697a196916376212130 box5125_12_gram27_run0_eq (box5125_12_gram27_run8_eq)

def box5125_12_gram27 : Tree 12 := .close 12 0x71a5a1757163516276b965a951a7a697a196916376212130
private theorem box5125_12_gram27_checked : box5125_12_gram27.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box5125_12_gram27_run (by decide +kernel)

def box5125_12_gram23 : Tree 12 := .split 14 0x6173714343713261643140316173714343717163a6b976b9b7a9b4a9 6 9 (-49338460039981) box5125_12_gram24 box5125_12_gram27
private theorem box5125_12_gram23_checked : box5125_12_gram23.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box5125_12_gram23_run box5125_12_gram23_left_eq box5125_12_gram23_right_eq box5125_12_gram24_checked box5125_12_gram27_checked

def box5125_12_gram17 : Tree 12 := .split 1 0xa697 10 11 (60476423796784) box5125_12_gram18 box5125_12_gram23
private theorem box5125_12_gram17_checked : box5125_12_gram17.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box5125_12_gram17_run box5125_12_gram17_left_eq box5125_12_gram17_right_eq box5125_12_gram18_checked box5125_12_gram23_checked

def box5125_12_gram9 : Tree 12 := .split 1 0xb7a5 6 9 (-72088758595504) box5125_12_gram10 box5125_12_gram17
private theorem box5125_12_gram9_checked : box5125_12_gram9.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box5125_12_gram9_run box5125_12_gram9_left_eq box5125_12_gram9_right_eq box5125_12_gram10_checked box5125_12_gram17_checked

private def box5125_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram8_right.bind (run row5125Orientation.signs 8 0x40314310437240723241429574a954a9a4b854b7ba75b7a9b4a9))).map Grid.toRows)
private def box5125_12_gram28_run0 : Option (Grid 12) := box5125_12_gram28_run0Rows.map Grid.ofRows
private theorem box5125_12_gram28_run0_eq : (box5125_12_gram8_right.bind (run row5125Orientation.signs 8 0x40314310437240723241429574a954a9a4b854b7ba75b7a9b4a9)) = box5125_12_gram28_run0 := by decide +kernel

private def box5125_12_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_12_gram28_run0.bind (run row5125Orientation.signs 5 0x40314310437240723241))).map Grid.toRows)
private def box5125_12_gram28_run8 : Option (Grid 12) := box5125_12_gram28_run8Rows.map Grid.ofRows
private theorem box5125_12_gram28_run8_eq : (box5125_12_gram28_run0.bind (run row5125Orientation.signs 5 0x40314310437240723241)) = box5125_12_gram28_run8 := by decide +kernel

private theorem box5125_12_gram28_run : box5125_12_gram8_right.bind (run row5125Orientation.signs 13 0x40314310437240723241429574a954a9a4b854b7ba75b7a9b4a9) = box5125_12_gram28_run8 :=
  run_from_eq row5125Orientation.signs 8 5 0x40314310437240723241429574a954a9a4b854b7ba75b7a9b4a9 box5125_12_gram28_run0_eq (box5125_12_gram28_run8_eq)

def box5125_12_gram28 : Tree 12 := .close 13 0x40314310437240723241429574a954a9a4b854b7ba75b7a9b4a9
private theorem box5125_12_gram28_checked : box5125_12_gram28.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box5125_12_gram28_run (by decide +kernel)

def box5125_12_gram8 : Tree 12 := .split 21 0x762121304210603232612130321021303210326121303210326121303210326121303210326121303210 10 11 (94364686109110) box5125_12_gram9 box5125_12_gram28
private theorem box5125_12_gram8_checked : box5125_12_gram8.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box5125_12_gram8_run box5125_12_gram8_left_eq box5125_12_gram8_right_eq box5125_12_gram9_checked box5125_12_gram28_checked

def box5125_12_gram0 : Tree 12 := .split 15 0x517371434371326140312130321054a9a173516371434371326121303210 6 9 (-117589355706549) box5125_12_gram1 box5125_12_gram8
private theorem box5125_12_gram0_checked : box5125_12_gram0.checkToFrom row5125Orientation.signs (fun _ => false) box5125_12_start = true :=
  Tree.checkToFrom_split_eq box5125_12_gram0_run box5125_12_gram0_left_eq box5125_12_gram0_right_eq box5125_12_gram1_checked box5125_12_gram8_checked

def box5125_12 : CoherenceTree 12 := .box box5125_12_gram0

theorem box5125_12_checked : box5125_12.withAngles row5125Pattern row5125Orientation.signs row5125Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5125Pattern) (s := row5125Orientation.signs) (cuts := row5125Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box5125_12_gram0)
    box5125_12_start_eq box5125_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
