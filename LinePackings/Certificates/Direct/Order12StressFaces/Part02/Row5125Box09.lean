module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5125 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5125_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5125Pattern row5125Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box5125_9_start : Option (Grid 12) := box5125_9_startRows.map Grid.ofRows
private theorem box5125_9_start_eq : (some (angleStart row5125Pattern row5125Cuts (207112806300908, 207482242207841))) = box5125_9_start := by decide +kernel

private def box5125_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_start.bind (run row5125Orientation.signs 8 0x403121307143437132612130b4a9a174516371434371326121303210))).map Grid.toRows)
private def box5125_9_gram0_run0 : Option (Grid 12) := box5125_9_gram0_run0Rows.map Grid.ofRows
private theorem box5125_9_gram0_run0_eq : (box5125_9_start.bind (run row5125Orientation.signs 8 0x403121307143437132612130b4a9a174516371434371326121303210)) = box5125_9_gram0_run0 := by decide +kernel

private def box5125_9_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram0_run0.bind (run row5125Orientation.signs 6 0x403121307143437132612130))).map Grid.toRows)
private def box5125_9_gram0_run8 : Option (Grid 12) := box5125_9_gram0_run8Rows.map Grid.ofRows
private theorem box5125_9_gram0_run8_eq : (box5125_9_gram0_run0.bind (run row5125Orientation.signs 6 0x403121307143437132612130)) = box5125_9_gram0_run8 := by decide +kernel

private theorem box5125_9_gram0_run : box5125_9_start.bind (run row5125Orientation.signs 14 0x403121307143437132612130b4a9a174516371434371326121303210) = box5125_9_gram0_run8 :=
  run_from_eq row5125Orientation.signs 8 6 0x403121307143437132612130b4a9a174516371434371326121303210 box5125_9_gram0_run0_eq (box5125_9_gram0_run8_eq)

private def box5125_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram0_run8 0 0 6 9 (-115399824534878) false).map Grid.toRows)
private def box5125_9_gram0_left : Option (Grid 12) := box5125_9_gram0_leftRows.map Grid.ofRows
private theorem box5125_9_gram0_left_eq : splitChild? row5125Orientation.signs box5125_9_gram0_run8 0 0 6 9 (-115399824534878) false = box5125_9_gram0_left := by decide +kernel

private def box5125_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram0_run8 0 0 6 9 (-115399824534878) true).map Grid.toRows)
private def box5125_9_gram0_right : Option (Grid 12) := box5125_9_gram0_rightRows.map Grid.ofRows
private theorem box5125_9_gram0_right_eq : splitChild? row5125Orientation.signs box5125_9_gram0_run8 0 0 6 9 (-115399824534878) true = box5125_9_gram0_right := by decide +kernel

private def box5125_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram0_left.bind (run row5125Orientation.signs 8 0x421093212130321032612130321032612130321032612130321064b964a9a695326121303210))).map Grid.toRows)
private def box5125_9_gram1_run0 : Option (Grid 12) := box5125_9_gram1_run0Rows.map Grid.ofRows
private theorem box5125_9_gram1_run0_eq : (box5125_9_gram0_left.bind (run row5125Orientation.signs 8 0x421093212130321032612130321032612130321032612130321064b964a9a695326121303210)) = box5125_9_gram1_run0 := by decide +kernel

private def box5125_9_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram1_run0.bind (run row5125Orientation.signs 8 0x42109321213032103261213032103261213032103261))).map Grid.toRows)
private def box5125_9_gram1_run8 : Option (Grid 12) := box5125_9_gram1_run8Rows.map Grid.ofRows
private theorem box5125_9_gram1_run8_eq : (box5125_9_gram1_run0.bind (run row5125Orientation.signs 8 0x42109321213032103261213032103261213032103261)) = box5125_9_gram1_run8 := by decide +kernel

private def box5125_9_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram1_run8.bind (run row5125Orientation.signs 3 0x421093212130))).map Grid.toRows)
private def box5125_9_gram1_run16 : Option (Grid 12) := box5125_9_gram1_run16Rows.map Grid.ofRows
private theorem box5125_9_gram1_run16_eq : (box5125_9_gram1_run8.bind (run row5125Orientation.signs 3 0x421093212130)) = box5125_9_gram1_run16 := by decide +kernel

private theorem box5125_9_gram1_run : box5125_9_gram0_left.bind (run row5125Orientation.signs 19 0x421093212130321032612130321032612130321032612130321064b964a9a695326121303210) = box5125_9_gram1_run16 :=
  run_from_eq row5125Orientation.signs 8 11 0x421093212130321032612130321032612130321032612130321064b964a9a695326121303210 box5125_9_gram1_run0_eq (run_from_eq row5125Orientation.signs 8 3 0x42109321213032103261213032103261213032103261 box5125_9_gram1_run8_eq (box5125_9_gram1_run16_eq))

private def box5125_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram1_run16 0 0 10 11 (94791783171388) false).map Grid.toRows)
private def box5125_9_gram1_left : Option (Grid 12) := box5125_9_gram1_leftRows.map Grid.ofRows
private theorem box5125_9_gram1_left_eq : splitChild? row5125Orientation.signs box5125_9_gram1_run16 0 0 10 11 (94791783171388) false = box5125_9_gram1_left := by decide +kernel

private def box5125_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram1_run16 0 0 10 11 (94791783171388) true).map Grid.toRows)
private def box5125_9_gram1_right : Option (Grid 12) := box5125_9_gram1_rightRows.map Grid.ofRows
private theorem box5125_9_gram1_right_eq : splitChild? row5125Orientation.signs box5125_9_gram1_run16 0 0 10 11 (94791783171388) true = box5125_9_gram1_right := by decide +kernel

private def box5125_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram1_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9))).map Grid.toRows)
private def box5125_9_gram2_run0 : Option (Grid 12) := box5125_9_gram2_run0Rows.map Grid.ofRows
private theorem box5125_9_gram2_run0_eq : (box5125_9_gram1_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9)) = box5125_9_gram2_run0 := by decide +kernel

private theorem box5125_9_gram2_run : box5125_9_gram1_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9) = box5125_9_gram2_run0 :=
  box5125_9_gram2_run0_eq

private def box5125_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram2_run0 0 0 6 9 (-161441033371360) false).map Grid.toRows)
private def box5125_9_gram2_left : Option (Grid 12) := box5125_9_gram2_leftRows.map Grid.ofRows
private theorem box5125_9_gram2_left_eq : splitChild? row5125Orientation.signs box5125_9_gram2_run0 0 0 6 9 (-161441033371360) false = box5125_9_gram2_left := by decide +kernel

private def box5125_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram2_run0 0 0 6 9 (-161441033371360) true).map Grid.toRows)
private def box5125_9_gram2_right : Option (Grid 12) := box5125_9_gram2_rightRows.map Grid.ofRows
private theorem box5125_9_gram2_right_eq : splitChild? row5125Orientation.signs box5125_9_gram2_run0 0 0 6 9 (-161441033371360) true = box5125_9_gram2_right := by decide +kernel

private def box5125_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram2_left.bind (run row5125Orientation.signs 8 0x9372926132419321213093bab397a3973297b3964296936591629261))).map Grid.toRows)
private def box5125_9_gram3_run0 : Option (Grid 12) := box5125_9_gram3_run0Rows.map Grid.ofRows
private theorem box5125_9_gram3_run0_eq : (box5125_9_gram2_left.bind (run row5125Orientation.signs 8 0x9372926132419321213093bab397a3973297b3964296936591629261)) = box5125_9_gram3_run0 := by decide +kernel

private def box5125_9_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram3_run0.bind (run row5125Orientation.signs 6 0x9372926132419321213093ba))).map Grid.toRows)
private def box5125_9_gram3_run8 : Option (Grid 12) := box5125_9_gram3_run8Rows.map Grid.ofRows
private theorem box5125_9_gram3_run8_eq : (box5125_9_gram3_run0.bind (run row5125Orientation.signs 6 0x9372926132419321213093ba)) = box5125_9_gram3_run8 := by decide +kernel

private theorem box5125_9_gram3_run : box5125_9_gram2_left.bind (run row5125Orientation.signs 14 0x9372926132419321213093bab397a3973297b3964296936591629261) = box5125_9_gram3_run8 :=
  run_from_eq row5125Orientation.signs 8 6 0x9372926132419321213093bab397a3973297b3964296936591629261 box5125_9_gram3_run0_eq (box5125_9_gram3_run8_eq)

def box5125_9_gram3 : Tree 12 := .close 14 0x9372926132419321213093bab397a3973297b3964296936591629261
private theorem box5125_9_gram3_checked : box5125_9_gram3.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box5125_9_gram3_run (by decide +kernel)

private def box5125_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram2_right.bind (run row5125Orientation.signs 7 0x76a5659776a5659776a5659776b9))).map Grid.toRows)
private def box5125_9_gram4_run0 : Option (Grid 12) := box5125_9_gram4_run0Rows.map Grid.ofRows
private theorem box5125_9_gram4_run0_eq : (box5125_9_gram2_right.bind (run row5125Orientation.signs 7 0x76a5659776a5659776a5659776b9)) = box5125_9_gram4_run0 := by decide +kernel

private theorem box5125_9_gram4_run : box5125_9_gram2_right.bind (run row5125Orientation.signs 7 0x76a5659776a5659776a5659776b9) = box5125_9_gram4_run0 :=
  box5125_9_gram4_run0_eq

private def box5125_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram4_run0 0 0 10 11 (59054595016651) false).map Grid.toRows)
private def box5125_9_gram4_left : Option (Grid 12) := box5125_9_gram4_leftRows.map Grid.ofRows
private theorem box5125_9_gram4_left_eq : splitChild? row5125Orientation.signs box5125_9_gram4_run0 0 0 10 11 (59054595016651) false = box5125_9_gram4_left := by decide +kernel

private def box5125_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram4_run0 0 0 10 11 (59054595016651) true).map Grid.toRows)
private def box5125_9_gram4_right : Option (Grid 12) := box5125_9_gram4_rightRows.map Grid.ofRows
private theorem box5125_9_gram4_right_eq : splitChild? row5125Orientation.signs box5125_9_gram4_run0 0 0 10 11 (59054595016651) true = box5125_9_gram4_right := by decide +kernel

private def box5125_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram4_left.bind (run row5125Orientation.signs 2 0x76b9b7a9))).map Grid.toRows)
private def box5125_9_gram5_run0 : Option (Grid 12) := box5125_9_gram5_run0Rows.map Grid.ofRows
private theorem box5125_9_gram5_run0_eq : (box5125_9_gram4_left.bind (run row5125Orientation.signs 2 0x76b9b7a9)) = box5125_9_gram5_run0 := by decide +kernel

private theorem box5125_9_gram5_run : box5125_9_gram4_left.bind (run row5125Orientation.signs 2 0x76b9b7a9) = box5125_9_gram5_run0 :=
  box5125_9_gram5_run0_eq

def box5125_9_gram5 : Tree 12 := .close 2 0x76b9b7a9
private theorem box5125_9_gram5_checked : box5125_9_gram5.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box5125_9_gram5_run (by decide +kernel)

private def box5125_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram4_right.bind (run row5125Orientation.signs 8 0x40a6a486a076a0b560b576a5b065b074b063706350634072a0625062603232414031432186baa6b943b9a4b893b765974296b37696a576a5a675b36565737063607276b964b9b7a9b5a9b4a9))).map Grid.toRows)
private def box5125_9_gram6_run0 : Option (Grid 12) := box5125_9_gram6_run0Rows.map Grid.ofRows
private theorem box5125_9_gram6_run0_eq : (box5125_9_gram4_right.bind (run row5125Orientation.signs 8 0x40a6a486a076a0b560b576a5b065b074b063706350634072a0625062603232414031432186baa6b943b9a4b893b765974296b37696a576a5a675b36565737063607276b964b9b7a9b5a9b4a9)) = box5125_9_gram6_run0 := by decide +kernel

private def box5125_9_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram6_run0.bind (run row5125Orientation.signs 8 0x40a6a486a076a0b560b576a5b065b074b063706350634072a0625062603232414031432186baa6b943b9a4b893b765974296b37696a576a5a675b365))).map Grid.toRows)
private def box5125_9_gram6_run8 : Option (Grid 12) := box5125_9_gram6_run8Rows.map Grid.ofRows
private theorem box5125_9_gram6_run8_eq : (box5125_9_gram6_run0.bind (run row5125Orientation.signs 8 0x40a6a486a076a0b560b576a5b065b074b063706350634072a0625062603232414031432186baa6b943b9a4b893b765974296b37696a576a5a675b365)) = box5125_9_gram6_run8 := by decide +kernel

private def box5125_9_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram6_run8.bind (run row5125Orientation.signs 8 0x40a6a486a076a0b560b576a5b065b074b063706350634072a0625062603232414031432186baa6b943b9a4b8))).map Grid.toRows)
private def box5125_9_gram6_run16 : Option (Grid 12) := box5125_9_gram6_run16Rows.map Grid.ofRows
private theorem box5125_9_gram6_run16_eq : (box5125_9_gram6_run8.bind (run row5125Orientation.signs 8 0x40a6a486a076a0b560b576a5b065b074b063706350634072a0625062603232414031432186baa6b943b9a4b8)) = box5125_9_gram6_run16 := by decide +kernel

private def box5125_9_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram6_run16.bind (run row5125Orientation.signs 8 0x40a6a486a076a0b560b576a5b065b074b063706350634072a0625062))).map Grid.toRows)
private def box5125_9_gram6_run24 : Option (Grid 12) := box5125_9_gram6_run24Rows.map Grid.ofRows
private theorem box5125_9_gram6_run24_eq : (box5125_9_gram6_run16.bind (run row5125Orientation.signs 8 0x40a6a486a076a0b560b576a5b065b074b063706350634072a0625062)) = box5125_9_gram6_run24 := by decide +kernel

private def box5125_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram6_run24.bind (run row5125Orientation.signs 6 0x40a6a486a076a0b560b576a5))).map Grid.toRows)
private def box5125_9_gram6_run32 : Option (Grid 12) := box5125_9_gram6_run32Rows.map Grid.ofRows
private theorem box5125_9_gram6_run32_eq : (box5125_9_gram6_run24.bind (run row5125Orientation.signs 6 0x40a6a486a076a0b560b576a5)) = box5125_9_gram6_run32 := by decide +kernel

private theorem box5125_9_gram6_run : box5125_9_gram4_right.bind (run row5125Orientation.signs 38 0x40a6a486a076a0b560b576a5b065b074b063706350634072a0625062603232414031432186baa6b943b9a4b893b765974296b37696a576a5a675b36565737063607276b964b9b7a9b5a9b4a9) = box5125_9_gram6_run32 :=
  run_from_eq row5125Orientation.signs 8 30 0x40a6a486a076a0b560b576a5b065b074b063706350634072a0625062603232414031432186baa6b943b9a4b893b765974296b37696a576a5a675b36565737063607276b964b9b7a9b5a9b4a9 box5125_9_gram6_run0_eq (run_from_eq row5125Orientation.signs 8 22 0x40a6a486a076a0b560b576a5b065b074b063706350634072a0625062603232414031432186baa6b943b9a4b893b765974296b37696a576a5a675b365 box5125_9_gram6_run8_eq (run_from_eq row5125Orientation.signs 8 14 0x40a6a486a076a0b560b576a5b065b074b063706350634072a0625062603232414031432186baa6b943b9a4b8 box5125_9_gram6_run16_eq (run_from_eq row5125Orientation.signs 8 6 0x40a6a486a076a0b560b576a5b065b074b063706350634072a0625062 box5125_9_gram6_run24_eq (box5125_9_gram6_run32_eq))))

def box5125_9_gram6 : Tree 12 := .close 38 0x40a6a486a076a0b560b576a5b065b074b063706350634072a0625062603232414031432186baa6b943b9a4b893b765974296b37696a576a5a675b36565737063607276b964b9b7a9b5a9b4a9
private theorem box5125_9_gram6_checked : box5125_9_gram6.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box5125_9_gram6_run (by decide +kernel)

def box5125_9_gram4 : Tree 12 := .split 7 0x76a5659776a5659776a5659776b9 10 11 (59054595016651) box5125_9_gram5 box5125_9_gram6
private theorem box5125_9_gram4_checked : box5125_9_gram4.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box5125_9_gram4_run box5125_9_gram4_left_eq box5125_9_gram4_right_eq box5125_9_gram5_checked box5125_9_gram6_checked

def box5125_9_gram2 : Tree 12 := .split 2 0xb7a5b5a9 6 9 (-161441033371360) box5125_9_gram3 box5125_9_gram4
private theorem box5125_9_gram2_checked : box5125_9_gram2.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box5125_9_gram2_run box5125_9_gram2_left_eq box5125_9_gram2_right_eq box5125_9_gram3_checked box5125_9_gram4_checked

private def box5125_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram1_right.bind (run row5125Orientation.signs 8 0x217471323241429574a954a9a4b854b7ba75b7a9b4a9))).map Grid.toRows)
private def box5125_9_gram7_run0 : Option (Grid 12) := box5125_9_gram7_run0Rows.map Grid.ofRows
private theorem box5125_9_gram7_run0_eq : (box5125_9_gram1_right.bind (run row5125Orientation.signs 8 0x217471323241429574a954a9a4b854b7ba75b7a9b4a9)) = box5125_9_gram7_run0 := by decide +kernel

private def box5125_9_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram7_run0.bind (run row5125Orientation.signs 3 0x217471323241))).map Grid.toRows)
private def box5125_9_gram7_run8 : Option (Grid 12) := box5125_9_gram7_run8Rows.map Grid.ofRows
private theorem box5125_9_gram7_run8_eq : (box5125_9_gram7_run0.bind (run row5125Orientation.signs 3 0x217471323241)) = box5125_9_gram7_run8 := by decide +kernel

private theorem box5125_9_gram7_run : box5125_9_gram1_right.bind (run row5125Orientation.signs 11 0x217471323241429574a954a9a4b854b7ba75b7a9b4a9) = box5125_9_gram7_run8 :=
  run_from_eq row5125Orientation.signs 8 3 0x217471323241429574a954a9a4b854b7ba75b7a9b4a9 box5125_9_gram7_run0_eq (box5125_9_gram7_run8_eq)

def box5125_9_gram7 : Tree 12 := .close 11 0x217471323241429574a954a9a4b854b7ba75b7a9b4a9
private theorem box5125_9_gram7_checked : box5125_9_gram7.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box5125_9_gram7_run (by decide +kernel)

def box5125_9_gram1 : Tree 12 := .split 19 0x421093212130321032612130321032612130321032612130321064b964a9a695326121303210 10 11 (94791783171388) box5125_9_gram2 box5125_9_gram7
private theorem box5125_9_gram1_checked : box5125_9_gram1.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box5125_9_gram1_run box5125_9_gram1_left_eq box5125_9_gram1_right_eq box5125_9_gram2_checked box5125_9_gram7_checked

private def box5125_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram0_right.bind (run row5125Orientation.signs 8 0x6032762121304210321032612130321032612130321032612130326121303210))).map Grid.toRows)
private def box5125_9_gram8_run0 : Option (Grid 12) := box5125_9_gram8_run0Rows.map Grid.ofRows
private theorem box5125_9_gram8_run0_eq : (box5125_9_gram0_right.bind (run row5125Orientation.signs 8 0x6032762121304210321032612130321032612130321032612130326121303210)) = box5125_9_gram8_run0 := by decide +kernel

private def box5125_9_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram8_run0.bind (run row5125Orientation.signs 8 0x60327621213042103210326121303210))).map Grid.toRows)
private def box5125_9_gram8_run8 : Option (Grid 12) := box5125_9_gram8_run8Rows.map Grid.ofRows
private theorem box5125_9_gram8_run8_eq : (box5125_9_gram8_run0.bind (run row5125Orientation.signs 8 0x60327621213042103210326121303210)) = box5125_9_gram8_run8 := by decide +kernel

private theorem box5125_9_gram8_run : box5125_9_gram0_right.bind (run row5125Orientation.signs 16 0x6032762121304210321032612130321032612130321032612130326121303210) = box5125_9_gram8_run8 :=
  run_from_eq row5125Orientation.signs 8 8 0x6032762121304210321032612130321032612130321032612130326121303210 box5125_9_gram8_run0_eq (box5125_9_gram8_run8_eq)

private def box5125_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram8_run8 0 0 10 11 (94791783171388) false).map Grid.toRows)
private def box5125_9_gram8_left : Option (Grid 12) := box5125_9_gram8_leftRows.map Grid.ofRows
private theorem box5125_9_gram8_left_eq : splitChild? row5125Orientation.signs box5125_9_gram8_run8 0 0 10 11 (94791783171388) false = box5125_9_gram8_left := by decide +kernel

private def box5125_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram8_run8 0 0 10 11 (94791783171388) true).map Grid.toRows)
private def box5125_9_gram8_right : Option (Grid 12) := box5125_9_gram8_rightRows.map Grid.ofRows
private theorem box5125_9_gram8_right_eq : splitChild? row5125Orientation.signs box5125_9_gram8_run8 0 0 10 11 (94791783171388) true = box5125_9_gram8_right := by decide +kernel

private def box5125_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5))).map Grid.toRows)
private def box5125_9_gram9_run0 : Option (Grid 12) := box5125_9_gram9_run0Rows.map Grid.ofRows
private theorem box5125_9_gram9_run0_eq : (box5125_9_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5)) = box5125_9_gram9_run0 := by decide +kernel

private theorem box5125_9_gram9_run : box5125_9_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5) = box5125_9_gram9_run0 :=
  box5125_9_gram9_run0_eq

private def box5125_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram9_run0 0 0 6 9 (-69358615698396) false).map Grid.toRows)
private def box5125_9_gram9_left : Option (Grid 12) := box5125_9_gram9_leftRows.map Grid.ofRows
private theorem box5125_9_gram9_left_eq : splitChild? row5125Orientation.signs box5125_9_gram9_run0 0 0 6 9 (-69358615698396) false = box5125_9_gram9_left := by decide +kernel

private def box5125_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram9_run0 0 0 6 9 (-69358615698396) true).map Grid.toRows)
private def box5125_9_gram9_right : Option (Grid 12) := box5125_9_gram9_rightRows.map Grid.ofRows
private theorem box5125_9_gram9_right_eq : splitChild? row5125Orientation.signs box5125_9_gram9_run0 0 0 6 9 (-69358615698396) true = box5125_9_gram9_right := by decide +kernel

private def box5125_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram9_left.bind (run row5125Orientation.signs 2 0xa697a695))).map Grid.toRows)
private def box5125_9_gram10_run0 : Option (Grid 12) := box5125_9_gram10_run0Rows.map Grid.ofRows
private theorem box5125_9_gram10_run0_eq : (box5125_9_gram9_left.bind (run row5125Orientation.signs 2 0xa697a695)) = box5125_9_gram10_run0 := by decide +kernel

private theorem box5125_9_gram10_run : box5125_9_gram9_left.bind (run row5125Orientation.signs 2 0xa697a695) = box5125_9_gram10_run0 :=
  box5125_9_gram10_run0_eq

private def box5125_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram10_run0 0 0 10 11 (59054595016651) false).map Grid.toRows)
private def box5125_9_gram10_left : Option (Grid 12) := box5125_9_gram10_leftRows.map Grid.ofRows
private theorem box5125_9_gram10_left_eq : splitChild? row5125Orientation.signs box5125_9_gram10_run0 0 0 10 11 (59054595016651) false = box5125_9_gram10_left := by decide +kernel

private def box5125_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram10_run0 0 0 10 11 (59054595016651) true).map Grid.toRows)
private def box5125_9_gram10_right : Option (Grid 12) := box5125_9_gram10_rightRows.map Grid.ofRows
private theorem box5125_9_gram10_right_eq : splitChild? row5125Orientation.signs box5125_9_gram10_run0 0 0 10 11 (59054595016651) true = box5125_9_gram10_right := by decide +kernel

private def box5125_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram10_left.bind (run row5125Orientation.signs 8 0xa064a043a6b1a461a641a431a031403143b993a7a487a1b6b1a6a396b365b165b194519491747164647374b964b965a9b1a993a7b48791a6a396a1969376917487ba96baa6b976b974b9b7a9b5a9b487b7a5))).map Grid.toRows)
private def box5125_9_gram11_run0 : Option (Grid 12) := box5125_9_gram11_run0Rows.map Grid.ofRows
private theorem box5125_9_gram11_run0_eq : (box5125_9_gram10_left.bind (run row5125Orientation.signs 8 0xa064a043a6b1a461a641a431a031403143b993a7a487a1b6b1a6a396b365b165b194519491747164647374b964b965a9b1a993a7b48791a6a396a1969376917487ba96baa6b976b974b9b7a9b5a9b487b7a5)) = box5125_9_gram11_run0 := by decide +kernel

private def box5125_9_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram11_run0.bind (run row5125Orientation.signs 8 0xa064a043a6b1a461a641a431a031403143b993a7a487a1b6b1a6a396b365b165b194519491747164647374b964b965a9b1a993a7b48791a6a396a1969376917487ba))).map Grid.toRows)
private def box5125_9_gram11_run8 : Option (Grid 12) := box5125_9_gram11_run8Rows.map Grid.ofRows
private theorem box5125_9_gram11_run8_eq : (box5125_9_gram11_run0.bind (run row5125Orientation.signs 8 0xa064a043a6b1a461a641a431a031403143b993a7a487a1b6b1a6a396b365b165b194519491747164647374b964b965a9b1a993a7b48791a6a396a1969376917487ba)) = box5125_9_gram11_run8 := by decide +kernel

private def box5125_9_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram11_run8.bind (run row5125Orientation.signs 8 0xa064a043a6b1a461a641a431a031403143b993a7a487a1b6b1a6a396b365b165b194519491747164647374b964b965a9b1a9))).map Grid.toRows)
private def box5125_9_gram11_run16 : Option (Grid 12) := box5125_9_gram11_run16Rows.map Grid.ofRows
private theorem box5125_9_gram11_run16_eq : (box5125_9_gram11_run8.bind (run row5125Orientation.signs 8 0xa064a043a6b1a461a641a431a031403143b993a7a487a1b6b1a6a396b365b165b194519491747164647374b964b965a9b1a9)) = box5125_9_gram11_run16 := by decide +kernel

private def box5125_9_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram11_run16.bind (run row5125Orientation.signs 8 0xa064a043a6b1a461a641a431a031403143b993a7a487a1b6b1a6a396b365b165b194))).map Grid.toRows)
private def box5125_9_gram11_run24 : Option (Grid 12) := box5125_9_gram11_run24Rows.map Grid.ofRows
private theorem box5125_9_gram11_run24_eq : (box5125_9_gram11_run16.bind (run row5125Orientation.signs 8 0xa064a043a6b1a461a641a431a031403143b993a7a487a1b6b1a6a396b365b165b194)) = box5125_9_gram11_run24 := by decide +kernel

private def box5125_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram11_run24.bind (run row5125Orientation.signs 8 0xa064a043a6b1a461a641a431a031403143b9))).map Grid.toRows)
private def box5125_9_gram11_run32 : Option (Grid 12) := box5125_9_gram11_run32Rows.map Grid.ofRows
private theorem box5125_9_gram11_run32_eq : (box5125_9_gram11_run24.bind (run row5125Orientation.signs 8 0xa064a043a6b1a461a641a431a031403143b9)) = box5125_9_gram11_run32 := by decide +kernel

private def box5125_9_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram11_run32.bind (run row5125Orientation.signs 1 0xa064))).map Grid.toRows)
private def box5125_9_gram11_run40 : Option (Grid 12) := box5125_9_gram11_run40Rows.map Grid.ofRows
private theorem box5125_9_gram11_run40_eq : (box5125_9_gram11_run32.bind (run row5125Orientation.signs 1 0xa064)) = box5125_9_gram11_run40 := by decide +kernel

private theorem box5125_9_gram11_run : box5125_9_gram10_left.bind (run row5125Orientation.signs 41 0xa064a043a6b1a461a641a431a031403143b993a7a487a1b6b1a6a396b365b165b194519491747164647374b964b965a9b1a993a7b48791a6a396a1969376917487ba96baa6b976b974b9b7a9b5a9b487b7a5) = box5125_9_gram11_run40 :=
  run_from_eq row5125Orientation.signs 8 33 0xa064a043a6b1a461a641a431a031403143b993a7a487a1b6b1a6a396b365b165b194519491747164647374b964b965a9b1a993a7b48791a6a396a1969376917487ba96baa6b976b974b9b7a9b5a9b487b7a5 box5125_9_gram11_run0_eq (run_from_eq row5125Orientation.signs 8 25 0xa064a043a6b1a461a641a431a031403143b993a7a487a1b6b1a6a396b365b165b194519491747164647374b964b965a9b1a993a7b48791a6a396a1969376917487ba box5125_9_gram11_run8_eq (run_from_eq row5125Orientation.signs 8 17 0xa064a043a6b1a461a641a431a031403143b993a7a487a1b6b1a6a396b365b165b194519491747164647374b964b965a9b1a9 box5125_9_gram11_run16_eq (run_from_eq row5125Orientation.signs 8 9 0xa064a043a6b1a461a641a431a031403143b993a7a487a1b6b1a6a396b365b165b194 box5125_9_gram11_run24_eq (run_from_eq row5125Orientation.signs 8 1 0xa064a043a6b1a461a641a431a031403143b9 box5125_9_gram11_run32_eq (box5125_9_gram11_run40_eq)))))

def box5125_9_gram11 : Tree 12 := .close 41 0xa064a043a6b1a461a641a431a031403143b993a7a487a1b6b1a6a396b365b165b194519491747164647374b964b965a9b1a993a7b48791a6a396a1969376917487ba96baa6b976b974b9b7a9b5a9b487b7a5
private theorem box5125_9_gram11_checked : box5125_9_gram11.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box5125_9_gram11_run (by decide +kernel)

private def box5125_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram10_right.bind (run row5125Orientation.signs 5 0x85baa6b9b7a9b5a9b4a9))).map Grid.toRows)
private def box5125_9_gram12_run0 : Option (Grid 12) := box5125_9_gram12_run0Rows.map Grid.ofRows
private theorem box5125_9_gram12_run0_eq : (box5125_9_gram10_right.bind (run row5125Orientation.signs 5 0x85baa6b9b7a9b5a9b4a9)) = box5125_9_gram12_run0 := by decide +kernel

private theorem box5125_9_gram12_run : box5125_9_gram10_right.bind (run row5125Orientation.signs 5 0x85baa6b9b7a9b5a9b4a9) = box5125_9_gram12_run0 :=
  box5125_9_gram12_run0_eq

private def box5125_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram12_run0 0 0 6 9 (-92379220116637) false).map Grid.toRows)
private def box5125_9_gram12_left : Option (Grid 12) := box5125_9_gram12_leftRows.map Grid.ofRows
private theorem box5125_9_gram12_left_eq : splitChild? row5125Orientation.signs box5125_9_gram12_run0 0 0 6 9 (-92379220116637) false = box5125_9_gram12_left := by decide +kernel

private def box5125_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram12_run0 0 0 6 9 (-92379220116637) true).map Grid.toRows)
private def box5125_9_gram12_right : Option (Grid 12) := box5125_9_gram12_rightRows.map Grid.ofRows
private theorem box5125_9_gram12_right_eq : splitChild? row5125Orientation.signs box5125_9_gram12_run0 0 0 6 9 (-92379220116637) true = box5125_9_gram12_right := by decide +kernel

private def box5125_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram12_left.bind (run row5125Orientation.signs 8 0x91b6b165b194b184918498a686b58165519465a991a6549686baa6b964b965a9a695))).map Grid.toRows)
private def box5125_9_gram13_run0 : Option (Grid 12) := box5125_9_gram13_run0Rows.map Grid.ofRows
private theorem box5125_9_gram13_run0_eq : (box5125_9_gram12_left.bind (run row5125Orientation.signs 8 0x91b6b165b194b184918498a686b58165519465a991a6549686baa6b964b965a9a695)) = box5125_9_gram13_run0 := by decide +kernel

private def box5125_9_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram13_run0.bind (run row5125Orientation.signs 8 0x91b6b165b194b184918498a686b581655194))).map Grid.toRows)
private def box5125_9_gram13_run8 : Option (Grid 12) := box5125_9_gram13_run8Rows.map Grid.ofRows
private theorem box5125_9_gram13_run8_eq : (box5125_9_gram13_run0.bind (run row5125Orientation.signs 8 0x91b6b165b194b184918498a686b581655194)) = box5125_9_gram13_run8 := by decide +kernel

private def box5125_9_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram13_run8.bind (run row5125Orientation.signs 1 0x91b6))).map Grid.toRows)
private def box5125_9_gram13_run16 : Option (Grid 12) := box5125_9_gram13_run16Rows.map Grid.ofRows
private theorem box5125_9_gram13_run16_eq : (box5125_9_gram13_run8.bind (run row5125Orientation.signs 1 0x91b6)) = box5125_9_gram13_run16 := by decide +kernel

private theorem box5125_9_gram13_run : box5125_9_gram12_left.bind (run row5125Orientation.signs 17 0x91b6b165b194b184918498a686b58165519465a991a6549686baa6b964b965a9a695) = box5125_9_gram13_run16 :=
  run_from_eq row5125Orientation.signs 8 9 0x91b6b165b194b184918498a686b58165519465a991a6549686baa6b964b965a9a695 box5125_9_gram13_run0_eq (run_from_eq row5125Orientation.signs 8 1 0x91b6b165b194b184918498a686b581655194 box5125_9_gram13_run8_eq (box5125_9_gram13_run16_eq))

def box5125_9_gram13 : Tree 12 := .close 17 0x91b6b165b194b184918498a686b58165519465a991a6549686baa6b964b965a9a695
private theorem box5125_9_gram13_checked : box5125_9_gram13.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box5125_9_gram13_run (by decide +kernel)

private def box5125_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram12_right.bind (run row5125Orientation.signs 4 0x93b7b39665a993b7))).map Grid.toRows)
private def box5125_9_gram14_run0 : Option (Grid 12) := box5125_9_gram14_run0Rows.map Grid.ofRows
private theorem box5125_9_gram14_run0_eq : (box5125_9_gram12_right.bind (run row5125Orientation.signs 4 0x93b7b39665a993b7)) = box5125_9_gram14_run0 := by decide +kernel

private theorem box5125_9_gram14_run : box5125_9_gram12_right.bind (run row5125Orientation.signs 4 0x93b7b39665a993b7) = box5125_9_gram14_run0 :=
  box5125_9_gram14_run0_eq

private def box5125_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram14_run0 0 0 10 11 (76923189094019) false).map Grid.toRows)
private def box5125_9_gram14_left : Option (Grid 12) := box5125_9_gram14_leftRows.map Grid.ofRows
private theorem box5125_9_gram14_left_eq : splitChild? row5125Orientation.signs box5125_9_gram14_run0 0 0 10 11 (76923189094019) false = box5125_9_gram14_left := by decide +kernel

private def box5125_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram14_run0 0 0 10 11 (76923189094019) true).map Grid.toRows)
private def box5125_9_gram14_right : Option (Grid 12) := box5125_9_gram14_rightRows.map Grid.ofRows
private theorem box5125_9_gram14_right_eq : splitChild? row5125Orientation.signs box5125_9_gram14_run0 0 0 10 11 (76923189094019) true = box5125_9_gram14_right := by decide +kernel

private def box5125_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram14_left.bind (run row5125Orientation.signs 8 0x81658194519498ba65a991a6987587ba86ba85baa6b9))).map Grid.toRows)
private def box5125_9_gram15_run0 : Option (Grid 12) := box5125_9_gram15_run0Rows.map Grid.ofRows
private theorem box5125_9_gram15_run0_eq : (box5125_9_gram14_left.bind (run row5125Orientation.signs 8 0x81658194519498ba65a991a6987587ba86ba85baa6b9)) = box5125_9_gram15_run0 := by decide +kernel

private def box5125_9_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram15_run0.bind (run row5125Orientation.signs 3 0x816581945194))).map Grid.toRows)
private def box5125_9_gram15_run8 : Option (Grid 12) := box5125_9_gram15_run8Rows.map Grid.ofRows
private theorem box5125_9_gram15_run8_eq : (box5125_9_gram15_run0.bind (run row5125Orientation.signs 3 0x816581945194)) = box5125_9_gram15_run8 := by decide +kernel

private theorem box5125_9_gram15_run : box5125_9_gram14_left.bind (run row5125Orientation.signs 11 0x81658194519498ba65a991a6987587ba86ba85baa6b9) = box5125_9_gram15_run8 :=
  run_from_eq row5125Orientation.signs 8 3 0x81658194519498ba65a991a6987587ba86ba85baa6b9 box5125_9_gram15_run0_eq (box5125_9_gram15_run8_eq)

def box5125_9_gram15 : Tree 12 := .close 11 0x81658194519498ba65a991a6987587ba86ba85baa6b9
private theorem box5125_9_gram15_checked : box5125_9_gram15.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box5125_9_gram15_run (by decide +kernel)

private def box5125_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram14_right.bind (run row5125Orientation.signs 8 0x70b6b076b08560858065b09480945094906340638062506243718271436198ba64b965a9b4a954a9a4b854b893b782b59875b265816551947163b06387ba86ba85baa6b976b954b9b7a9b5a9b4a9a4b8b396))).map Grid.toRows)
private def box5125_9_gram16_run0 : Option (Grid 12) := box5125_9_gram16_run0Rows.map Grid.ofRows
private theorem box5125_9_gram16_run0_eq : (box5125_9_gram14_right.bind (run row5125Orientation.signs 8 0x70b6b076b08560858065b09480945094906340638062506243718271436198ba64b965a9b4a954a9a4b854b893b782b59875b265816551947163b06387ba86ba85baa6b976b954b9b7a9b5a9b4a9a4b8b396)) = box5125_9_gram16_run0 := by decide +kernel

private def box5125_9_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram16_run0.bind (run row5125Orientation.signs 8 0x70b6b076b08560858065b09480945094906340638062506243718271436198ba64b965a9b4a954a9a4b854b893b782b59875b265816551947163b06387ba86ba85ba))).map Grid.toRows)
private def box5125_9_gram16_run8 : Option (Grid 12) := box5125_9_gram16_run8Rows.map Grid.ofRows
private theorem box5125_9_gram16_run8_eq : (box5125_9_gram16_run0.bind (run row5125Orientation.signs 8 0x70b6b076b08560858065b09480945094906340638062506243718271436198ba64b965a9b4a954a9a4b854b893b782b59875b265816551947163b06387ba86ba85ba)) = box5125_9_gram16_run8 := by decide +kernel

private def box5125_9_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram16_run8.bind (run row5125Orientation.signs 8 0x70b6b076b08560858065b09480945094906340638062506243718271436198ba64b965a9b4a954a9a4b854b893b782b59875))).map Grid.toRows)
private def box5125_9_gram16_run16 : Option (Grid 12) := box5125_9_gram16_run16Rows.map Grid.ofRows
private theorem box5125_9_gram16_run16_eq : (box5125_9_gram16_run8.bind (run row5125Orientation.signs 8 0x70b6b076b08560858065b09480945094906340638062506243718271436198ba64b965a9b4a954a9a4b854b893b782b59875)) = box5125_9_gram16_run16 := by decide +kernel

private def box5125_9_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram16_run16.bind (run row5125Orientation.signs 8 0x70b6b076b08560858065b09480945094906340638062506243718271436198ba64b9))).map Grid.toRows)
private def box5125_9_gram16_run24 : Option (Grid 12) := box5125_9_gram16_run24Rows.map Grid.ofRows
private theorem box5125_9_gram16_run24_eq : (box5125_9_gram16_run16.bind (run row5125Orientation.signs 8 0x70b6b076b08560858065b09480945094906340638062506243718271436198ba64b9)) = box5125_9_gram16_run24 := by decide +kernel

private def box5125_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram16_run24.bind (run row5125Orientation.signs 8 0x70b6b076b08560858065b094809450949063))).map Grid.toRows)
private def box5125_9_gram16_run32 : Option (Grid 12) := box5125_9_gram16_run32Rows.map Grid.ofRows
private theorem box5125_9_gram16_run32_eq : (box5125_9_gram16_run24.bind (run row5125Orientation.signs 8 0x70b6b076b08560858065b094809450949063)) = box5125_9_gram16_run32 := by decide +kernel

private def box5125_9_gram16_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram16_run32.bind (run row5125Orientation.signs 1 0x70b6))).map Grid.toRows)
private def box5125_9_gram16_run40 : Option (Grid 12) := box5125_9_gram16_run40Rows.map Grid.ofRows
private theorem box5125_9_gram16_run40_eq : (box5125_9_gram16_run32.bind (run row5125Orientation.signs 1 0x70b6)) = box5125_9_gram16_run40 := by decide +kernel

private theorem box5125_9_gram16_run : box5125_9_gram14_right.bind (run row5125Orientation.signs 41 0x70b6b076b08560858065b09480945094906340638062506243718271436198ba64b965a9b4a954a9a4b854b893b782b59875b265816551947163b06387ba86ba85baa6b976b954b9b7a9b5a9b4a9a4b8b396) = box5125_9_gram16_run40 :=
  run_from_eq row5125Orientation.signs 8 33 0x70b6b076b08560858065b09480945094906340638062506243718271436198ba64b965a9b4a954a9a4b854b893b782b59875b265816551947163b06387ba86ba85baa6b976b954b9b7a9b5a9b4a9a4b8b396 box5125_9_gram16_run0_eq (run_from_eq row5125Orientation.signs 8 25 0x70b6b076b08560858065b09480945094906340638062506243718271436198ba64b965a9b4a954a9a4b854b893b782b59875b265816551947163b06387ba86ba85ba box5125_9_gram16_run8_eq (run_from_eq row5125Orientation.signs 8 17 0x70b6b076b08560858065b09480945094906340638062506243718271436198ba64b965a9b4a954a9a4b854b893b782b59875 box5125_9_gram16_run16_eq (run_from_eq row5125Orientation.signs 8 9 0x70b6b076b08560858065b09480945094906340638062506243718271436198ba64b9 box5125_9_gram16_run24_eq (run_from_eq row5125Orientation.signs 8 1 0x70b6b076b08560858065b094809450949063 box5125_9_gram16_run32_eq (box5125_9_gram16_run40_eq)))))

def box5125_9_gram16 : Tree 12 := .close 41 0x70b6b076b08560858065b09480945094906340638062506243718271436198ba64b965a9b4a954a9a4b854b893b782b59875b265816551947163b06387ba86ba85baa6b976b954b9b7a9b5a9b4a9a4b8b396
private theorem box5125_9_gram16_checked : box5125_9_gram16.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box5125_9_gram16_run (by decide +kernel)

def box5125_9_gram14 : Tree 12 := .split 4 0x93b7b39665a993b7 10 11 (76923189094019) box5125_9_gram15 box5125_9_gram16
private theorem box5125_9_gram14_checked : box5125_9_gram14.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box5125_9_gram14_run box5125_9_gram14_left_eq box5125_9_gram14_right_eq box5125_9_gram15_checked box5125_9_gram16_checked

def box5125_9_gram12 : Tree 12 := .split 5 0x85baa6b9b7a9b5a9b4a9 6 9 (-92379220116637) box5125_9_gram13 box5125_9_gram14
private theorem box5125_9_gram12_checked : box5125_9_gram12.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box5125_9_gram12_run box5125_9_gram12_left_eq box5125_9_gram12_right_eq box5125_9_gram13_checked box5125_9_gram14_checked

def box5125_9_gram10 : Tree 12 := .split 2 0xa697a695 10 11 (59054595016651) box5125_9_gram11 box5125_9_gram12
private theorem box5125_9_gram10_checked : box5125_9_gram10.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box5125_9_gram10_run box5125_9_gram10_left_eq box5125_9_gram10_right_eq box5125_9_gram11_checked box5125_9_gram12_checked

private def box5125_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram9_right.bind (run row5125Orientation.signs 5 0xa196a6b9a697b3969163))).map Grid.toRows)
private def box5125_9_gram17_run0 : Option (Grid 12) := box5125_9_gram17_run0Rows.map Grid.ofRows
private theorem box5125_9_gram17_run0_eq : (box5125_9_gram9_right.bind (run row5125Orientation.signs 5 0xa196a6b9a697b3969163)) = box5125_9_gram17_run0 := by decide +kernel

private theorem box5125_9_gram17_run : box5125_9_gram9_right.bind (run row5125Orientation.signs 5 0xa196a6b9a697b3969163) = box5125_9_gram17_run0 :=
  box5125_9_gram17_run0_eq

private def box5125_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram17_run0 0 0 10 11 (59054595016651) false).map Grid.toRows)
private def box5125_9_gram17_left : Option (Grid 12) := box5125_9_gram17_leftRows.map Grid.ofRows
private theorem box5125_9_gram17_left_eq : splitChild? row5125Orientation.signs box5125_9_gram17_run0 0 0 10 11 (59054595016651) false = box5125_9_gram17_left := by decide +kernel

private def box5125_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram17_run0 0 0 10 11 (59054595016651) true).map Grid.toRows)
private def box5125_9_gram17_right : Option (Grid 12) := box5125_9_gram17_rightRows.map Grid.ofRows
private theorem box5125_9_gram17_right_eq : splitChild? row5125Orientation.signs box5125_9_gram17_run0 0 0 10 11 (59054595016651) true = box5125_9_gram17_right := by decide +kernel

private def box5125_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram17_left.bind (run row5125Orientation.signs 8 0x74b993b7b48787ba85bab7a9b5a9b7a5))).map Grid.toRows)
private def box5125_9_gram18_run0 : Option (Grid 12) := box5125_9_gram18_run0Rows.map Grid.ofRows
private theorem box5125_9_gram18_run0_eq : (box5125_9_gram17_left.bind (run row5125Orientation.signs 8 0x74b993b7b48787ba85bab7a9b5a9b7a5)) = box5125_9_gram18_run0 := by decide +kernel

private theorem box5125_9_gram18_run : box5125_9_gram17_left.bind (run row5125Orientation.signs 8 0x74b993b7b48787ba85bab7a9b5a9b7a5) = box5125_9_gram18_run0 :=
  box5125_9_gram18_run0_eq

private def box5125_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram18_run0 0 0 6 9 (-46338011280155) false).map Grid.toRows)
private def box5125_9_gram18_left : Option (Grid 12) := box5125_9_gram18_leftRows.map Grid.ofRows
private theorem box5125_9_gram18_left_eq : splitChild? row5125Orientation.signs box5125_9_gram18_run0 0 0 6 9 (-46338011280155) false = box5125_9_gram18_left := by decide +kernel

private def box5125_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram18_run0 0 0 6 9 (-46338011280155) true).map Grid.toRows)
private def box5125_9_gram18_right : Option (Grid 12) := box5125_9_gram18_rightRows.map Grid.ofRows
private theorem box5125_9_gram18_right_eq : splitChild? row5125Orientation.signs box5125_9_gram18_run0 0 0 6 9 (-46338011280155) true = box5125_9_gram18_right := by decide +kernel

private def box5125_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram18_left.bind (run row5125Orientation.signs 8 0xb16551bab16551bab176b153b396b265b194519465a9b1a993a791a6a396a196a6b976b964b99163))).map Grid.toRows)
private def box5125_9_gram19_run0 : Option (Grid 12) := box5125_9_gram19_run0Rows.map Grid.ofRows
private theorem box5125_9_gram19_run0_eq : (box5125_9_gram18_left.bind (run row5125Orientation.signs 8 0xb16551bab16551bab176b153b396b265b194519465a9b1a993a791a6a396a196a6b976b964b99163)) = box5125_9_gram19_run0 := by decide +kernel

private def box5125_9_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram19_run0.bind (run row5125Orientation.signs 8 0xb16551bab16551bab176b153b396b265b194519465a9b1a9))).map Grid.toRows)
private def box5125_9_gram19_run8 : Option (Grid 12) := box5125_9_gram19_run8Rows.map Grid.ofRows
private theorem box5125_9_gram19_run8_eq : (box5125_9_gram19_run0.bind (run row5125Orientation.signs 8 0xb16551bab16551bab176b153b396b265b194519465a9b1a9)) = box5125_9_gram19_run8 := by decide +kernel

private def box5125_9_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram19_run8.bind (run row5125Orientation.signs 4 0xb16551bab16551ba))).map Grid.toRows)
private def box5125_9_gram19_run16 : Option (Grid 12) := box5125_9_gram19_run16Rows.map Grid.ofRows
private theorem box5125_9_gram19_run16_eq : (box5125_9_gram19_run8.bind (run row5125Orientation.signs 4 0xb16551bab16551ba)) = box5125_9_gram19_run16 := by decide +kernel

private theorem box5125_9_gram19_run : box5125_9_gram18_left.bind (run row5125Orientation.signs 20 0xb16551bab16551bab176b153b396b265b194519465a9b1a993a791a6a396a196a6b976b964b99163) = box5125_9_gram19_run16 :=
  run_from_eq row5125Orientation.signs 8 12 0xb16551bab16551bab176b153b396b265b194519465a9b1a993a791a6a396a196a6b976b964b99163 box5125_9_gram19_run0_eq (run_from_eq row5125Orientation.signs 8 4 0xb16551bab16551bab176b153b396b265b194519465a9b1a9 box5125_9_gram19_run8_eq (box5125_9_gram19_run16_eq))

private def box5125_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram19_run16 0 0 10 11 (41186000939282) false).map Grid.toRows)
private def box5125_9_gram19_left : Option (Grid 12) := box5125_9_gram19_leftRows.map Grid.ofRows
private theorem box5125_9_gram19_left_eq : splitChild? row5125Orientation.signs box5125_9_gram19_run16 0 0 10 11 (41186000939282) false = box5125_9_gram19_left := by decide +kernel

private def box5125_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram19_run16 0 0 10 11 (41186000939282) true).map Grid.toRows)
private def box5125_9_gram19_right : Option (Grid 12) := box5125_9_gram19_rightRows.map Grid.ofRows
private theorem box5125_9_gram19_right_eq : splitChild? row5125Orientation.signs box5125_9_gram19_run16 0 0 10 11 (41186000939282) true = box5125_9_gram19_right := by decide +kernel

private def box5125_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram19_left.bind (run row5125Orientation.signs 8 0x916464a1a461a641a4b9b487a487a1b6b1a691a6647387baa6b976b9b7a9))).map Grid.toRows)
private def box5125_9_gram20_run0 : Option (Grid 12) := box5125_9_gram20_run0Rows.map Grid.ofRows
private theorem box5125_9_gram20_run0_eq : (box5125_9_gram19_left.bind (run row5125Orientation.signs 8 0x916464a1a461a641a4b9b487a487a1b6b1a691a6647387baa6b976b9b7a9)) = box5125_9_gram20_run0 := by decide +kernel

private def box5125_9_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram20_run0.bind (run row5125Orientation.signs 7 0x916464a1a461a641a4b9b487a487))).map Grid.toRows)
private def box5125_9_gram20_run8 : Option (Grid 12) := box5125_9_gram20_run8Rows.map Grid.ofRows
private theorem box5125_9_gram20_run8_eq : (box5125_9_gram20_run0.bind (run row5125Orientation.signs 7 0x916464a1a461a641a4b9b487a487)) = box5125_9_gram20_run8 := by decide +kernel

private theorem box5125_9_gram20_run : box5125_9_gram19_left.bind (run row5125Orientation.signs 15 0x916464a1a461a641a4b9b487a487a1b6b1a691a6647387baa6b976b9b7a9) = box5125_9_gram20_run8 :=
  run_from_eq row5125Orientation.signs 8 7 0x916464a1a461a641a4b9b487a487a1b6b1a691a6647387baa6b976b9b7a9 box5125_9_gram20_run0_eq (box5125_9_gram20_run8_eq)

def box5125_9_gram20 : Tree 12 := .close 15 0x916464a1a461a641a4b9b487a487a1b6b1a691a6647387baa6b976b9b7a9
private theorem box5125_9_gram20_checked : box5125_9_gram20.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box5125_9_gram20_run (by decide +kernel)

private def box5125_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram19_right.bind (run row5125Orientation.signs 8 0x109791b671b6b1a6918686b5b18598758165817451b2b261652198ba87ba86ba85ba51baa6b974b9b7a9b5a9b1a6))).map Grid.toRows)
private def box5125_9_gram21_run0 : Option (Grid 12) := box5125_9_gram21_run0Rows.map Grid.ofRows
private theorem box5125_9_gram21_run0_eq : (box5125_9_gram19_right.bind (run row5125Orientation.signs 8 0x109791b671b6b1a6918686b5b18598758165817451b2b261652198ba87ba86ba85ba51baa6b974b9b7a9b5a9b1a6)) = box5125_9_gram21_run0 := by decide +kernel

private def box5125_9_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram21_run0.bind (run row5125Orientation.signs 8 0x109791b671b6b1a6918686b5b18598758165817451b2b261652198ba87ba))).map Grid.toRows)
private def box5125_9_gram21_run8 : Option (Grid 12) := box5125_9_gram21_run8Rows.map Grid.ofRows
private theorem box5125_9_gram21_run8_eq : (box5125_9_gram21_run0.bind (run row5125Orientation.signs 8 0x109791b671b6b1a6918686b5b18598758165817451b2b261652198ba87ba)) = box5125_9_gram21_run8 := by decide +kernel

private def box5125_9_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram21_run8.bind (run row5125Orientation.signs 7 0x109791b671b6b1a6918686b5b185))).map Grid.toRows)
private def box5125_9_gram21_run16 : Option (Grid 12) := box5125_9_gram21_run16Rows.map Grid.ofRows
private theorem box5125_9_gram21_run16_eq : (box5125_9_gram21_run8.bind (run row5125Orientation.signs 7 0x109791b671b6b1a6918686b5b185)) = box5125_9_gram21_run16 := by decide +kernel

private theorem box5125_9_gram21_run : box5125_9_gram19_right.bind (run row5125Orientation.signs 23 0x109791b671b6b1a6918686b5b18598758165817451b2b261652198ba87ba86ba85ba51baa6b974b9b7a9b5a9b1a6) = box5125_9_gram21_run16 :=
  run_from_eq row5125Orientation.signs 8 15 0x109791b671b6b1a6918686b5b18598758165817451b2b261652198ba87ba86ba85ba51baa6b974b9b7a9b5a9b1a6 box5125_9_gram21_run0_eq (run_from_eq row5125Orientation.signs 8 7 0x109791b671b6b1a6918686b5b18598758165817451b2b261652198ba87ba box5125_9_gram21_run8_eq (box5125_9_gram21_run16_eq))

def box5125_9_gram21 : Tree 12 := .close 23 0x109791b671b6b1a6918686b5b18598758165817451b2b261652198ba87ba86ba85ba51baa6b974b9b7a9b5a9b1a6
private theorem box5125_9_gram21_checked : box5125_9_gram21.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box5125_9_gram21_run (by decide +kernel)

def box5125_9_gram19 : Tree 12 := .split 20 0xb16551bab16551bab176b153b396b265b194519465a9b1a993a791a6a396a196a6b976b964b99163 10 11 (41186000939282) box5125_9_gram20 box5125_9_gram21
private theorem box5125_9_gram19_checked : box5125_9_gram19.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box5125_9_gram19_run box5125_9_gram19_left_eq box5125_9_gram19_right_eq box5125_9_gram20_checked box5125_9_gram21_checked

private def box5125_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram18_right.bind (run row5125Orientation.signs 8 0x321021bab2a6a695a29532959375a175b165b18492615341652151a781758174915371435162437165a951a7617371635163a6b976b965b9a697a2979261))).map Grid.toRows)
private def box5125_9_gram22_run0 : Option (Grid 12) := box5125_9_gram22_run0Rows.map Grid.ofRows
private theorem box5125_9_gram22_run0_eq : (box5125_9_gram18_right.bind (run row5125Orientation.signs 8 0x321021bab2a6a695a29532959375a175b165b18492615341652151a781758174915371435162437165a951a7617371635163a6b976b965b9a697a2979261)) = box5125_9_gram22_run0 := by decide +kernel

private def box5125_9_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram22_run0.bind (run row5125Orientation.signs 8 0x321021bab2a6a695a29532959375a175b165b18492615341652151a781758174915371435162437165a951a76173))).map Grid.toRows)
private def box5125_9_gram22_run8 : Option (Grid 12) := box5125_9_gram22_run8Rows.map Grid.ofRows
private theorem box5125_9_gram22_run8_eq : (box5125_9_gram22_run0.bind (run row5125Orientation.signs 8 0x321021bab2a6a695a29532959375a175b165b18492615341652151a781758174915371435162437165a951a76173)) = box5125_9_gram22_run8 := by decide +kernel

private def box5125_9_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram22_run8.bind (run row5125Orientation.signs 8 0x321021bab2a6a695a29532959375a175b165b18492615341652151a78175))).map Grid.toRows)
private def box5125_9_gram22_run16 : Option (Grid 12) := box5125_9_gram22_run16Rows.map Grid.ofRows
private theorem box5125_9_gram22_run16_eq : (box5125_9_gram22_run8.bind (run row5125Orientation.signs 8 0x321021bab2a6a695a29532959375a175b165b18492615341652151a78175)) = box5125_9_gram22_run16 := by decide +kernel

private def box5125_9_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram22_run16.bind (run row5125Orientation.signs 7 0x321021bab2a6a695a29532959375))).map Grid.toRows)
private def box5125_9_gram22_run24 : Option (Grid 12) := box5125_9_gram22_run24Rows.map Grid.ofRows
private theorem box5125_9_gram22_run24_eq : (box5125_9_gram22_run16.bind (run row5125Orientation.signs 7 0x321021bab2a6a695a29532959375)) = box5125_9_gram22_run24 := by decide +kernel

private theorem box5125_9_gram22_run : box5125_9_gram18_right.bind (run row5125Orientation.signs 31 0x321021bab2a6a695a29532959375a175b165b18492615341652151a781758174915371435162437165a951a7617371635163a6b976b965b9a697a2979261) = box5125_9_gram22_run24 :=
  run_from_eq row5125Orientation.signs 8 23 0x321021bab2a6a695a29532959375a175b165b18492615341652151a781758174915371435162437165a951a7617371635163a6b976b965b9a697a2979261 box5125_9_gram22_run0_eq (run_from_eq row5125Orientation.signs 8 15 0x321021bab2a6a695a29532959375a175b165b18492615341652151a781758174915371435162437165a951a76173 box5125_9_gram22_run8_eq (run_from_eq row5125Orientation.signs 8 7 0x321021bab2a6a695a29532959375a175b165b18492615341652151a78175 box5125_9_gram22_run16_eq (box5125_9_gram22_run24_eq)))

def box5125_9_gram22 : Tree 12 := .close 31 0x321021bab2a6a695a29532959375a175b165b18492615341652151a781758174915371435162437165a951a7617371635163a6b976b965b9a697a2979261
private theorem box5125_9_gram22_checked : box5125_9_gram22.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box5125_9_gram22_run (by decide +kernel)

def box5125_9_gram18 : Tree 12 := .split 8 0x74b993b7b48787ba85bab7a9b5a9b7a5 6 9 (-46338011280155) box5125_9_gram19 box5125_9_gram22
private theorem box5125_9_gram18_checked : box5125_9_gram18.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box5125_9_gram18_run box5125_9_gram18_left_eq box5125_9_gram18_right_eq box5125_9_gram19_checked box5125_9_gram22_checked

private def box5125_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram17_right.bind (run row5125Orientation.signs 8 0x64314371716376b9b7a9b5a9b4a9b1a9))).map Grid.toRows)
private def box5125_9_gram23_run0 : Option (Grid 12) := box5125_9_gram23_run0Rows.map Grid.ofRows
private theorem box5125_9_gram23_run0_eq : (box5125_9_gram17_right.bind (run row5125Orientation.signs 8 0x64314371716376b9b7a9b5a9b4a9b1a9)) = box5125_9_gram23_run0 := by decide +kernel

private theorem box5125_9_gram23_run : box5125_9_gram17_right.bind (run row5125Orientation.signs 8 0x64314371716376b9b7a9b5a9b4a9b1a9) = box5125_9_gram23_run0 :=
  box5125_9_gram23_run0_eq

private def box5125_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram23_run0 0 0 6 9 (-46338011280155) false).map Grid.toRows)
private def box5125_9_gram23_left : Option (Grid 12) := box5125_9_gram23_leftRows.map Grid.ofRows
private theorem box5125_9_gram23_left_eq : splitChild? row5125Orientation.signs box5125_9_gram23_run0 0 0 6 9 (-46338011280155) false = box5125_9_gram23_left := by decide +kernel

private def box5125_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram23_run0 0 0 6 9 (-46338011280155) true).map Grid.toRows)
private def box5125_9_gram23_right : Option (Grid 12) := box5125_9_gram23_rightRows.map Grid.ofRows
private theorem box5125_9_gram23_right_eq : splitChild? row5125Orientation.signs box5125_9_gram23_run0 0 0 6 9 (-46338011280155) true = box5125_9_gram23_right := by decide +kernel

private def box5125_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram23_left.bind (run row5125Orientation.signs 7 0x2130321064b9a697926132617621))).map Grid.toRows)
private def box5125_9_gram24_run0 : Option (Grid 12) := box5125_9_gram24_run0Rows.map Grid.ofRows
private theorem box5125_9_gram24_run0_eq : (box5125_9_gram23_left.bind (run row5125Orientation.signs 7 0x2130321064b9a697926132617621)) = box5125_9_gram24_run0 := by decide +kernel

private theorem box5125_9_gram24_run : box5125_9_gram23_left.bind (run row5125Orientation.signs 7 0x2130321064b9a697926132617621) = box5125_9_gram24_run0 :=
  box5125_9_gram24_run0_eq

private def box5125_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram24_run0 0 0 10 11 (76923189094019) false).map Grid.toRows)
private def box5125_9_gram24_left : Option (Grid 12) := box5125_9_gram24_leftRows.map Grid.ofRows
private theorem box5125_9_gram24_left_eq : splitChild? row5125Orientation.signs box5125_9_gram24_run0 0 0 10 11 (76923189094019) false = box5125_9_gram24_left := by decide +kernel

private def box5125_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_9_gram24_run0 0 0 10 11 (76923189094019) true).map Grid.toRows)
private def box5125_9_gram24_right : Option (Grid 12) := box5125_9_gram24_rightRows.map Grid.ofRows
private theorem box5125_9_gram24_right_eq : splitChild? row5125Orientation.signs box5125_9_gram24_run0 0 0 10 11 (76923189094019) true = box5125_9_gram24_right := by decide +kernel

private def box5125_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram24_left.bind (run row5125Orientation.signs 8 0x743171b9b1a891a7b196a19671968194918498ba8196b1769875917498ba87ba86ba85baa6b974b9b7a9))).map Grid.toRows)
private def box5125_9_gram25_run0 : Option (Grid 12) := box5125_9_gram25_run0Rows.map Grid.ofRows
private theorem box5125_9_gram25_run0_eq : (box5125_9_gram24_left.bind (run row5125Orientation.signs 8 0x743171b9b1a891a7b196a19671968194918498ba8196b1769875917498ba87ba86ba85baa6b974b9b7a9)) = box5125_9_gram25_run0 := by decide +kernel

private def box5125_9_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram25_run0.bind (run row5125Orientation.signs 8 0x743171b9b1a891a7b196a19671968194918498ba8196b1769875))).map Grid.toRows)
private def box5125_9_gram25_run8 : Option (Grid 12) := box5125_9_gram25_run8Rows.map Grid.ofRows
private theorem box5125_9_gram25_run8_eq : (box5125_9_gram25_run0.bind (run row5125Orientation.signs 8 0x743171b9b1a891a7b196a19671968194918498ba8196b1769875)) = box5125_9_gram25_run8 := by decide +kernel

private def box5125_9_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram25_run8.bind (run row5125Orientation.signs 5 0x743171b9b1a891a7b196))).map Grid.toRows)
private def box5125_9_gram25_run16 : Option (Grid 12) := box5125_9_gram25_run16Rows.map Grid.ofRows
private theorem box5125_9_gram25_run16_eq : (box5125_9_gram25_run8.bind (run row5125Orientation.signs 5 0x743171b9b1a891a7b196)) = box5125_9_gram25_run16 := by decide +kernel

private theorem box5125_9_gram25_run : box5125_9_gram24_left.bind (run row5125Orientation.signs 21 0x743171b9b1a891a7b196a19671968194918498ba8196b1769875917498ba87ba86ba85baa6b974b9b7a9) = box5125_9_gram25_run16 :=
  run_from_eq row5125Orientation.signs 8 13 0x743171b9b1a891a7b196a19671968194918498ba8196b1769875917498ba87ba86ba85baa6b974b9b7a9 box5125_9_gram25_run0_eq (run_from_eq row5125Orientation.signs 8 5 0x743171b9b1a891a7b196a19671968194918498ba8196b1769875 box5125_9_gram25_run8_eq (box5125_9_gram25_run16_eq))

def box5125_9_gram25 : Tree 12 := .close 21 0x743171b9b1a891a7b196a19671968194918498ba8196b1769875917498ba87ba86ba85baa6b974b9b7a9
private theorem box5125_9_gram25_checked : box5125_9_gram25.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box5125_9_gram25_run (by decide +kernel)

private def box5125_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram24_right.bind (run row5125Orientation.signs 8 0x5042426164314270431064a954a9a4b854b8407642956074617371435062437185ba76b965b974b954b9b7a9b5a9b4a964a9a4b8))).map Grid.toRows)
private def box5125_9_gram26_run0 : Option (Grid 12) := box5125_9_gram26_run0Rows.map Grid.ofRows
private theorem box5125_9_gram26_run0_eq : (box5125_9_gram24_right.bind (run row5125Orientation.signs 8 0x5042426164314270431064a954a9a4b854b8407642956074617371435062437185ba76b965b974b954b9b7a9b5a9b4a964a9a4b8)) = box5125_9_gram26_run0 := by decide +kernel

private def box5125_9_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram26_run0.bind (run row5125Orientation.signs 8 0x5042426164314270431064a954a9a4b854b8407642956074617371435062437185ba76b9))).map Grid.toRows)
private def box5125_9_gram26_run8 : Option (Grid 12) := box5125_9_gram26_run8Rows.map Grid.ofRows
private theorem box5125_9_gram26_run8_eq : (box5125_9_gram26_run0.bind (run row5125Orientation.signs 8 0x5042426164314270431064a954a9a4b854b8407642956074617371435062437185ba76b9)) = box5125_9_gram26_run8 := by decide +kernel

private def box5125_9_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram26_run8.bind (run row5125Orientation.signs 8 0x5042426164314270431064a954a9a4b854b84076))).map Grid.toRows)
private def box5125_9_gram26_run16 : Option (Grid 12) := box5125_9_gram26_run16Rows.map Grid.ofRows
private theorem box5125_9_gram26_run16_eq : (box5125_9_gram26_run8.bind (run row5125Orientation.signs 8 0x5042426164314270431064a954a9a4b854b84076)) = box5125_9_gram26_run16 := by decide +kernel

private def box5125_9_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram26_run16.bind (run row5125Orientation.signs 2 0x50424261))).map Grid.toRows)
private def box5125_9_gram26_run24 : Option (Grid 12) := box5125_9_gram26_run24Rows.map Grid.ofRows
private theorem box5125_9_gram26_run24_eq : (box5125_9_gram26_run16.bind (run row5125Orientation.signs 2 0x50424261)) = box5125_9_gram26_run24 := by decide +kernel

private theorem box5125_9_gram26_run : box5125_9_gram24_right.bind (run row5125Orientation.signs 26 0x5042426164314270431064a954a9a4b854b8407642956074617371435062437185ba76b965b974b954b9b7a9b5a9b4a964a9a4b8) = box5125_9_gram26_run24 :=
  run_from_eq row5125Orientation.signs 8 18 0x5042426164314270431064a954a9a4b854b8407642956074617371435062437185ba76b965b974b954b9b7a9b5a9b4a964a9a4b8 box5125_9_gram26_run0_eq (run_from_eq row5125Orientation.signs 8 10 0x5042426164314270431064a954a9a4b854b8407642956074617371435062437185ba76b9 box5125_9_gram26_run8_eq (run_from_eq row5125Orientation.signs 8 2 0x5042426164314270431064a954a9a4b854b84076 box5125_9_gram26_run16_eq (box5125_9_gram26_run24_eq)))

def box5125_9_gram26 : Tree 12 := .close 26 0x5042426164314270431064a954a9a4b854b8407642956074617371435062437185ba76b965b974b954b9b7a9b5a9b4a964a9a4b8
private theorem box5125_9_gram26_checked : box5125_9_gram26.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box5125_9_gram26_run (by decide +kernel)

def box5125_9_gram24 : Tree 12 := .split 7 0x2130321064b9a697926132617621 10 11 (76923189094019) box5125_9_gram25 box5125_9_gram26
private theorem box5125_9_gram24_checked : box5125_9_gram24.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box5125_9_gram24_run box5125_9_gram24_left_eq box5125_9_gram24_right_eq box5125_9_gram25_checked box5125_9_gram26_checked

private def box5125_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram23_right.bind (run row5125Orientation.signs 7 0x71a5a1757163516276b965b951a7))).map Grid.toRows)
private def box5125_9_gram27_run0 : Option (Grid 12) := box5125_9_gram27_run0Rows.map Grid.ofRows
private theorem box5125_9_gram27_run0_eq : (box5125_9_gram23_right.bind (run row5125Orientation.signs 7 0x71a5a1757163516276b965b951a7)) = box5125_9_gram27_run0 := by decide +kernel

private theorem box5125_9_gram27_run : box5125_9_gram23_right.bind (run row5125Orientation.signs 7 0x71a5a1757163516276b965b951a7) = box5125_9_gram27_run0 :=
  box5125_9_gram27_run0_eq

def box5125_9_gram27 : Tree 12 := .close 7 0x71a5a1757163516276b965b951a7
private theorem box5125_9_gram27_checked : box5125_9_gram27.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box5125_9_gram27_run (by decide +kernel)

def box5125_9_gram23 : Tree 12 := .split 8 0x64314371716376b9b7a9b5a9b4a9b1a9 6 9 (-46338011280155) box5125_9_gram24 box5125_9_gram27
private theorem box5125_9_gram23_checked : box5125_9_gram23.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box5125_9_gram23_run box5125_9_gram23_left_eq box5125_9_gram23_right_eq box5125_9_gram24_checked box5125_9_gram27_checked

def box5125_9_gram17 : Tree 12 := .split 5 0xa196a6b9a697b3969163 10 11 (59054595016651) box5125_9_gram18 box5125_9_gram23
private theorem box5125_9_gram17_checked : box5125_9_gram17.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box5125_9_gram17_run box5125_9_gram17_left_eq box5125_9_gram17_right_eq box5125_9_gram18_checked box5125_9_gram23_checked

def box5125_9_gram9 : Tree 12 := .split 1 0xb7a5 6 9 (-69358615698396) box5125_9_gram10 box5125_9_gram17
private theorem box5125_9_gram9_checked : box5125_9_gram9.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box5125_9_gram9_run box5125_9_gram9_left_eq box5125_9_gram9_right_eq box5125_9_gram10_checked box5125_9_gram17_checked

private def box5125_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram8_right.bind (run row5125Orientation.signs 8 0x217471323241429574a954a9a4b854b7ba75b7a9b4a9))).map Grid.toRows)
private def box5125_9_gram28_run0 : Option (Grid 12) := box5125_9_gram28_run0Rows.map Grid.ofRows
private theorem box5125_9_gram28_run0_eq : (box5125_9_gram8_right.bind (run row5125Orientation.signs 8 0x217471323241429574a954a9a4b854b7ba75b7a9b4a9)) = box5125_9_gram28_run0 := by decide +kernel

private def box5125_9_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_9_gram28_run0.bind (run row5125Orientation.signs 3 0x217471323241))).map Grid.toRows)
private def box5125_9_gram28_run8 : Option (Grid 12) := box5125_9_gram28_run8Rows.map Grid.ofRows
private theorem box5125_9_gram28_run8_eq : (box5125_9_gram28_run0.bind (run row5125Orientation.signs 3 0x217471323241)) = box5125_9_gram28_run8 := by decide +kernel

private theorem box5125_9_gram28_run : box5125_9_gram8_right.bind (run row5125Orientation.signs 11 0x217471323241429574a954a9a4b854b7ba75b7a9b4a9) = box5125_9_gram28_run8 :=
  run_from_eq row5125Orientation.signs 8 3 0x217471323241429574a954a9a4b854b7ba75b7a9b4a9 box5125_9_gram28_run0_eq (box5125_9_gram28_run8_eq)

def box5125_9_gram28 : Tree 12 := .close 11 0x217471323241429574a954a9a4b854b7ba75b7a9b4a9
private theorem box5125_9_gram28_checked : box5125_9_gram28.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box5125_9_gram28_run (by decide +kernel)

def box5125_9_gram8 : Tree 12 := .split 16 0x6032762121304210321032612130321032612130321032612130326121303210 10 11 (94791783171388) box5125_9_gram9 box5125_9_gram28
private theorem box5125_9_gram8_checked : box5125_9_gram8.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box5125_9_gram8_run box5125_9_gram8_left_eq box5125_9_gram8_right_eq box5125_9_gram9_checked box5125_9_gram28_checked

def box5125_9_gram0 : Tree 12 := .split 14 0x403121307143437132612130b4a9a174516371434371326121303210 6 9 (-115399824534878) box5125_9_gram1 box5125_9_gram8
private theorem box5125_9_gram0_checked : box5125_9_gram0.checkToFrom row5125Orientation.signs (fun _ => false) box5125_9_start = true :=
  Tree.checkToFrom_split_eq box5125_9_gram0_run box5125_9_gram0_left_eq box5125_9_gram0_right_eq box5125_9_gram1_checked box5125_9_gram8_checked

def box5125_9 : CoherenceTree 12 := .box box5125_9_gram0

theorem box5125_9_checked : box5125_9.withAngles row5125Pattern row5125Orientation.signs row5125Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5125Pattern) (s := row5125Orientation.signs) (cuts := row5125Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box5125_9_gram0)
    box5125_9_start_eq box5125_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
