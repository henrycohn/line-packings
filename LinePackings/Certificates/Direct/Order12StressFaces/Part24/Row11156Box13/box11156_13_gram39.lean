module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box13.Bounds

/-! # Gram checks for row 11156 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11156_13_gram39_run : box11156_13_gram23_right.bind (run row11156Orientation.signs 0 0x0) = box11156_13_gram23_right :=
  run_from_zero row11156Orientation.signs 0 box11156_13_gram23_right

private def box11156_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram23_right 0 0 3 4 (47036072955622) false).map Grid.toRows)
private def box11156_13_gram39_left : Option (Grid 12) := box11156_13_gram39_leftRows.map Grid.ofRows
private theorem box11156_13_gram39_left_eq : splitChild? row11156Orientation.signs box11156_13_gram23_right 0 0 3 4 (47036072955622) false = box11156_13_gram39_left := by decide +kernel

private def box11156_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram23_right 0 0 3 4 (47036072955622) true).map Grid.toRows)
private def box11156_13_gram39_right : Option (Grid 12) := box11156_13_gram39_rightRows.map Grid.ofRows
private theorem box11156_13_gram39_right_eq : splitChild? row11156Orientation.signs box11156_13_gram23_right 0 0 3 4 (47036072955622) true = box11156_13_gram39_right := by decide +kernel

private def box11156_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram39_left.bind (run row11156Orientation.signs 2 0x90319364))).map Grid.toRows)
private def box11156_13_gram40_run0 : Option (Grid 12) := box11156_13_gram40_run0Rows.map Grid.ofRows
private theorem box11156_13_gram40_run0_eq : (box11156_13_gram39_left.bind (run row11156Orientation.signs 2 0x90319364)) = box11156_13_gram40_run0 := by decide +kernel

private theorem box11156_13_gram40_run : box11156_13_gram39_left.bind (run row11156Orientation.signs 2 0x90319364) = box11156_13_gram40_run0 :=
  box11156_13_gram40_run0_eq

private def box11156_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram40_run0 0 0 3 6 (101844849203346) false).map Grid.toRows)
private def box11156_13_gram40_left : Option (Grid 12) := box11156_13_gram40_leftRows.map Grid.ofRows
private theorem box11156_13_gram40_left_eq : splitChild? row11156Orientation.signs box11156_13_gram40_run0 0 0 3 6 (101844849203346) false = box11156_13_gram40_left := by decide +kernel

private def box11156_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram40_run0 0 0 3 6 (101844849203346) true).map Grid.toRows)
private def box11156_13_gram40_right : Option (Grid 12) := box11156_13_gram40_rightRows.map Grid.ofRows
private theorem box11156_13_gram40_right_eq : splitChild? row11156Orientation.signs box11156_13_gram40_run0 0 0 3 6 (101844849203346) true = box11156_13_gram40_right := by decide +kernel

private def box11156_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram40_left.bind (run row11156Orientation.signs 3 0x849393647163))).map Grid.toRows)
private def box11156_13_gram41_run0 : Option (Grid 12) := box11156_13_gram41_run0Rows.map Grid.ofRows
private theorem box11156_13_gram41_run0_eq : (box11156_13_gram40_left.bind (run row11156Orientation.signs 3 0x849393647163)) = box11156_13_gram41_run0 := by decide +kernel

private theorem box11156_13_gram41_run : box11156_13_gram40_left.bind (run row11156Orientation.signs 3 0x849393647163) = box11156_13_gram41_run0 :=
  box11156_13_gram41_run0_eq

private def box11156_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram41_run0 0 0 3 4 (37359182528975) false).map Grid.toRows)
private def box11156_13_gram41_left : Option (Grid 12) := box11156_13_gram41_leftRows.map Grid.ofRows
private theorem box11156_13_gram41_left_eq : splitChild? row11156Orientation.signs box11156_13_gram41_run0 0 0 3 4 (37359182528975) false = box11156_13_gram41_left := by decide +kernel

private def box11156_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram41_run0 0 0 3 4 (37359182528975) true).map Grid.toRows)
private def box11156_13_gram41_right : Option (Grid 12) := box11156_13_gram41_rightRows.map Grid.ofRows
private theorem box11156_13_gram41_right_eq : splitChild? row11156Orientation.signs box11156_13_gram41_run0 0 0 3 4 (37359182528975) true = box11156_13_gram41_right := by decide +kernel

private def box11156_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram41_left.bind (run row11156Orientation.signs 9 0xa398a364a098a67493647463904374314031))).map Grid.toRows)
private def box11156_13_gram42_run0 : Option (Grid 12) := box11156_13_gram42_run0Rows.map Grid.ofRows
private theorem box11156_13_gram42_run0_eq : (box11156_13_gram41_left.bind (run row11156Orientation.signs 9 0xa398a364a098a67493647463904374314031)) = box11156_13_gram42_run0 := by decide +kernel

private theorem box11156_13_gram42_run : box11156_13_gram41_left.bind (run row11156Orientation.signs 9 0xa398a364a098a67493647463904374314031) = box11156_13_gram42_run0 :=
  box11156_13_gram42_run0_eq

private def box11156_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram42_run0 0 0 3 6 (96547523696130) false).map Grid.toRows)
private def box11156_13_gram42_left : Option (Grid 12) := box11156_13_gram42_leftRows.map Grid.ofRows
private theorem box11156_13_gram42_left_eq : splitChild? row11156Orientation.signs box11156_13_gram42_run0 0 0 3 6 (96547523696130) false = box11156_13_gram42_left := by decide +kernel

private def box11156_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram42_run0 0 0 3 6 (96547523696130) true).map Grid.toRows)
private def box11156_13_gram42_right : Option (Grid 12) := box11156_13_gram42_rightRows.map Grid.ofRows
private theorem box11156_13_gram42_right_eq : splitChild? row11156Orientation.signs box11156_13_gram42_run0 0 0 3 6 (96547523696130) true = box11156_13_gram42_right := by decide +kernel

private def box11156_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram42_left.bind (run row11156Orientation.signs 9 0x879070639043b4a597649364746354636043))).map Grid.toRows)
private def box11156_13_gram43_run0 : Option (Grid 12) := box11156_13_gram43_run0Rows.map Grid.ofRows
private theorem box11156_13_gram43_run0_eq : (box11156_13_gram42_left.bind (run row11156Orientation.signs 9 0x879070639043b4a597649364746354636043)) = box11156_13_gram43_run0 := by decide +kernel

private theorem box11156_13_gram43_run : box11156_13_gram42_left.bind (run row11156Orientation.signs 9 0x879070639043b4a597649364746354636043) = box11156_13_gram43_run0 :=
  box11156_13_gram43_run0_eq

private def box11156_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram43_run0 0 0 3 4 (32520737315651) false).map Grid.toRows)
private def box11156_13_gram43_left : Option (Grid 12) := box11156_13_gram43_leftRows.map Grid.ofRows
private theorem box11156_13_gram43_left_eq : splitChild? row11156Orientation.signs box11156_13_gram43_run0 0 0 3 4 (32520737315651) false = box11156_13_gram43_left := by decide +kernel

private def box11156_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram43_run0 0 0 3 4 (32520737315651) true).map Grid.toRows)
private def box11156_13_gram43_right : Option (Grid 12) := box11156_13_gram43_rightRows.map Grid.ofRows
private theorem box11156_13_gram43_right_eq : splitChild? row11156Orientation.signs box11156_13_gram43_run0 0 0 3 4 (32520737315651) true = box11156_13_gram43_right := by decide +kernel

private def box11156_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram43_left.bind (run row11156Orientation.signs 32 0xb476b4a5b68565a4b854b873b3426521321054ba5186b476b2a5b68551a4a164a254b87387634263a6438643a2438143b34265212170326051a4a384a1648493726342637063a6437261326160313260a340a384a0849364849374635163654361436043a3414031))).map Grid.toRows)
private def box11156_13_gram44_run0 : Option (Grid 12) := box11156_13_gram44_run0Rows.map Grid.ofRows
private theorem box11156_13_gram44_run0_eq : (box11156_13_gram43_left.bind (run row11156Orientation.signs 32 0xb476b4a5b68565a4b854b873b3426521321054ba5186b476b2a5b68551a4a164a254b87387634263a6438643a2438143b34265212170326051a4a384a1648493726342637063a6437261326160313260a340a384a0849364849374635163654361436043a3414031)) = box11156_13_gram44_run0 := by decide +kernel

private def box11156_13_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram44_run0.bind (run row11156Orientation.signs 20 0xb476b4a5b68565a4b854b873b3426521321054ba5186b476b2a5b68551a4a164a254b87387634263))).map Grid.toRows)
private def box11156_13_gram44_run32 : Option (Grid 12) := box11156_13_gram44_run32Rows.map Grid.ofRows
private theorem box11156_13_gram44_run32_eq : (box11156_13_gram44_run0.bind (run row11156Orientation.signs 20 0xb476b4a5b68565a4b854b873b3426521321054ba5186b476b2a5b68551a4a164a254b87387634263)) = box11156_13_gram44_run32 := by decide +kernel

private theorem box11156_13_gram44_run : box11156_13_gram43_left.bind (run row11156Orientation.signs 52 0xb476b4a5b68565a4b854b873b3426521321054ba5186b476b2a5b68551a4a164a254b87387634263a6438643a2438143b34265212170326051a4a384a1648493726342637063a6437261326160313260a340a384a0849364849374635163654361436043a3414031) = box11156_13_gram44_run32 :=
  run_from_eq row11156Orientation.signs 32 20 0xb476b4a5b68565a4b854b873b3426521321054ba5186b476b2a5b68551a4a164a254b87387634263a6438643a2438143b34265212170326051a4a384a1648493726342637063a6437261326160313260a340a384a0849364849374635163654361436043a3414031 box11156_13_gram44_run0_eq (box11156_13_gram44_run32_eq)

def box11156_13_gram44 : Tree 12 := .close 52 0xb476b4a5b68565a4b854b873b3426521321054ba5186b476b2a5b68551a4a164a254b87387634263a6438643a2438143b34265212170326051a4a384a1648493726342637063a6437261326160313260a340a384a0849364849374635163654361436043a3414031
private theorem box11156_13_gram44_checked : box11156_13_gram44.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram43_left = true :=
  Tree.checkToFrom_close_eq box11156_13_gram44_run (by decide +kernel)

private def box11156_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram43_right.bind (run row11156Orientation.signs 21 0x42b7b476b2a542a5b685a254b8738763726342638643a243b3423240a3848493746354636543a3414031))).map Grid.toRows)
private def box11156_13_gram45_run0 : Option (Grid 12) := box11156_13_gram45_run0Rows.map Grid.ofRows
private theorem box11156_13_gram45_run0_eq : (box11156_13_gram43_right.bind (run row11156Orientation.signs 21 0x42b7b476b2a542a5b685a254b8738763726342638643a243b3423240a3848493746354636543a3414031)) = box11156_13_gram45_run0 := by decide +kernel

private theorem box11156_13_gram45_run : box11156_13_gram43_right.bind (run row11156Orientation.signs 21 0x42b7b476b2a542a5b685a254b8738763726342638643a243b3423240a3848493746354636543a3414031) = box11156_13_gram45_run0 :=
  box11156_13_gram45_run0_eq

def box11156_13_gram45 : Tree 12 := .close 21 0x42b7b476b2a542a5b685a254b8738763726342638643a243b3423240a3848493746354636543a3414031
private theorem box11156_13_gram45_checked : box11156_13_gram45.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram43_right = true :=
  Tree.checkToFrom_close_eq box11156_13_gram45_run (by decide +kernel)

def box11156_13_gram43 : Tree 12 := .split 9 0x879070639043b4a597649364746354636043 3 4 (32520737315651) box11156_13_gram44 box11156_13_gram45
private theorem box11156_13_gram43_checked : box11156_13_gram43.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram42_left = true :=
  Tree.checkToFrom_split_eq box11156_13_gram43_run box11156_13_gram43_left_eq box11156_13_gram43_right_eq box11156_13_gram44_checked box11156_13_gram45_checked

private def box11156_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram42_right.bind (run row11156Orientation.signs 10 0x8790a38484939043b4a597649364546370636043))).map Grid.toRows)
private def box11156_13_gram46_run0 : Option (Grid 12) := box11156_13_gram46_run0Rows.map Grid.ofRows
private theorem box11156_13_gram46_run0_eq : (box11156_13_gram42_right.bind (run row11156Orientation.signs 10 0x8790a38484939043b4a597649364546370636043)) = box11156_13_gram46_run0 := by decide +kernel

private theorem box11156_13_gram46_run : box11156_13_gram42_right.bind (run row11156Orientation.signs 10 0x8790a38484939043b4a597649364546370636043) = box11156_13_gram46_run0 :=
  box11156_13_gram46_run0_eq

private def box11156_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram46_run0 0 0 3 4 (32520737315651) false).map Grid.toRows)
private def box11156_13_gram46_left : Option (Grid 12) := box11156_13_gram46_leftRows.map Grid.ofRows
private theorem box11156_13_gram46_left_eq : splitChild? row11156Orientation.signs box11156_13_gram46_run0 0 0 3 4 (32520737315651) false = box11156_13_gram46_left := by decide +kernel

private def box11156_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram46_run0 0 0 3 4 (32520737315651) true).map Grid.toRows)
private def box11156_13_gram46_right : Option (Grid 12) := box11156_13_gram46_rightRows.map Grid.ofRows
private theorem box11156_13_gram46_right_eq : splitChild? row11156Orientation.signs box11156_13_gram46_run0 0 0 3 4 (32520737315651) true = box11156_13_gram46_right := by decide +kernel

private def box11156_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram46_left.bind (run row11156Orientation.signs 32 0x42b7b476b4a5b2a5b685a2547263a2436521321054ba5186b476b68551a4a164b8738763a64386438143b3422170a38484937263726132613260936474637063654361436043a3414031))).map Grid.toRows)
private def box11156_13_gram47_run0 : Option (Grid 12) := box11156_13_gram47_run0Rows.map Grid.ofRows
private theorem box11156_13_gram47_run0_eq : (box11156_13_gram46_left.bind (run row11156Orientation.signs 32 0x42b7b476b4a5b2a5b685a2547263a2436521321054ba5186b476b68551a4a164b8738763a64386438143b3422170a38484937263726132613260936474637063654361436043a3414031)) = box11156_13_gram47_run0 := by decide +kernel

private def box11156_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram47_run0.bind (run row11156Orientation.signs 5 0x42b7b476b4a5b2a5b685))).map Grid.toRows)
private def box11156_13_gram47_run32 : Option (Grid 12) := box11156_13_gram47_run32Rows.map Grid.ofRows
private theorem box11156_13_gram47_run32_eq : (box11156_13_gram47_run0.bind (run row11156Orientation.signs 5 0x42b7b476b4a5b2a5b685)) = box11156_13_gram47_run32 := by decide +kernel

private theorem box11156_13_gram47_run : box11156_13_gram46_left.bind (run row11156Orientation.signs 37 0x42b7b476b4a5b2a5b685a2547263a2436521321054ba5186b476b68551a4a164b8738763a64386438143b3422170a38484937263726132613260936474637063654361436043a3414031) = box11156_13_gram47_run32 :=
  run_from_eq row11156Orientation.signs 32 5 0x42b7b476b4a5b2a5b685a2547263a2436521321054ba5186b476b68551a4a164b8738763a64386438143b3422170a38484937263726132613260936474637063654361436043a3414031 box11156_13_gram47_run0_eq (box11156_13_gram47_run32_eq)

def box11156_13_gram47 : Tree 12 := .close 37 0x42b7b476b4a5b2a5b685a2547263a2436521321054ba5186b476b68551a4a164b8738763a64386438143b3422170a38484937263726132613260936474637063654361436043a3414031
private theorem box11156_13_gram47_checked : box11156_13_gram47.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram46_left = true :=
  Tree.checkToFrom_close_eq box11156_13_gram47_run (by decide +kernel)

private def box11156_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram46_right.bind (run row11156Orientation.signs 32 0x21b7b1a6b176b2a5b685a254b873b6738763726342638643a243b3426521217072603240b1a6b4a551a4b674a164849374635463716351637063a643654361436043a3414031))).map Grid.toRows)
private def box11156_13_gram48_run0 : Option (Grid 12) := box11156_13_gram48_run0Rows.map Grid.ofRows
private theorem box11156_13_gram48_run0_eq : (box11156_13_gram46_right.bind (run row11156Orientation.signs 32 0x21b7b1a6b176b2a5b685a254b873b6738763726342638643a243b3426521217072603240b1a6b4a551a4b674a164849374635463716351637063a643654361436043a3414031)) = box11156_13_gram48_run0 := by decide +kernel

private def box11156_13_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram48_run0.bind (run row11156Orientation.signs 3 0x21b7b1a6b176))).map Grid.toRows)
private def box11156_13_gram48_run32 : Option (Grid 12) := box11156_13_gram48_run32Rows.map Grid.ofRows
private theorem box11156_13_gram48_run32_eq : (box11156_13_gram48_run0.bind (run row11156Orientation.signs 3 0x21b7b1a6b176)) = box11156_13_gram48_run32 := by decide +kernel

private theorem box11156_13_gram48_run : box11156_13_gram46_right.bind (run row11156Orientation.signs 35 0x21b7b1a6b176b2a5b685a254b873b6738763726342638643a243b3426521217072603240b1a6b4a551a4b674a164849374635463716351637063a643654361436043a3414031) = box11156_13_gram48_run32 :=
  run_from_eq row11156Orientation.signs 32 3 0x21b7b1a6b176b2a5b685a254b873b6738763726342638643a243b3426521217072603240b1a6b4a551a4b674a164849374635463716351637063a643654361436043a3414031 box11156_13_gram48_run0_eq (box11156_13_gram48_run32_eq)

def box11156_13_gram48 : Tree 12 := .close 35 0x21b7b1a6b176b2a5b685a254b873b6738763726342638643a243b3426521217072603240b1a6b4a551a4b674a164849374635463716351637063a643654361436043a3414031
private theorem box11156_13_gram48_checked : box11156_13_gram48.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box11156_13_gram48_run (by decide +kernel)

def box11156_13_gram46 : Tree 12 := .split 10 0x8790a38484939043b4a597649364546370636043 3 4 (32520737315651) box11156_13_gram47 box11156_13_gram48
private theorem box11156_13_gram46_checked : box11156_13_gram46.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box11156_13_gram46_run box11156_13_gram46_left_eq box11156_13_gram46_right_eq box11156_13_gram47_checked box11156_13_gram48_checked

def box11156_13_gram42 : Tree 12 := .split 9 0xa398a364a098a67493647463904374314031 3 6 (96547523696130) box11156_13_gram43 box11156_13_gram46
private theorem box11156_13_gram42_checked : box11156_13_gram42.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram41_left = true :=
  Tree.checkToFrom_split_eq box11156_13_gram42_run box11156_13_gram42_left_eq box11156_13_gram42_right_eq box11156_13_gram43_checked box11156_13_gram46_checked

private def box11156_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram41_right.bind (run row11156Orientation.signs 18 0x32b7b2a5a254a243b342a341a39872634263a3403240a098b4a593645463904380434031))).map Grid.toRows)
private def box11156_13_gram49_run0 : Option (Grid 12) := box11156_13_gram49_run0Rows.map Grid.ofRows
private theorem box11156_13_gram49_run0_eq : (box11156_13_gram41_right.bind (run row11156Orientation.signs 18 0x32b7b2a5a254a243b342a341a39872634263a3403240a098b4a593645463904380434031)) = box11156_13_gram49_run0 := by decide +kernel

private theorem box11156_13_gram49_run : box11156_13_gram41_right.bind (run row11156Orientation.signs 18 0x32b7b2a5a254a243b342a341a39872634263a3403240a098b4a593645463904380434031) = box11156_13_gram49_run0 :=
  box11156_13_gram49_run0_eq

def box11156_13_gram49 : Tree 12 := .close 18 0x32b7b2a5a254a243b342a341a39872634263a3403240a098b4a593645463904380434031
private theorem box11156_13_gram49_checked : box11156_13_gram49.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box11156_13_gram49_run (by decide +kernel)

def box11156_13_gram41 : Tree 12 := .split 3 0x849393647163 3 4 (37359182528975) box11156_13_gram42 box11156_13_gram49
private theorem box11156_13_gram41_checked : box11156_13_gram41.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram40_left = true :=
  Tree.checkToFrom_split_eq box11156_13_gram41_run box11156_13_gram41_left_eq box11156_13_gram41_right_eq box11156_13_gram42_checked box11156_13_gram49_checked

private def box11156_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram40_right.bind (run row11156Orientation.signs 1 0x7163))).map Grid.toRows)
private def box11156_13_gram50_run0 : Option (Grid 12) := box11156_13_gram50_run0Rows.map Grid.ofRows
private theorem box11156_13_gram50_run0_eq : (box11156_13_gram40_right.bind (run row11156Orientation.signs 1 0x7163)) = box11156_13_gram50_run0 := by decide +kernel

private theorem box11156_13_gram50_run : box11156_13_gram40_right.bind (run row11156Orientation.signs 1 0x7163) = box11156_13_gram50_run0 :=
  box11156_13_gram50_run0_eq

private def box11156_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram50_run0 0 0 3 4 (37359182528975) false).map Grid.toRows)
private def box11156_13_gram50_left : Option (Grid 12) := box11156_13_gram50_leftRows.map Grid.ofRows
private theorem box11156_13_gram50_left_eq : splitChild? row11156Orientation.signs box11156_13_gram50_run0 0 0 3 4 (37359182528975) false = box11156_13_gram50_left := by decide +kernel

private def box11156_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram50_run0 0 0 3 4 (37359182528975) true).map Grid.toRows)
private def box11156_13_gram50_right : Option (Grid 12) := box11156_13_gram50_rightRows.map Grid.ofRows
private theorem box11156_13_gram50_right_eq : splitChild? row11156Orientation.signs box11156_13_gram50_run0 0 0 3 4 (37359182528975) true = box11156_13_gram50_right := by decide +kernel

private def box11156_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram50_left.bind (run row11156Orientation.signs 10 0x72616194a36491433240a6749364746374314031))).map Grid.toRows)
private def box11156_13_gram51_run0 : Option (Grid 12) := box11156_13_gram51_run0Rows.map Grid.ofRows
private theorem box11156_13_gram51_run0_eq : (box11156_13_gram50_left.bind (run row11156Orientation.signs 10 0x72616194a36491433240a6749364746374314031)) = box11156_13_gram51_run0 := by decide +kernel

private theorem box11156_13_gram51_run : box11156_13_gram50_left.bind (run row11156Orientation.signs 10 0x72616194a36491433240a6749364746374314031) = box11156_13_gram51_run0 :=
  box11156_13_gram51_run0_eq

private def box11156_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram51_run0 0 0 3 6 (107142174710562) false).map Grid.toRows)
private def box11156_13_gram51_left : Option (Grid 12) := box11156_13_gram51_leftRows.map Grid.ofRows
private theorem box11156_13_gram51_left_eq : splitChild? row11156Orientation.signs box11156_13_gram51_run0 0 0 3 6 (107142174710562) false = box11156_13_gram51_left := by decide +kernel

private def box11156_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram51_run0 0 0 3 6 (107142174710562) true).map Grid.toRows)
private def box11156_13_gram51_right : Option (Grid 12) := box11156_13_gram51_rightRows.map Grid.ofRows
private theorem box11156_13_gram51_right_eq : splitChild? row11156Orientation.signs box11156_13_gram51_run0 0 0 3 6 (107142174710562) true = box11156_13_gram51_right := by decide +kernel

private def box11156_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram51_left.bind (run row11156Orientation.signs 19 0x2170879387637263864387903210849390432170a398b4a59764936474635463726370636043))).map Grid.toRows)
private def box11156_13_gram52_run0 : Option (Grid 12) := box11156_13_gram52_run0Rows.map Grid.ofRows
private theorem box11156_13_gram52_run0_eq : (box11156_13_gram51_left.bind (run row11156Orientation.signs 19 0x2170879387637263864387903210849390432170a398b4a59764936474635463726370636043)) = box11156_13_gram52_run0 := by decide +kernel

private theorem box11156_13_gram52_run : box11156_13_gram51_left.bind (run row11156Orientation.signs 19 0x2170879387637263864387903210849390432170a398b4a59764936474635463726370636043) = box11156_13_gram52_run0 :=
  box11156_13_gram52_run0_eq

private def box11156_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram52_run0 0 0 3 4 (32520737315651) false).map Grid.toRows)
private def box11156_13_gram52_left : Option (Grid 12) := box11156_13_gram52_leftRows.map Grid.ofRows
private theorem box11156_13_gram52_left_eq : splitChild? row11156Orientation.signs box11156_13_gram52_run0 0 0 3 4 (32520737315651) false = box11156_13_gram52_left := by decide +kernel

private def box11156_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram52_run0 0 0 3 4 (32520737315651) true).map Grid.toRows)
private def box11156_13_gram52_right : Option (Grid 12) := box11156_13_gram52_rightRows.map Grid.ofRows
private theorem box11156_13_gram52_right_eq : splitChild? row11156Orientation.signs box11156_13_gram52_run0 0 0 3 4 (32520737315651) true = box11156_13_gram52_right := by decide +kernel

private def box11156_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram52_left.bind (run row11156Orientation.signs 32 0x21b7b176b2a5b685a254b1837183b873b673726342638643a243b1438143b342321054bab387b4a5a384879384932170324054bab476b68597649364b87374637063864365436043b342a34140313210))).map Grid.toRows)
private def box11156_13_gram53_run0 : Option (Grid 12) := box11156_13_gram53_run0Rows.map Grid.ofRows
private theorem box11156_13_gram53_run0_eq : (box11156_13_gram52_left.bind (run row11156Orientation.signs 32 0x21b7b176b2a5b685a254b1837183b873b673726342638643a243b1438143b342321054bab387b4a5a384879384932170324054bab476b68597649364b87374637063864365436043b342a34140313210)) = box11156_13_gram53_run0 := by decide +kernel

private def box11156_13_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram53_run0.bind (run row11156Orientation.signs 8 0x21b7b176b2a5b685a254b1837183b873))).map Grid.toRows)
private def box11156_13_gram53_run32 : Option (Grid 12) := box11156_13_gram53_run32Rows.map Grid.ofRows
private theorem box11156_13_gram53_run32_eq : (box11156_13_gram53_run0.bind (run row11156Orientation.signs 8 0x21b7b176b2a5b685a254b1837183b873)) = box11156_13_gram53_run32 := by decide +kernel

private theorem box11156_13_gram53_run : box11156_13_gram52_left.bind (run row11156Orientation.signs 40 0x21b7b176b2a5b685a254b1837183b873b673726342638643a243b1438143b342321054bab387b4a5a384879384932170324054bab476b68597649364b87374637063864365436043b342a34140313210) = box11156_13_gram53_run32 :=
  run_from_eq row11156Orientation.signs 32 8 0x21b7b176b2a5b685a254b1837183b873b673726342638643a243b1438143b342321054bab387b4a5a384879384932170324054bab476b68597649364b87374637063864365436043b342a34140313210 box11156_13_gram53_run0_eq (box11156_13_gram53_run32_eq)

def box11156_13_gram53 : Tree 12 := .close 40 0x21b7b176b2a5b685a254b1837183b873b673726342638643a243b1438143b342321054bab387b4a5a384879384932170324054bab476b68597649364b87374637063864365436043b342a34140313210
private theorem box11156_13_gram53_checked : box11156_13_gram53.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram52_left = true :=
  Tree.checkToFrom_close_eq box11156_13_gram53_run (by decide +kernel)

private def box11156_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram52_right.bind (run row11156Orientation.signs 23 0xa2b5b2a5b274a25472634263a243324054bab476b4a5b685b873876374635463426386436543b342a34140313210))).map Grid.toRows)
private def box11156_13_gram54_run0 : Option (Grid 12) := box11156_13_gram54_run0Rows.map Grid.ofRows
private theorem box11156_13_gram54_run0_eq : (box11156_13_gram52_right.bind (run row11156Orientation.signs 23 0xa2b5b2a5b274a25472634263a243324054bab476b4a5b685b873876374635463426386436543b342a34140313210)) = box11156_13_gram54_run0 := by decide +kernel

private theorem box11156_13_gram54_run : box11156_13_gram52_right.bind (run row11156Orientation.signs 23 0xa2b5b2a5b274a25472634263a243324054bab476b4a5b685b873876374635463426386436543b342a34140313210) = box11156_13_gram54_run0 :=
  box11156_13_gram54_run0_eq

def box11156_13_gram54 : Tree 12 := .close 23 0xa2b5b2a5b274a25472634263a243324054bab476b4a5b685b873876374635463426386436543b342a34140313210
private theorem box11156_13_gram54_checked : box11156_13_gram54.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram52_right = true :=
  Tree.checkToFrom_close_eq box11156_13_gram54_run (by decide +kernel)

def box11156_13_gram52 : Tree 12 := .split 19 0x2170879387637263864387903210849390432170a398b4a59764936474635463726370636043 3 4 (32520737315651) box11156_13_gram53 box11156_13_gram54
private theorem box11156_13_gram52_checked : box11156_13_gram52.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram51_left = true :=
  Tree.checkToFrom_split_eq box11156_13_gram52_run box11156_13_gram52_left_eq box11156_13_gram52_right_eq box11156_13_gram53_checked box11156_13_gram54_checked

private def box11156_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram51_right.bind (run row11156Orientation.signs 32 0x63b7b68565b4b854b354b673b34254bab476b376b4a5b6855384b873b673b342321054bab476b376b685b873b673b34221703210879387637263426386438790217032108493726390432170b4a597649364536432648463746354637263706365436043))).map Grid.toRows)
private def box11156_13_gram55_run0 : Option (Grid 12) := box11156_13_gram55_run0Rows.map Grid.ofRows
private theorem box11156_13_gram55_run0_eq : (box11156_13_gram51_right.bind (run row11156Orientation.signs 32 0x63b7b68565b4b854b354b673b34254bab476b376b4a5b6855384b873b673b342321054bab476b376b685b873b673b34221703210879387637263426386438790217032108493726390432170b4a597649364536432648463746354637263706365436043)) = box11156_13_gram55_run0 := by decide +kernel

private def box11156_13_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram55_run0.bind (run row11156Orientation.signs 18 0x63b7b68565b4b854b354b673b34254bab476b376b4a5b6855384b873b673b342321054ba))).map Grid.toRows)
private def box11156_13_gram55_run32 : Option (Grid 12) := box11156_13_gram55_run32Rows.map Grid.ofRows
private theorem box11156_13_gram55_run32_eq : (box11156_13_gram55_run0.bind (run row11156Orientation.signs 18 0x63b7b68565b4b854b354b673b34254bab476b376b4a5b6855384b873b673b342321054ba)) = box11156_13_gram55_run32 := by decide +kernel

private theorem box11156_13_gram55_run : box11156_13_gram51_right.bind (run row11156Orientation.signs 50 0x63b7b68565b4b854b354b673b34254bab476b376b4a5b6855384b873b673b342321054bab476b376b685b873b673b34221703210879387637263426386438790217032108493726390432170b4a597649364536432648463746354637263706365436043) = box11156_13_gram55_run32 :=
  run_from_eq row11156Orientation.signs 32 18 0x63b7b68565b4b854b354b673b34254bab476b376b4a5b6855384b873b673b342321054bab476b376b685b873b673b34221703210879387637263426386438790217032108493726390432170b4a597649364536432648463746354637263706365436043 box11156_13_gram55_run0_eq (box11156_13_gram55_run32_eq)

def box11156_13_gram55 : Tree 12 := .close 50 0x63b7b68565b4b854b354b673b34254bab476b376b4a5b6855384b873b673b342321054bab476b376b685b873b673b34221703210879387637263426386438790217032108493726390432170b4a597649364536432648463746354637263706365436043
private theorem box11156_13_gram55_checked : box11156_13_gram55.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box11156_13_gram55_run (by decide +kernel)

def box11156_13_gram51 : Tree 12 := .split 10 0x72616194a36491433240a6749364746374314031 3 6 (107142174710562) box11156_13_gram52 box11156_13_gram55
private theorem box11156_13_gram51_checked : box11156_13_gram51.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram50_left = true :=
  Tree.checkToFrom_split_eq box11156_13_gram51_run box11156_13_gram51_left_eq box11156_13_gram51_right_eq box11156_13_gram52_checked box11156_13_gram55_checked

private def box11156_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram50_right.bind (run row11156Orientation.signs 8 0x32b77263b3423240b4a5326454634031))).map Grid.toRows)
private def box11156_13_gram56_run0 : Option (Grid 12) := box11156_13_gram56_run0Rows.map Grid.ofRows
private theorem box11156_13_gram56_run0_eq : (box11156_13_gram50_right.bind (run row11156Orientation.signs 8 0x32b77263b3423240b4a5326454634031)) = box11156_13_gram56_run0 := by decide +kernel

private theorem box11156_13_gram56_run : box11156_13_gram50_right.bind (run row11156Orientation.signs 8 0x32b77263b3423240b4a5326454634031) = box11156_13_gram56_run0 :=
  box11156_13_gram56_run0_eq

def box11156_13_gram56 : Tree 12 := .close 8 0x32b77263b3423240b4a5326454634031
private theorem box11156_13_gram56_checked : box11156_13_gram56.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram50_right = true :=
  Tree.checkToFrom_close_eq box11156_13_gram56_run (by decide +kernel)

def box11156_13_gram50 : Tree 12 := .split 1 0x7163 3 4 (37359182528975) box11156_13_gram51 box11156_13_gram56
private theorem box11156_13_gram50_checked : box11156_13_gram50.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram40_right = true :=
  Tree.checkToFrom_split_eq box11156_13_gram50_run box11156_13_gram50_left_eq box11156_13_gram50_right_eq box11156_13_gram51_checked box11156_13_gram56_checked

def box11156_13_gram40 : Tree 12 := .split 2 0x90319364 3 6 (101844849203346) box11156_13_gram41 box11156_13_gram50
private theorem box11156_13_gram40_checked : box11156_13_gram40.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box11156_13_gram40_run box11156_13_gram40_left_eq box11156_13_gram40_right_eq box11156_13_gram41_checked box11156_13_gram50_checked

private def box11156_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram39_right.bind (run row11156Orientation.signs 8 0xb342324042633240b4a5326454634031))).map Grid.toRows)
private def box11156_13_gram57_run0 : Option (Grid 12) := box11156_13_gram57_run0Rows.map Grid.ofRows
private theorem box11156_13_gram57_run0_eq : (box11156_13_gram39_right.bind (run row11156Orientation.signs 8 0xb342324042633240b4a5326454634031)) = box11156_13_gram57_run0 := by decide +kernel

private theorem box11156_13_gram57_run : box11156_13_gram39_right.bind (run row11156Orientation.signs 8 0xb342324042633240b4a5326454634031) = box11156_13_gram57_run0 :=
  box11156_13_gram57_run0_eq

private def box11156_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram57_run0 0 0 3 6 (101844849203346) false).map Grid.toRows)
private def box11156_13_gram57_left : Option (Grid 12) := box11156_13_gram57_leftRows.map Grid.ofRows
private theorem box11156_13_gram57_left_eq : splitChild? row11156Orientation.signs box11156_13_gram57_run0 0 0 3 6 (101844849203346) false = box11156_13_gram57_left := by decide +kernel

private def box11156_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram57_run0 0 0 3 6 (101844849203346) true).map Grid.toRows)
private def box11156_13_gram57_right : Option (Grid 12) := box11156_13_gram57_rightRows.map Grid.ofRows
private theorem box11156_13_gram57_right_eq : splitChild? row11156Orientation.signs box11156_13_gram57_run0 0 0 3 6 (101844849203346) true = box11156_13_gram57_right := by decide +kernel

private def box11156_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram57_left.bind (run row11156Orientation.signs 5 0x3261213032b772636143))).map Grid.toRows)
private def box11156_13_gram58_run0 : Option (Grid 12) := box11156_13_gram58_run0Rows.map Grid.ofRows
private theorem box11156_13_gram58_run0_eq : (box11156_13_gram57_left.bind (run row11156Orientation.signs 5 0x3261213032b772636143)) = box11156_13_gram58_run0 := by decide +kernel

private theorem box11156_13_gram58_run : box11156_13_gram57_left.bind (run row11156Orientation.signs 5 0x3261213032b772636143) = box11156_13_gram58_run0 :=
  box11156_13_gram58_run0_eq

def box11156_13_gram58 : Tree 12 := .close 5 0x3261213032b772636143
private theorem box11156_13_gram58_checked : box11156_13_gram58.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram57_left = true :=
  Tree.checkToFrom_close_eq box11156_13_gram58_run (by decide +kernel)

private def box11156_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram57_right.bind (run row11156Orientation.signs 2 0x32b77263))).map Grid.toRows)
private def box11156_13_gram59_run0 : Option (Grid 12) := box11156_13_gram59_run0Rows.map Grid.ofRows
private theorem box11156_13_gram59_run0_eq : (box11156_13_gram57_right.bind (run row11156Orientation.signs 2 0x32b77263)) = box11156_13_gram59_run0 := by decide +kernel

private theorem box11156_13_gram59_run : box11156_13_gram57_right.bind (run row11156Orientation.signs 2 0x32b77263) = box11156_13_gram59_run0 :=
  box11156_13_gram59_run0_eq

def box11156_13_gram59 : Tree 12 := .close 2 0x32b77263
private theorem box11156_13_gram59_checked : box11156_13_gram59.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram57_right = true :=
  Tree.checkToFrom_close_eq box11156_13_gram59_run (by decide +kernel)

def box11156_13_gram57 : Tree 12 := .split 8 0xb342324042633240b4a5326454634031 3 6 (101844849203346) box11156_13_gram58 box11156_13_gram59
private theorem box11156_13_gram57_checked : box11156_13_gram57.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram39_right = true :=
  Tree.checkToFrom_split_eq box11156_13_gram57_run box11156_13_gram57_left_eq box11156_13_gram57_right_eq box11156_13_gram58_checked box11156_13_gram59_checked

def box11156_13_gram39 : Tree 12 := .split 0 0x0 3 4 (47036072955622) box11156_13_gram40 box11156_13_gram57
theorem box11156_13_gram39_checked : box11156_13_gram39.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box11156_13_gram39_run box11156_13_gram39_left_eq box11156_13_gram39_right_eq box11156_13_gram40_checked box11156_13_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
