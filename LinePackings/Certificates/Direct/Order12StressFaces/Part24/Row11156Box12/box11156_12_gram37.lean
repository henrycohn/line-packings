module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box12.Bounds

/-! # Gram checks for row 11156 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11156_12_gram37_run : box11156_12_gram21_right.bind (run row11156Orientation.signs 0 0x0) = box11156_12_gram21_right :=
  run_from_zero row11156Orientation.signs 0 box11156_12_gram21_right

private def box11156_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram21_right 0 0 3 4 (46096731560641) false).map Grid.toRows)
private def box11156_12_gram37_left : Option (Grid 12) := box11156_12_gram37_leftRows.map Grid.ofRows
private theorem box11156_12_gram37_left_eq : splitChild? row11156Orientation.signs box11156_12_gram21_right 0 0 3 4 (46096731560641) false = box11156_12_gram37_left := by decide +kernel

private def box11156_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram21_right 0 0 3 4 (46096731560641) true).map Grid.toRows)
private def box11156_12_gram37_right : Option (Grid 12) := box11156_12_gram37_rightRows.map Grid.ofRows
private theorem box11156_12_gram37_right_eq : splitChild? row11156Orientation.signs box11156_12_gram21_right 0 0 3 4 (46096731560641) true = box11156_12_gram37_right := by decide +kernel

private def box11156_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram37_left.bind (run row11156Orientation.signs 2 0x90414031))).map Grid.toRows)
private def box11156_12_gram38_run0 : Option (Grid 12) := box11156_12_gram38_run0Rows.map Grid.ofRows
private theorem box11156_12_gram38_run0_eq : (box11156_12_gram37_left.bind (run row11156Orientation.signs 2 0x90414031)) = box11156_12_gram38_run0 := by decide +kernel

private theorem box11156_12_gram38_run : box11156_12_gram37_left.bind (run row11156Orientation.signs 2 0x90414031) = box11156_12_gram38_run0 :=
  box11156_12_gram38_run0_eq

private def box11156_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram38_run0 0 0 3 6 (101962081953818) false).map Grid.toRows)
private def box11156_12_gram38_left : Option (Grid 12) := box11156_12_gram38_leftRows.map Grid.ofRows
private theorem box11156_12_gram38_left_eq : splitChild? row11156Orientation.signs box11156_12_gram38_run0 0 0 3 6 (101962081953818) false = box11156_12_gram38_left := by decide +kernel

private def box11156_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram38_run0 0 0 3 6 (101962081953818) true).map Grid.toRows)
private def box11156_12_gram38_right : Option (Grid 12) := box11156_12_gram38_rightRows.map Grid.ofRows
private theorem box11156_12_gram38_right_eq : splitChild? row11156Orientation.signs box11156_12_gram38_run0 0 0 3 6 (101962081953818) true = box11156_12_gram38_right := by decide +kernel

private def box11156_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram38_left.bind (run row11156Orientation.signs 2 0x93647163))).map Grid.toRows)
private def box11156_12_gram39_run0 : Option (Grid 12) := box11156_12_gram39_run0Rows.map Grid.ofRows
private theorem box11156_12_gram39_run0_eq : (box11156_12_gram38_left.bind (run row11156Orientation.signs 2 0x93647163)) = box11156_12_gram39_run0 := by decide +kernel

private theorem box11156_12_gram39_run : box11156_12_gram38_left.bind (run row11156Orientation.signs 2 0x93647163) = box11156_12_gram39_run0 :=
  box11156_12_gram39_run0_eq

private def box11156_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram39_run0 0 0 3 4 (36342446522549) false).map Grid.toRows)
private def box11156_12_gram39_left : Option (Grid 12) := box11156_12_gram39_leftRows.map Grid.ofRows
private theorem box11156_12_gram39_left_eq : splitChild? row11156Orientation.signs box11156_12_gram39_run0 0 0 3 4 (36342446522549) false = box11156_12_gram39_left := by decide +kernel

private def box11156_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram39_run0 0 0 3 4 (36342446522549) true).map Grid.toRows)
private def box11156_12_gram39_right : Option (Grid 12) := box11156_12_gram39_rightRows.map Grid.ofRows
private theorem box11156_12_gram39_right_eq : splitChild? row11156Orientation.signs box11156_12_gram39_run0 0 0 3 4 (36342446522549) true = box11156_12_gram39_right := by decide +kernel

private def box11156_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram39_left.bind (run row11156Orientation.signs 7 0xa398a364a6749364746374314031))).map Grid.toRows)
private def box11156_12_gram40_run0 : Option (Grid 12) := box11156_12_gram40_run0Rows.map Grid.ofRows
private theorem box11156_12_gram40_run0_eq : (box11156_12_gram39_left.bind (run row11156Orientation.signs 7 0xa398a364a6749364746374314031)) = box11156_12_gram40_run0 := by decide +kernel

private theorem box11156_12_gram40_run : box11156_12_gram39_left.bind (run row11156Orientation.signs 7 0xa398a364a6749364746374314031) = box11156_12_gram40_run0 :=
  box11156_12_gram40_run0_eq

private def box11156_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram40_run0 0 0 3 6 (96578230491721) false).map Grid.toRows)
private def box11156_12_gram40_left : Option (Grid 12) := box11156_12_gram40_leftRows.map Grid.ofRows
private theorem box11156_12_gram40_left_eq : splitChild? row11156Orientation.signs box11156_12_gram40_run0 0 0 3 6 (96578230491721) false = box11156_12_gram40_left := by decide +kernel

private def box11156_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram40_run0 0 0 3 6 (96578230491721) true).map Grid.toRows)
private def box11156_12_gram40_right : Option (Grid 12) := box11156_12_gram40_rightRows.map Grid.ofRows
private theorem box11156_12_gram40_right_eq : splitChild? row11156Orientation.signs box11156_12_gram40_run0 0 0 3 6 (96578230491721) true = box11156_12_gram40_right := by decide +kernel

private def box11156_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram40_left.bind (run row11156Orientation.signs 12 0x7261879070639043a398b4a5976493647463546361436043))).map Grid.toRows)
private def box11156_12_gram41_run0 : Option (Grid 12) := box11156_12_gram41_run0Rows.map Grid.ofRows
private theorem box11156_12_gram41_run0_eq : (box11156_12_gram40_left.bind (run row11156Orientation.signs 12 0x7261879070639043a398b4a5976493647463546361436043)) = box11156_12_gram41_run0 := by decide +kernel

private theorem box11156_12_gram41_run : box11156_12_gram40_left.bind (run row11156Orientation.signs 12 0x7261879070639043a398b4a5976493647463546361436043) = box11156_12_gram41_run0 :=
  box11156_12_gram41_run0_eq

private def box11156_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram41_run0 0 0 3 4 (31465304003503) false).map Grid.toRows)
private def box11156_12_gram41_left : Option (Grid 12) := box11156_12_gram41_leftRows.map Grid.ofRows
private theorem box11156_12_gram41_left_eq : splitChild? row11156Orientation.signs box11156_12_gram41_run0 0 0 3 4 (31465304003503) false = box11156_12_gram41_left := by decide +kernel

private def box11156_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram41_run0 0 0 3 4 (31465304003503) true).map Grid.toRows)
private def box11156_12_gram41_right : Option (Grid 12) := box11156_12_gram41_rightRows.map Grid.ofRows
private theorem box11156_12_gram41_right_eq : splitChild? row11156Orientation.signs box11156_12_gram41_run0 0 0 3 4 (31465304003503) true = box11156_12_gram41_right := by decide +kernel

private def box11156_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram41_left.bind (run row11156Orientation.signs 32 0xb476b4a5b68565a46521217054ba5186b476b68551a4a164b873b67387637263a6438643b342726165212170326051a4a38484937263603132609364a164746351637063a6436543814361436043a3414031))).map Grid.toRows)
private def box11156_12_gram42_run0 : Option (Grid 12) := box11156_12_gram42_run0Rows.map Grid.ofRows
private theorem box11156_12_gram42_run0_eq : (box11156_12_gram41_left.bind (run row11156Orientation.signs 32 0xb476b4a5b68565a46521217054ba5186b476b68551a4a164b873b67387637263a6438643b342726165212170326051a4a38484937263603132609364a164746351637063a6436543814361436043a3414031)) = box11156_12_gram42_run0 := by decide +kernel

private def box11156_12_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram42_run0.bind (run row11156Orientation.signs 9 0xb476b4a5b68565a46521217054ba5186b476))).map Grid.toRows)
private def box11156_12_gram42_run32 : Option (Grid 12) := box11156_12_gram42_run32Rows.map Grid.ofRows
private theorem box11156_12_gram42_run32_eq : (box11156_12_gram42_run0.bind (run row11156Orientation.signs 9 0xb476b4a5b68565a46521217054ba5186b476)) = box11156_12_gram42_run32 := by decide +kernel

private theorem box11156_12_gram42_run : box11156_12_gram41_left.bind (run row11156Orientation.signs 41 0xb476b4a5b68565a46521217054ba5186b476b68551a4a164b873b67387637263a6438643b342726165212170326051a4a38484937263603132609364a164746351637063a6436543814361436043a3414031) = box11156_12_gram42_run32 :=
  run_from_eq row11156Orientation.signs 32 9 0xb476b4a5b68565a46521217054ba5186b476b68551a4a164b873b67387637263a6438643b342726165212170326051a4a38484937263603132609364a164746351637063a6436543814361436043a3414031 box11156_12_gram42_run0_eq (box11156_12_gram42_run32_eq)

def box11156_12_gram42 : Tree 12 := .close 41 0xb476b4a5b68565a46521217054ba5186b476b68551a4a164b873b67387637263a6438643b342726165212170326051a4a38484937263603132609364a164746351637063a6436543814361436043a3414031
private theorem box11156_12_gram42_checked : box11156_12_gram42.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram41_left = true :=
  Tree.checkToFrom_close_eq box11156_12_gram42_run (by decide +kernel)

private def box11156_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram41_right.bind (run row11156Orientation.signs 30 0x21b7b1a6b176b685b285b873b6738763726386438243b3426521217072603240b1a651a4b674a1648493716351637063a643654361436043a3414031))).map Grid.toRows)
private def box11156_12_gram43_run0 : Option (Grid 12) := box11156_12_gram43_run0Rows.map Grid.ofRows
private theorem box11156_12_gram43_run0_eq : (box11156_12_gram41_right.bind (run row11156Orientation.signs 30 0x21b7b1a6b176b685b285b873b6738763726386438243b3426521217072603240b1a651a4b674a1648493716351637063a643654361436043a3414031)) = box11156_12_gram43_run0 := by decide +kernel

private theorem box11156_12_gram43_run : box11156_12_gram41_right.bind (run row11156Orientation.signs 30 0x21b7b1a6b176b685b285b873b6738763726386438243b3426521217072603240b1a651a4b674a1648493716351637063a643654361436043a3414031) = box11156_12_gram43_run0 :=
  box11156_12_gram43_run0_eq

def box11156_12_gram43 : Tree 12 := .close 30 0x21b7b1a6b176b685b285b873b6738763726386438243b3426521217072603240b1a651a4b674a1648493716351637063a643654361436043a3414031
private theorem box11156_12_gram43_checked : box11156_12_gram43.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box11156_12_gram43_run (by decide +kernel)

def box11156_12_gram41 : Tree 12 := .split 12 0x7261879070639043a398b4a5976493647463546361436043 3 4 (31465304003503) box11156_12_gram42 box11156_12_gram43
private theorem box11156_12_gram41_checked : box11156_12_gram41.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram40_left = true :=
  Tree.checkToFrom_split_eq box11156_12_gram41_run box11156_12_gram41_left_eq box11156_12_gram41_right_eq box11156_12_gram42_checked box11156_12_gram43_checked

private def box11156_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram40_right.bind (run row11156Orientation.signs 11 0x72618790619491439043b4a597649364546370636043))).map Grid.toRows)
private def box11156_12_gram44_run0 : Option (Grid 12) := box11156_12_gram44_run0Rows.map Grid.ofRows
private theorem box11156_12_gram44_run0_eq : (box11156_12_gram40_right.bind (run row11156Orientation.signs 11 0x72618790619491439043b4a597649364546370636043)) = box11156_12_gram44_run0 := by decide +kernel

private theorem box11156_12_gram44_run : box11156_12_gram40_right.bind (run row11156Orientation.signs 11 0x72618790619491439043b4a597649364546370636043) = box11156_12_gram44_run0 :=
  box11156_12_gram44_run0_eq

private def box11156_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram44_run0 0 0 3 4 (31465304003503) false).map Grid.toRows)
private def box11156_12_gram44_left : Option (Grid 12) := box11156_12_gram44_leftRows.map Grid.ofRows
private theorem box11156_12_gram44_left_eq : splitChild? row11156Orientation.signs box11156_12_gram44_run0 0 0 3 4 (31465304003503) false = box11156_12_gram44_left := by decide +kernel

private def box11156_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram44_run0 0 0 3 4 (31465304003503) true).map Grid.toRows)
private def box11156_12_gram44_right : Option (Grid 12) := box11156_12_gram44_rightRows.map Grid.ofRows
private theorem box11156_12_gram44_right_eq : splitChild? row11156Orientation.signs box11156_12_gram44_run0 0 0 3 4 (31465304003503) true = box11156_12_gram44_right := by decide +kernel

private def box11156_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram44_left.bind (run row11156Orientation.signs 32 0xb476b4a5b68565a4b854b873b34265212170321054ba5186b476b68551a4a164b873a64386438143b342726165212170518651a4a384a164879384937263a6438643814371433240a3849764936484937463706365436043a3414031))).map Grid.toRows)
private def box11156_12_gram45_run0 : Option (Grid 12) := box11156_12_gram45_run0Rows.map Grid.ofRows
private theorem box11156_12_gram45_run0_eq : (box11156_12_gram44_left.bind (run row11156Orientation.signs 32 0xb476b4a5b68565a4b854b873b34265212170321054ba5186b476b68551a4a164b873a64386438143b342726165212170518651a4a384a164879384937263a6438643814371433240a3849764936484937463706365436043a3414031)) = box11156_12_gram45_run0 := by decide +kernel

private def box11156_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram45_run0.bind (run row11156Orientation.signs 14 0xb476b4a5b68565a4b854b873b34265212170321054ba5186b476b685))).map Grid.toRows)
private def box11156_12_gram45_run32 : Option (Grid 12) := box11156_12_gram45_run32Rows.map Grid.ofRows
private theorem box11156_12_gram45_run32_eq : (box11156_12_gram45_run0.bind (run row11156Orientation.signs 14 0xb476b4a5b68565a4b854b873b34265212170321054ba5186b476b685)) = box11156_12_gram45_run32 := by decide +kernel

private theorem box11156_12_gram45_run : box11156_12_gram44_left.bind (run row11156Orientation.signs 46 0xb476b4a5b68565a4b854b873b34265212170321054ba5186b476b68551a4a164b873a64386438143b342726165212170518651a4a384a164879384937263a6438643814371433240a3849764936484937463706365436043a3414031) = box11156_12_gram45_run32 :=
  run_from_eq row11156Orientation.signs 32 14 0xb476b4a5b68565a4b854b873b34265212170321054ba5186b476b68551a4a164b873a64386438143b342726165212170518651a4a384a164879384937263a6438643814371433240a3849764936484937463706365436043a3414031 box11156_12_gram45_run0_eq (box11156_12_gram45_run32_eq)

def box11156_12_gram45 : Tree 12 := .close 46 0xb476b4a5b68565a4b854b873b34265212170321054ba5186b476b68551a4a164b873a64386438143b342726165212170518651a4a384a164879384937263a6438643814371433240a3849764936484937463706365436043a3414031
private theorem box11156_12_gram45_checked : box11156_12_gram45.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box11156_12_gram45_run (by decide +kernel)

private def box11156_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram44_right.bind (run row11156Orientation.signs 32 0x21b7b1a6b176b2a5b685a254b873b673876372638643a243b3426521217072603240b1a6b4a551a4a16484935463716351637063a643654361436043a3414031))).map Grid.toRows)
private def box11156_12_gram46_run0 : Option (Grid 12) := box11156_12_gram46_run0Rows.map Grid.ofRows
private theorem box11156_12_gram46_run0_eq : (box11156_12_gram44_right.bind (run row11156Orientation.signs 32 0x21b7b1a6b176b2a5b685a254b873b673876372638643a243b3426521217072603240b1a6b4a551a4a16484935463716351637063a643654361436043a3414031)) = box11156_12_gram46_run0 := by decide +kernel

private theorem box11156_12_gram46_run : box11156_12_gram44_right.bind (run row11156Orientation.signs 32 0x21b7b1a6b176b2a5b685a254b873b673876372638643a243b3426521217072603240b1a6b4a551a4a16484935463716351637063a643654361436043a3414031) = box11156_12_gram46_run0 :=
  box11156_12_gram46_run0_eq

def box11156_12_gram46 : Tree 12 := .close 32 0x21b7b1a6b176b2a5b685a254b873b673876372638643a243b3426521217072603240b1a6b4a551a4a16484935463716351637063a643654361436043a3414031
private theorem box11156_12_gram46_checked : box11156_12_gram46.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box11156_12_gram46_run (by decide +kernel)

def box11156_12_gram44 : Tree 12 := .split 11 0x72618790619491439043b4a597649364546370636043 3 4 (31465304003503) box11156_12_gram45 box11156_12_gram46
private theorem box11156_12_gram44_checked : box11156_12_gram44.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box11156_12_gram44_run box11156_12_gram44_left_eq box11156_12_gram44_right_eq box11156_12_gram45_checked box11156_12_gram46_checked

def box11156_12_gram40 : Tree 12 := .split 7 0xa398a364a6749364746374314031 3 6 (96578230491721) box11156_12_gram41 box11156_12_gram44
private theorem box11156_12_gram40_checked : box11156_12_gram40.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram39_left = true :=
  Tree.checkToFrom_split_eq box11156_12_gram40_run box11156_12_gram40_left_eq box11156_12_gram40_right_eq box11156_12_gram41_checked box11156_12_gram44_checked

private def box11156_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram39_right.bind (run row11156Orientation.signs 18 0x32b7b2a5a254a243a3987263b342a3403240a097b4a593645463706390436043a3414031))).map Grid.toRows)
private def box11156_12_gram47_run0 : Option (Grid 12) := box11156_12_gram47_run0Rows.map Grid.ofRows
private theorem box11156_12_gram47_run0_eq : (box11156_12_gram39_right.bind (run row11156Orientation.signs 18 0x32b7b2a5a254a243a3987263b342a3403240a097b4a593645463706390436043a3414031)) = box11156_12_gram47_run0 := by decide +kernel

private theorem box11156_12_gram47_run : box11156_12_gram39_right.bind (run row11156Orientation.signs 18 0x32b7b2a5a254a243a3987263b342a3403240a097b4a593645463706390436043a3414031) = box11156_12_gram47_run0 :=
  box11156_12_gram47_run0_eq

def box11156_12_gram47 : Tree 12 := .close 18 0x32b7b2a5a254a243a3987263b342a3403240a097b4a593645463706390436043a3414031
private theorem box11156_12_gram47_checked : box11156_12_gram47.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box11156_12_gram47_run (by decide +kernel)

def box11156_12_gram39 : Tree 12 := .split 2 0x93647163 3 4 (36342446522549) box11156_12_gram40 box11156_12_gram47
private theorem box11156_12_gram39_checked : box11156_12_gram39.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram38_left = true :=
  Tree.checkToFrom_split_eq box11156_12_gram39_run box11156_12_gram39_left_eq box11156_12_gram39_right_eq box11156_12_gram40_checked box11156_12_gram47_checked

private theorem box11156_12_gram48_run : box11156_12_gram38_right.bind (run row11156Orientation.signs 0 0x0) = box11156_12_gram38_right :=
  run_from_zero row11156Orientation.signs 0 box11156_12_gram38_right

private def box11156_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram38_right 0 0 3 4 (36342446522549) false).map Grid.toRows)
private def box11156_12_gram48_left : Option (Grid 12) := box11156_12_gram48_leftRows.map Grid.ofRows
private theorem box11156_12_gram48_left_eq : splitChild? row11156Orientation.signs box11156_12_gram38_right 0 0 3 4 (36342446522549) false = box11156_12_gram48_left := by decide +kernel

private def box11156_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram38_right 0 0 3 4 (36342446522549) true).map Grid.toRows)
private def box11156_12_gram48_right : Option (Grid 12) := box11156_12_gram48_rightRows.map Grid.ofRows
private theorem box11156_12_gram48_right_eq : splitChild? row11156Orientation.signs box11156_12_gram38_right 0 0 3 4 (36342446522549) true = box11156_12_gram48_right := by decide +kernel

private def box11156_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram48_left.bind (run row11156Orientation.signs 16 0x72633210a398a3642140a097a674a76493647463706390436043a34174314031))).map Grid.toRows)
private def box11156_12_gram49_run0 : Option (Grid 12) := box11156_12_gram49_run0Rows.map Grid.ofRows
private theorem box11156_12_gram49_run0_eq : (box11156_12_gram48_left.bind (run row11156Orientation.signs 16 0x72633210a398a3642140a097a674a76493647463706390436043a34174314031)) = box11156_12_gram49_run0 := by decide +kernel

private theorem box11156_12_gram49_run : box11156_12_gram48_left.bind (run row11156Orientation.signs 16 0x72633210a398a3642140a097a674a76493647463706390436043a34174314031) = box11156_12_gram49_run0 :=
  box11156_12_gram49_run0_eq

private def box11156_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram49_run0 0 0 3 6 (107345933415915) false).map Grid.toRows)
private def box11156_12_gram49_left : Option (Grid 12) := box11156_12_gram49_leftRows.map Grid.ofRows
private theorem box11156_12_gram49_left_eq : splitChild? row11156Orientation.signs box11156_12_gram49_run0 0 0 3 6 (107345933415915) false = box11156_12_gram49_left := by decide +kernel

private def box11156_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram49_run0 0 0 3 6 (107345933415915) true).map Grid.toRows)
private def box11156_12_gram49_right : Option (Grid 12) := box11156_12_gram49_rightRows.map Grid.ofRows
private theorem box11156_12_gram49_right_eq : splitChild? row11156Orientation.signs box11156_12_gram49_run0 0 0 3 6 (107345933415915) true = box11156_12_gram49_right := by decide +kernel

private def box11156_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram49_left.bind (run row11156Orientation.signs 28 0x2170726332102170a164879387637263864372613261879032106194a384a0848493914390432170b4a597649364746354637063a6436043))).map Grid.toRows)
private def box11156_12_gram50_run0 : Option (Grid 12) := box11156_12_gram50_run0Rows.map Grid.ofRows
private theorem box11156_12_gram50_run0_eq : (box11156_12_gram49_left.bind (run row11156Orientation.signs 28 0x2170726332102170a164879387637263864372613261879032106194a384a0848493914390432170b4a597649364746354637063a6436043)) = box11156_12_gram50_run0 := by decide +kernel

private theorem box11156_12_gram50_run : box11156_12_gram49_left.bind (run row11156Orientation.signs 28 0x2170726332102170a164879387637263864372613261879032106194a384a0848493914390432170b4a597649364746354637063a6436043) = box11156_12_gram50_run0 :=
  box11156_12_gram50_run0_eq

private def box11156_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram50_run0 0 0 3 4 (31465304003503) false).map Grid.toRows)
private def box11156_12_gram50_left : Option (Grid 12) := box11156_12_gram50_leftRows.map Grid.ofRows
private theorem box11156_12_gram50_left_eq : splitChild? row11156Orientation.signs box11156_12_gram50_run0 0 0 3 4 (31465304003503) false = box11156_12_gram50_left := by decide +kernel

private def box11156_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram50_run0 0 0 3 4 (31465304003503) true).map Grid.toRows)
private def box11156_12_gram50_right : Option (Grid 12) := box11156_12_gram50_rightRows.map Grid.ofRows
private theorem box11156_12_gram50_right_eq : splitChild? row11156Orientation.signs box11156_12_gram50_run0 0 0 3 4 (31465304003503) true = box11156_12_gram50_right := by decide +kernel

private def box11156_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram50_left.bind (run row11156Orientation.signs 32 0xb472b432324042b7b376b4a5b2a5b685b485b674a2548493b873876372638643a2433261a34054bab476b685a38493648493b8737463864365436143a043b342a34140313210))).map Grid.toRows)
private def box11156_12_gram51_run0 : Option (Grid 12) := box11156_12_gram51_run0Rows.map Grid.ofRows
private theorem box11156_12_gram51_run0_eq : (box11156_12_gram50_left.bind (run row11156Orientation.signs 32 0xb472b432324042b7b376b4a5b2a5b685b485b674a2548493b873876372638643a2433261a34054bab476b685a38493648493b8737463864365436143a043b342a34140313210)) = box11156_12_gram51_run0 := by decide +kernel

private def box11156_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram51_run0.bind (run row11156Orientation.signs 3 0xb472b4323240))).map Grid.toRows)
private def box11156_12_gram51_run32 : Option (Grid 12) := box11156_12_gram51_run32Rows.map Grid.ofRows
private theorem box11156_12_gram51_run32_eq : (box11156_12_gram51_run0.bind (run row11156Orientation.signs 3 0xb472b4323240)) = box11156_12_gram51_run32 := by decide +kernel

private theorem box11156_12_gram51_run : box11156_12_gram50_left.bind (run row11156Orientation.signs 35 0xb472b432324042b7b376b4a5b2a5b685b485b674a2548493b873876372638643a2433261a34054bab476b685a38493648493b8737463864365436143a043b342a34140313210) = box11156_12_gram51_run32 :=
  run_from_eq row11156Orientation.signs 32 3 0xb472b432324042b7b376b4a5b2a5b685b485b674a2548493b873876372638643a2433261a34054bab476b685a38493648493b8737463864365436143a043b342a34140313210 box11156_12_gram51_run0_eq (box11156_12_gram51_run32_eq)

def box11156_12_gram51 : Tree 12 := .close 35 0xb472b432324042b7b376b4a5b2a5b685b485b674a2548493b873876372638643a2433261a34054bab476b685a38493648493b8737463864365436143a043b342a34140313210
private theorem box11156_12_gram51_checked : box11156_12_gram51.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram50_left = true :=
  Tree.checkToFrom_close_eq box11156_12_gram51_run (by decide +kernel)

private def box11156_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram50_right.bind (run row11156Orientation.signs 22 0xb2a5b274a25472634263a243324054bab476b4a5b685a3848493b87387637463546386436543b342a3414031))).map Grid.toRows)
private def box11156_12_gram52_run0 : Option (Grid 12) := box11156_12_gram52_run0Rows.map Grid.ofRows
private theorem box11156_12_gram52_run0_eq : (box11156_12_gram50_right.bind (run row11156Orientation.signs 22 0xb2a5b274a25472634263a243324054bab476b4a5b685a3848493b87387637463546386436543b342a3414031)) = box11156_12_gram52_run0 := by decide +kernel

private theorem box11156_12_gram52_run : box11156_12_gram50_right.bind (run row11156Orientation.signs 22 0xb2a5b274a25472634263a243324054bab476b4a5b685a3848493b87387637463546386436543b342a3414031) = box11156_12_gram52_run0 :=
  box11156_12_gram52_run0_eq

def box11156_12_gram52 : Tree 12 := .close 22 0xb2a5b274a25472634263a243324054bab476b4a5b685a3848493b87387637463546386436543b342a3414031
private theorem box11156_12_gram52_checked : box11156_12_gram52.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box11156_12_gram52_run (by decide +kernel)

def box11156_12_gram50 : Tree 12 := .split 28 0x2170726332102170a164879387637263864372613261879032106194a384a0848493914390432170b4a597649364746354637063a6436043 3 4 (31465304003503) box11156_12_gram51 box11156_12_gram52
private theorem box11156_12_gram50_checked : box11156_12_gram50.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box11156_12_gram50_run box11156_12_gram50_left_eq box11156_12_gram50_right_eq box11156_12_gram51_checked box11156_12_gram52_checked

private def box11156_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram49_right.bind (run row11156Orientation.signs 32 0xb172b142b1322170324042b7b376b4a5b2a5a254b67372634263a243b342b142321054bab476b376b6857183b873b673b342217032108793876372638643814372618790217032106194a384849372639143904321703210b4a5976493643264746354637063654360432170))).map Grid.toRows)
private def box11156_12_gram53_run0 : Option (Grid 12) := box11156_12_gram53_run0Rows.map Grid.ofRows
private theorem box11156_12_gram53_run0_eq : (box11156_12_gram49_right.bind (run row11156Orientation.signs 32 0xb172b142b1322170324042b7b376b4a5b2a5a254b67372634263a243b342b142321054bab476b376b6857183b873b673b342217032108793876372638643814372618790217032106194a384849372639143904321703210b4a5976493643264746354637063654360432170)) = box11156_12_gram53_run0 := by decide +kernel

private def box11156_12_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram53_run0.bind (run row11156Orientation.signs 22 0xb172b142b1322170324042b7b376b4a5b2a5a254b67372634263a243b342b142321054bab476b376b6857183))).map Grid.toRows)
private def box11156_12_gram53_run32 : Option (Grid 12) := box11156_12_gram53_run32Rows.map Grid.ofRows
private theorem box11156_12_gram53_run32_eq : (box11156_12_gram53_run0.bind (run row11156Orientation.signs 22 0xb172b142b1322170324042b7b376b4a5b2a5a254b67372634263a243b342b142321054bab476b376b6857183)) = box11156_12_gram53_run32 := by decide +kernel

private theorem box11156_12_gram53_run : box11156_12_gram49_right.bind (run row11156Orientation.signs 54 0xb172b142b1322170324042b7b376b4a5b2a5a254b67372634263a243b342b142321054bab476b376b6857183b873b673b342217032108793876372638643814372618790217032106194a384849372639143904321703210b4a5976493643264746354637063654360432170) = box11156_12_gram53_run32 :=
  run_from_eq row11156Orientation.signs 32 22 0xb172b142b1322170324042b7b376b4a5b2a5a254b67372634263a243b342b142321054bab476b376b6857183b873b673b342217032108793876372638643814372618790217032106194a384849372639143904321703210b4a5976493643264746354637063654360432170 box11156_12_gram53_run0_eq (box11156_12_gram53_run32_eq)

def box11156_12_gram53 : Tree 12 := .close 54 0xb172b142b1322170324042b7b376b4a5b2a5a254b67372634263a243b342b142321054bab476b376b6857183b873b673b342217032108793876372638643814372618790217032106194a384849372639143904321703210b4a5976493643264746354637063654360432170
private theorem box11156_12_gram53_checked : box11156_12_gram53.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box11156_12_gram53_run (by decide +kernel)

def box11156_12_gram49 : Tree 12 := .split 16 0x72633210a398a3642140a097a674a76493647463706390436043a34174314031 3 6 (107345933415915) box11156_12_gram50 box11156_12_gram53
private theorem box11156_12_gram49_checked : box11156_12_gram49.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram48_left = true :=
  Tree.checkToFrom_split_eq box11156_12_gram49_run box11156_12_gram49_left_eq box11156_12_gram49_right_eq box11156_12_gram50_checked box11156_12_gram53_checked

private def box11156_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram48_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031))).map Grid.toRows)
private def box11156_12_gram54_run0 : Option (Grid 12) := box11156_12_gram54_run0Rows.map Grid.ofRows
private theorem box11156_12_gram54_run0_eq : (box11156_12_gram48_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031)) = box11156_12_gram54_run0 := by decide +kernel

private theorem box11156_12_gram54_run : box11156_12_gram48_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031) = box11156_12_gram54_run0 :=
  box11156_12_gram54_run0_eq

def box11156_12_gram54 : Tree 12 := .close 7 0x32b77263b3423240b4a554634031
private theorem box11156_12_gram54_checked : box11156_12_gram54.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box11156_12_gram54_run (by decide +kernel)

def box11156_12_gram48 : Tree 12 := .split 0 0x0 3 4 (36342446522549) box11156_12_gram49 box11156_12_gram54
private theorem box11156_12_gram48_checked : box11156_12_gram48.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram38_right = true :=
  Tree.checkToFrom_split_eq box11156_12_gram48_run box11156_12_gram48_left_eq box11156_12_gram48_right_eq box11156_12_gram49_checked box11156_12_gram54_checked

def box11156_12_gram38 : Tree 12 := .split 2 0x90414031 3 6 (101962081953818) box11156_12_gram39 box11156_12_gram48
private theorem box11156_12_gram38_checked : box11156_12_gram38.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram37_left = true :=
  Tree.checkToFrom_split_eq box11156_12_gram38_run box11156_12_gram38_left_eq box11156_12_gram38_right_eq box11156_12_gram39_checked box11156_12_gram48_checked

private def box11156_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram37_right.bind (run row11156Orientation.signs 21 0x43b2b37243627261213032b7b376b4a5b6737263b342b632324054ba4263b342b4323240b4a554634031))).map Grid.toRows)
private def box11156_12_gram55_run0 : Option (Grid 12) := box11156_12_gram55_run0Rows.map Grid.ofRows
private theorem box11156_12_gram55_run0_eq : (box11156_12_gram37_right.bind (run row11156Orientation.signs 21 0x43b2b37243627261213032b7b376b4a5b6737263b342b632324054ba4263b342b4323240b4a554634031)) = box11156_12_gram55_run0 := by decide +kernel

private theorem box11156_12_gram55_run : box11156_12_gram37_right.bind (run row11156Orientation.signs 21 0x43b2b37243627261213032b7b376b4a5b6737263b342b632324054ba4263b342b4323240b4a554634031) = box11156_12_gram55_run0 :=
  box11156_12_gram55_run0_eq

def box11156_12_gram55 : Tree 12 := .close 21 0x43b2b37243627261213032b7b376b4a5b6737263b342b632324054ba4263b342b4323240b4a554634031
private theorem box11156_12_gram55_checked : box11156_12_gram55.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box11156_12_gram55_run (by decide +kernel)

def box11156_12_gram37 : Tree 12 := .split 0 0x0 3 4 (46096731560641) box11156_12_gram38 box11156_12_gram55
theorem box11156_12_gram37_checked : box11156_12_gram37.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box11156_12_gram37_run box11156_12_gram37_left_eq box11156_12_gram37_right_eq box11156_12_gram38_checked box11156_12_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
