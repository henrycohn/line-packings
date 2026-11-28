module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box12.Bounds

/-! # Gram checks for row 12269 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12269_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram1_right.bind (run row12269Orientation.signs 16 0xa671321061322130321021303210213032102130321021306120321060322130))).map Grid.toRows)
private def box12269_12_gram43_run0 : Option (Grid 12) := box12269_12_gram43_run0Rows.map Grid.ofRows
private theorem box12269_12_gram43_run0_eq : (box12269_12_gram1_right.bind (run row12269Orientation.signs 16 0xa671321061322130321021303210213032102130321021306120321060322130)) = box12269_12_gram43_run0 := by decide +kernel

private theorem box12269_12_gram43_run : box12269_12_gram1_right.bind (run row12269Orientation.signs 16 0xa671321061322130321021303210213032102130321021306120321060322130) = box12269_12_gram43_run0 :=
  box12269_12_gram43_run0_eq

private def box12269_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram43_run0 0 0 2 8 (-86164829112313) false).map Grid.toRows)
private def box12269_12_gram43_left : Option (Grid 12) := box12269_12_gram43_leftRows.map Grid.ofRows
private theorem box12269_12_gram43_left_eq : splitChild? row12269Orientation.signs box12269_12_gram43_run0 0 0 2 8 (-86164829112313) false = box12269_12_gram43_left := by decide +kernel

private def box12269_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram43_run0 0 0 2 8 (-86164829112313) true).map Grid.toRows)
private def box12269_12_gram43_right : Option (Grid 12) := box12269_12_gram43_rightRows.map Grid.ofRows
private theorem box12269_12_gram43_right_eq : splitChild? row12269Orientation.signs box12269_12_gram43_run0 0 0 2 8 (-86164829112313) true = box12269_12_gram43_right := by decide +kernel

private def box12269_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram43_left.bind (run row12269Orientation.signs 24 0xb65292b172b1b285a2b582b5b285b182813282b5b285658282b5b28582b5b28582b5b285b183b38282b5b28581328231))).map Grid.toRows)
private def box12269_12_gram44_run0 : Option (Grid 12) := box12269_12_gram44_run0Rows.map Grid.ofRows
private theorem box12269_12_gram44_run0_eq : (box12269_12_gram43_left.bind (run row12269Orientation.signs 24 0xb65292b172b1b285a2b582b5b285b182813282b5b285658282b5b28582b5b28582b5b285b183b38282b5b28581328231)) = box12269_12_gram44_run0 := by decide +kernel

private theorem box12269_12_gram44_run : box12269_12_gram43_left.bind (run row12269Orientation.signs 24 0xb65292b172b1b285a2b582b5b285b182813282b5b285658282b5b28582b5b28582b5b285b183b38282b5b28581328231) = box12269_12_gram44_run0 :=
  box12269_12_gram44_run0_eq

private def box12269_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram44_run0 0 0 3 6 (72088758595503) false).map Grid.toRows)
private def box12269_12_gram44_left : Option (Grid 12) := box12269_12_gram44_leftRows.map Grid.ofRows
private theorem box12269_12_gram44_left_eq : splitChild? row12269Orientation.signs box12269_12_gram44_run0 0 0 3 6 (72088758595503) false = box12269_12_gram44_left := by decide +kernel

private def box12269_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram44_run0 0 0 3 6 (72088758595503) true).map Grid.toRows)
private def box12269_12_gram44_right : Option (Grid 12) := box12269_12_gram44_rightRows.map Grid.ofRows
private theorem box12269_12_gram44_right_eq : splitChild? row12269Orientation.signs box12269_12_gram44_run0 0 0 3 6 (72088758595503) true = box12269_12_gram44_right := by decide +kernel

private def box12269_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram44_left.bind (run row12269Orientation.signs 3 0xa671b6326132))).map Grid.toRows)
private def box12269_12_gram45_run0 : Option (Grid 12) := box12269_12_gram45_run0Rows.map Grid.ofRows
private theorem box12269_12_gram45_run0_eq : (box12269_12_gram44_left.bind (run row12269Orientation.signs 3 0xa671b6326132)) = box12269_12_gram45_run0 := by decide +kernel

private theorem box12269_12_gram45_run : box12269_12_gram44_left.bind (run row12269Orientation.signs 3 0xa671b6326132) = box12269_12_gram45_run0 :=
  box12269_12_gram45_run0_eq

private def box12269_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram45_run0 0 0 3 6 (49338460039980) false).map Grid.toRows)
private def box12269_12_gram45_left : Option (Grid 12) := box12269_12_gram45_leftRows.map Grid.ofRows
private theorem box12269_12_gram45_left_eq : splitChild? row12269Orientation.signs box12269_12_gram45_run0 0 0 3 6 (49338460039980) false = box12269_12_gram45_left := by decide +kernel

private def box12269_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram45_run0 0 0 3 6 (49338460039980) true).map Grid.toRows)
private def box12269_12_gram45_right : Option (Grid 12) := box12269_12_gram45_rightRows.map Grid.ofRows
private theorem box12269_12_gram45_right_eq : splitChild? row12269Orientation.signs box12269_12_gram45_run0 0 0 3 6 (49338460039980) true = box12269_12_gram45_right := by decide +kernel

private def box12269_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram45_left.bind (run row12269Orientation.signs 7 0x4210a19491b2a671927672636132))).map Grid.toRows)
private def box12269_12_gram46_run0 : Option (Grid 12) := box12269_12_gram46_run0Rows.map Grid.ofRows
private theorem box12269_12_gram46_run0_eq : (box12269_12_gram45_left.bind (run row12269Orientation.signs 7 0x4210a19491b2a671927672636132)) = box12269_12_gram46_run0 := by decide +kernel

private theorem box12269_12_gram46_run : box12269_12_gram45_left.bind (run row12269Orientation.signs 7 0x4210a19491b2a671927672636132) = box12269_12_gram46_run0 :=
  box12269_12_gram46_run0_eq

private def box12269_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram46_run0 0 0 3 6 (37963310762219) false).map Grid.toRows)
private def box12269_12_gram46_left : Option (Grid 12) := box12269_12_gram46_leftRows.map Grid.ofRows
private theorem box12269_12_gram46_left_eq : splitChild? row12269Orientation.signs box12269_12_gram46_run0 0 0 3 6 (37963310762219) false = box12269_12_gram46_left := by decide +kernel

private def box12269_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram46_run0 0 0 3 6 (37963310762219) true).map Grid.toRows)
private def box12269_12_gram46_right : Option (Grid 12) := box12269_12_gram46_rightRows.map Grid.ofRows
private theorem box12269_12_gram46_right_eq : splitChild? row12269Orientation.signs box12269_12_gram46_run0 0 0 3 6 (37963310762219) true = box12269_12_gram46_right := by decide +kernel

private def box12269_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram46_left.bind (run row12269Orientation.signs 14 0x61946430403143214296439164b991b2927697637263936261326032))).map Grid.toRows)
private def box12269_12_gram47_run0 : Option (Grid 12) := box12269_12_gram47_run0Rows.map Grid.ofRows
private theorem box12269_12_gram47_run0_eq : (box12269_12_gram46_left.bind (run row12269Orientation.signs 14 0x61946430403143214296439164b991b2927697637263936261326032)) = box12269_12_gram47_run0 := by decide +kernel

private theorem box12269_12_gram47_run : box12269_12_gram46_left.bind (run row12269Orientation.signs 14 0x61946430403143214296439164b991b2927697637263936261326032) = box12269_12_gram47_run0 :=
  box12269_12_gram47_run0_eq

def box12269_12_gram47 : Tree 12 := .close 14 0x61946430403143214296439164b991b2927697637263936261326032
private theorem box12269_12_gram47_checked : box12269_12_gram47.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram46_left = true :=
  Tree.checkToFrom_close_eq box12269_12_gram47_run (by decide +kernel)

private def box12269_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram46_right.bind (run row12269Orientation.signs 29 0xb1a7b19691a4a194a9b2b98292b1a271a941b72192b6a1b291b2b1a2b6a7a276a194a671a941b721a1b291b2b1a27132a27692767263b6326132))).map Grid.toRows)
private def box12269_12_gram48_run0 : Option (Grid 12) := box12269_12_gram48_run0Rows.map Grid.ofRows
private theorem box12269_12_gram48_run0_eq : (box12269_12_gram46_right.bind (run row12269Orientation.signs 29 0xb1a7b19691a4a194a9b2b98292b1a271a941b72192b6a1b291b2b1a2b6a7a276a194a671a941b721a1b291b2b1a27132a27692767263b6326132)) = box12269_12_gram48_run0 := by decide +kernel

private theorem box12269_12_gram48_run : box12269_12_gram46_right.bind (run row12269Orientation.signs 29 0xb1a7b19691a4a194a9b2b98292b1a271a941b72192b6a1b291b2b1a2b6a7a276a194a671a941b721a1b291b2b1a27132a27692767263b6326132) = box12269_12_gram48_run0 :=
  box12269_12_gram48_run0_eq

def box12269_12_gram48 : Tree 12 := .close 29 0xb1a7b19691a4a194a9b2b98292b1a271a941b72192b6a1b291b2b1a2b6a7a276a194a671a941b721a1b291b2b1a27132a27692767263b6326132
private theorem box12269_12_gram48_checked : box12269_12_gram48.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram46_right = true :=
  Tree.checkToFrom_close_eq box12269_12_gram48_run (by decide +kernel)

def box12269_12_gram46 : Tree 12 := .split 7 0x4210a19491b2a671927672636132 3 6 (37963310762219) box12269_12_gram47 box12269_12_gram48
private theorem box12269_12_gram46_checked : box12269_12_gram46.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram45_left = true :=
  Tree.checkToFrom_split_eq box12269_12_gram46_run box12269_12_gram46_left_eq box12269_12_gram46_right_eq box12269_12_gram47_checked box12269_12_gram48_checked

private def box12269_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram45_right.bind (run row12269Orientation.signs 32 0x91a4a9b2a1b291b2b1a2b98292b6a276a2b5a19492b172b1a671a941a5b8b6a7a194a8b2a1b291b2b13292b1a671a271b72192b6a276a8b5a194b183816386b2a5b2a1b291b2b36292b1a671a271b6a7a276a194b183a1b291b2b362a671a271b721b6a7a276a1b27132a671a271b721a2767263b6326132))).map Grid.toRows)
private def box12269_12_gram49_run0 : Option (Grid 12) := box12269_12_gram49_run0Rows.map Grid.ofRows
private theorem box12269_12_gram49_run0_eq : (box12269_12_gram45_right.bind (run row12269Orientation.signs 32 0x91a4a9b2a1b291b2b1a2b98292b6a276a2b5a19492b172b1a671a941a5b8b6a7a194a8b2a1b291b2b13292b1a671a271b72192b6a276a8b5a194b183816386b2a5b2a1b291b2b36292b1a671a271b6a7a276a194b183a1b291b2b362a671a271b721b6a7a276a1b27132a671a271b721a2767263b6326132)) = box12269_12_gram49_run0 := by decide +kernel

private def box12269_12_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram49_run0.bind (run row12269Orientation.signs 28 0x91a4a9b2a1b291b2b1a2b98292b6a276a2b5a19492b172b1a671a941a5b8b6a7a194a8b2a1b291b2b13292b1a671a271b72192b6a276a8b5))).map Grid.toRows)
private def box12269_12_gram49_run32 : Option (Grid 12) := box12269_12_gram49_run32Rows.map Grid.ofRows
private theorem box12269_12_gram49_run32_eq : (box12269_12_gram49_run0.bind (run row12269Orientation.signs 28 0x91a4a9b2a1b291b2b1a2b98292b6a276a2b5a19492b172b1a671a941a5b8b6a7a194a8b2a1b291b2b13292b1a671a271b72192b6a276a8b5)) = box12269_12_gram49_run32 := by decide +kernel

private theorem box12269_12_gram49_run : box12269_12_gram45_right.bind (run row12269Orientation.signs 60 0x91a4a9b2a1b291b2b1a2b98292b6a276a2b5a19492b172b1a671a941a5b8b6a7a194a8b2a1b291b2b13292b1a671a271b72192b6a276a8b5a194b183816386b2a5b2a1b291b2b36292b1a671a271b6a7a276a194b183a1b291b2b362a671a271b721b6a7a276a1b27132a671a271b721a2767263b6326132) = box12269_12_gram49_run32 :=
  run_from_eq row12269Orientation.signs 32 28 0x91a4a9b2a1b291b2b1a2b98292b6a276a2b5a19492b172b1a671a941a5b8b6a7a194a8b2a1b291b2b13292b1a671a271b72192b6a276a8b5a194b183816386b2a5b2a1b291b2b36292b1a671a271b6a7a276a194b183a1b291b2b362a671a271b721b6a7a276a1b27132a671a271b721a2767263b6326132 box12269_12_gram49_run0_eq (box12269_12_gram49_run32_eq)

def box12269_12_gram49 : Tree 12 := .close 60 0x91a4a9b2a1b291b2b1a2b98292b6a276a2b5a19492b172b1a671a941a5b8b6a7a194a8b2a1b291b2b13292b1a671a271b72192b6a276a8b5a194b183816386b2a5b2a1b291b2b36292b1a671a271b6a7a276a194b183a1b291b2b362a671a271b721b6a7a276a1b27132a671a271b721a2767263b6326132
private theorem box12269_12_gram49_checked : box12269_12_gram49.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box12269_12_gram49_run (by decide +kernel)

def box12269_12_gram45 : Tree 12 := .split 3 0xa671b6326132 3 6 (49338460039980) box12269_12_gram46 box12269_12_gram49
private theorem box12269_12_gram45_checked : box12269_12_gram45.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram44_left = true :=
  Tree.checkToFrom_split_eq box12269_12_gram45_run box12269_12_gram45_left_eq box12269_12_gram45_right_eq box12269_12_gram46_checked box12269_12_gram49_checked

private def box12269_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram44_right.bind (run row12269Orientation.signs 32 0xb17671b2b172b162b6327132613272b1b72163b7b6a772636372b362b162b632713272b1a671b721b6a7a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a194a1b291b2b162713292b172b1b721b6a7a276b162713272b1a671b721b6a7a1b27132a671b721b621a276b6857263658286326132))).map Grid.toRows)
private def box12269_12_gram50_run0 : Option (Grid 12) := box12269_12_gram50_run0Rows.map Grid.ofRows
private theorem box12269_12_gram50_run0_eq : (box12269_12_gram44_right.bind (run row12269Orientation.signs 32 0xb17671b2b172b162b6327132613272b1b72163b7b6a772636372b362b162b632713272b1a671b721b6a7a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a194a1b291b2b162713292b172b1b721b6a7a276b162713272b1a671b721b6a7a1b27132a671b721b621a276b6857263658286326132)) = box12269_12_gram50_run0 := by decide +kernel

private def box12269_12_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram50_run0.bind (run row12269Orientation.signs 32 0xb17671b2b172b162b6327132613272b1b72163b7b6a772636372b362b162b632713272b1a671b721b6a7a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1))).map Grid.toRows)
private def box12269_12_gram50_run32 : Option (Grid 12) := box12269_12_gram50_run32Rows.map Grid.ofRows
private theorem box12269_12_gram50_run32_eq : (box12269_12_gram50_run0.bind (run row12269Orientation.signs 32 0xb17671b2b172b162b6327132613272b1b72163b7b6a772636372b362b162b632713272b1a671b721b6a7a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1)) = box12269_12_gram50_run32 := by decide +kernel

private def box12269_12_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram50_run32.bind (run row12269Orientation.signs 20 0xb17671b2b172b162b6327132613272b1b72163b7b6a772636372b362b162b632713272b1a671b721))).map Grid.toRows)
private def box12269_12_gram50_run64 : Option (Grid 12) := box12269_12_gram50_run64Rows.map Grid.ofRows
private theorem box12269_12_gram50_run64_eq : (box12269_12_gram50_run32.bind (run row12269Orientation.signs 20 0xb17671b2b172b162b6327132613272b1b72163b7b6a772636372b362b162b632713272b1a671b721)) = box12269_12_gram50_run64 := by decide +kernel

private theorem box12269_12_gram50_run : box12269_12_gram44_right.bind (run row12269Orientation.signs 84 0xb17671b2b172b162b6327132613272b1b72163b7b6a772636372b362b162b632713272b1a671b721b6a7a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a194a1b291b2b162713292b172b1b721b6a7a276b162713272b1a671b721b6a7a1b27132a671b721b621a276b6857263658286326132) = box12269_12_gram50_run64 :=
  run_from_eq row12269Orientation.signs 32 52 0xb17671b2b172b162b6327132613272b1b72163b7b6a772636372b362b162b632713272b1a671b721b6a7a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a194a1b291b2b162713292b172b1b721b6a7a276b162713272b1a671b721b6a7a1b27132a671b721b621a276b6857263658286326132 box12269_12_gram50_run0_eq (run_from_eq row12269Orientation.signs 32 20 0xb17671b2b172b162b6327132613272b1b72163b7b6a772636372b362b162b632713272b1a671b721b6a7a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1 box12269_12_gram50_run32_eq (box12269_12_gram50_run64_eq))

def box12269_12_gram50 : Tree 12 := .close 84 0xb17671b2b172b162b6327132613272b1b72163b7b6a772636372b362b162b632713272b1a671b721b6a7a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a1b2b162713272b1a671a271b721b6a7a276a194a1b291b2b162713292b172b1b721b6a7a276b162713272b1a671b721b6a7a1b27132a671b721b621a276b6857263658286326132
private theorem box12269_12_gram50_checked : box12269_12_gram50.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box12269_12_gram50_run (by decide +kernel)

def box12269_12_gram44 : Tree 12 := .split 24 0xb65292b172b1b285a2b582b5b285b182813282b5b285658282b5b28582b5b28582b5b285b183b38282b5b28581328231 3 6 (72088758595503) box12269_12_gram45 box12269_12_gram50
private theorem box12269_12_gram44_checked : box12269_12_gram44.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram43_left = true :=
  Tree.checkToFrom_split_eq box12269_12_gram44_run box12269_12_gram44_left_eq box12269_12_gram44_right_eq box12269_12_gram45_checked box12269_12_gram50_checked

private theorem box12269_12_gram51_run : box12269_12_gram43_right.bind (run row12269Orientation.signs 0 0x0) = box12269_12_gram43_right :=
  run_from_zero row12269Orientation.signs 0 box12269_12_gram43_right

private def box12269_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram43_right 0 0 3 6 (72088758595503) false).map Grid.toRows)
private def box12269_12_gram51_left : Option (Grid 12) := box12269_12_gram51_leftRows.map Grid.ofRows
private theorem box12269_12_gram51_left_eq : splitChild? row12269Orientation.signs box12269_12_gram43_right 0 0 3 6 (72088758595503) false = box12269_12_gram51_left := by decide +kernel

private def box12269_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram43_right 0 0 3 6 (72088758595503) true).map Grid.toRows)
private def box12269_12_gram51_right : Option (Grid 12) := box12269_12_gram51_rightRows.map Grid.ofRows
private theorem box12269_12_gram51_right_eq : splitChild? row12269Orientation.signs box12269_12_gram43_right 0 0 3 6 (72088758595503) true = box12269_12_gram51_right := by decide +kernel

private def box12269_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram51_left.bind (run row12269Orientation.signs 3 0xa67165326132))).map Grid.toRows)
private def box12269_12_gram52_run0 : Option (Grid 12) := box12269_12_gram52_run0Rows.map Grid.ofRows
private theorem box12269_12_gram52_run0_eq : (box12269_12_gram51_left.bind (run row12269Orientation.signs 3 0xa67165326132)) = box12269_12_gram52_run0 := by decide +kernel

private theorem box12269_12_gram52_run : box12269_12_gram51_left.bind (run row12269Orientation.signs 3 0xa67165326132) = box12269_12_gram52_run0 :=
  box12269_12_gram52_run0_eq

private def box12269_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram52_run0 0 0 2 8 (-56376495298386) false).map Grid.toRows)
private def box12269_12_gram52_left : Option (Grid 12) := box12269_12_gram52_leftRows.map Grid.ofRows
private theorem box12269_12_gram52_left_eq : splitChild? row12269Orientation.signs box12269_12_gram52_run0 0 0 2 8 (-56376495298386) false = box12269_12_gram52_left := by decide +kernel

private def box12269_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram52_run0 0 0 2 8 (-56376495298386) true).map Grid.toRows)
private def box12269_12_gram52_right : Option (Grid 12) := box12269_12_gram52_rightRows.map Grid.ofRows
private theorem box12269_12_gram52_right_eq : splitChild? row12269Orientation.signs box12269_12_gram52_run0 0 0 2 8 (-56376495298386) true = box12269_12_gram52_right := by decide +kernel

private def box12269_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram52_left.bind (run row12269Orientation.signs 4 0xb685b28565828032))).map Grid.toRows)
private def box12269_12_gram53_run0 : Option (Grid 12) := box12269_12_gram53_run0Rows.map Grid.ofRows
private theorem box12269_12_gram53_run0_eq : (box12269_12_gram52_left.bind (run row12269Orientation.signs 4 0xb685b28565828032)) = box12269_12_gram53_run0 := by decide +kernel

private theorem box12269_12_gram53_run : box12269_12_gram52_left.bind (run row12269Orientation.signs 4 0xb685b28565828032) = box12269_12_gram53_run0 :=
  box12269_12_gram53_run0_eq

private def box12269_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram53_run0 0 0 3 6 (49338460039980) false).map Grid.toRows)
private def box12269_12_gram53_left : Option (Grid 12) := box12269_12_gram53_leftRows.map Grid.ofRows
private theorem box12269_12_gram53_left_eq : splitChild? row12269Orientation.signs box12269_12_gram53_run0 0 0 3 6 (49338460039980) false = box12269_12_gram53_left := by decide +kernel

private def box12269_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram53_run0 0 0 3 6 (49338460039980) true).map Grid.toRows)
private def box12269_12_gram53_right : Option (Grid 12) := box12269_12_gram53_rightRows.map Grid.ofRows
private theorem box12269_12_gram53_right_eq : splitChild? row12269Orientation.signs box12269_12_gram53_run0 0 0 3 6 (49338460039980) true = box12269_12_gram53_right := by decide +kernel

private def box12269_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram53_left.bind (run row12269Orientation.signs 11 0xb120a276b0525032a671927697637263506261326032))).map Grid.toRows)
private def box12269_12_gram54_run0 : Option (Grid 12) := box12269_12_gram54_run0Rows.map Grid.ofRows
private theorem box12269_12_gram54_run0_eq : (box12269_12_gram53_left.bind (run row12269Orientation.signs 11 0xb120a276b0525032a671927697637263506261326032)) = box12269_12_gram54_run0 := by decide +kernel

private theorem box12269_12_gram54_run : box12269_12_gram53_left.bind (run row12269Orientation.signs 11 0xb120a276b0525032a671927697637263506261326032) = box12269_12_gram54_run0 :=
  box12269_12_gram54_run0_eq

private def box12269_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram54_run0 0 0 2 8 (-71270662205350) false).map Grid.toRows)
private def box12269_12_gram54_left : Option (Grid 12) := box12269_12_gram54_leftRows.map Grid.ofRows
private theorem box12269_12_gram54_left_eq : splitChild? row12269Orientation.signs box12269_12_gram54_run0 0 0 2 8 (-71270662205350) false = box12269_12_gram54_left := by decide +kernel

private def box12269_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram54_run0 0 0 2 8 (-71270662205350) true).map Grid.toRows)
private def box12269_12_gram54_right : Option (Grid 12) := box12269_12_gram54_rightRows.map Grid.ofRows
private theorem box12269_12_gram54_right_eq : splitChild? row12269Orientation.signs box12269_12_gram54_run0 0 0 2 8 (-71270662205350) true = box12269_12_gram54_right := by decide +kernel

private def box12269_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram54_left.bind (run row12269Orientation.signs 19 0x61baa1b661a4a194a6b3b632a941a32164b9b6a7a1b2b382b632b721b321b285b18291828132))).map Grid.toRows)
private def box12269_12_gram55_run0 : Option (Grid 12) := box12269_12_gram55_run0Rows.map Grid.ofRows
private theorem box12269_12_gram55_run0_eq : (box12269_12_gram54_left.bind (run row12269Orientation.signs 19 0x61baa1b661a4a194a6b3b632a941a32164b9b6a7a1b2b382b632b721b321b285b18291828132)) = box12269_12_gram55_run0 := by decide +kernel

private theorem box12269_12_gram55_run : box12269_12_gram54_left.bind (run row12269Orientation.signs 19 0x61baa1b661a4a194a6b3b632a941a32164b9b6a7a1b2b382b632b721b321b285b18291828132) = box12269_12_gram55_run0 :=
  box12269_12_gram55_run0_eq

def box12269_12_gram55 : Tree 12 := .close 19 0x61baa1b661a4a194a6b3b632a941a32164b9b6a7a1b2b382b632b721b321b285b18291828132
private theorem box12269_12_gram55_checked : box12269_12_gram55.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram54_left = true :=
  Tree.checkToFrom_close_eq box12269_12_gram55_run (by decide +kernel)

private def box12269_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram54_right.bind (run row12269Orientation.signs 15 0x32a7a3b672969286b682b38263828632a2b1b285a194b182918286528132))).map Grid.toRows)
private def box12269_12_gram56_run0 : Option (Grid 12) := box12269_12_gram56_run0Rows.map Grid.ofRows
private theorem box12269_12_gram56_run0_eq : (box12269_12_gram54_right.bind (run row12269Orientation.signs 15 0x32a7a3b672969286b682b38263828632a2b1b285a194b182918286528132)) = box12269_12_gram56_run0 := by decide +kernel

private theorem box12269_12_gram56_run : box12269_12_gram54_right.bind (run row12269Orientation.signs 15 0x32a7a3b672969286b682b38263828632a2b1b285a194b182918286528132) = box12269_12_gram56_run0 :=
  box12269_12_gram56_run0_eq

def box12269_12_gram56 : Tree 12 := .close 15 0x32a7a3b672969286b682b38263828632a2b1b285a194b182918286528132
private theorem box12269_12_gram56_checked : box12269_12_gram56.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram54_right = true :=
  Tree.checkToFrom_close_eq box12269_12_gram56_run (by decide +kernel)

def box12269_12_gram54 : Tree 12 := .split 11 0xb120a276b0525032a671927697637263506261326032 2 8 (-71270662205350) box12269_12_gram55 box12269_12_gram56
private theorem box12269_12_gram54_checked : box12269_12_gram54.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram53_left = true :=
  Tree.checkToFrom_split_eq box12269_12_gram54_run box12269_12_gram54_left_eq box12269_12_gram54_right_eq box12269_12_gram55_checked box12269_12_gram56_checked

private def box12269_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram53_right.bind (run row12269Orientation.signs 32 0x21b992b6b19691a42183a9b2a1b281b2b1a292b1a251a521a5b8b6a792b6a194a8b291b2b1a292b1a271a941b721a8b7b6a792b6a276a19491b2b13292b1a671a941b7218721b6a792b6a194a1b291b2b362b13292b1b721b6a7a276b362b162a671b721b6a7a1b2b132a671b721a276a1b2b362b132a671b6a7a276a1b2b362a671b6a7a276a1b2a671a271b721b120a276a1b2b182b082b152b05271325132a67151209286a276b68587637263816350638652653261326032))).map Grid.toRows)
private def box12269_12_gram57_run0 : Option (Grid 12) := box12269_12_gram57_run0Rows.map Grid.ofRows
private theorem box12269_12_gram57_run0_eq : (box12269_12_gram53_right.bind (run row12269Orientation.signs 32 0x21b992b6b19691a42183a9b2a1b281b2b1a292b1a251a521a5b8b6a792b6a194a8b291b2b1a292b1a271a941b721a8b7b6a792b6a276a19491b2b13292b1a671a941b7218721b6a792b6a194a1b291b2b362b13292b1b721b6a7a276b362b162a671b721b6a7a1b2b132a671b721a276a1b2b362b132a671b6a7a276a1b2b362a671b6a7a276a1b2a671a271b721b120a276a1b2b182b082b152b05271325132a67151209286a276b68587637263816350638652653261326032)) = box12269_12_gram57_run0 := by decide +kernel

private def box12269_12_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram57_run0.bind (run row12269Orientation.signs 32 0x21b992b6b19691a42183a9b2a1b281b2b1a292b1a251a521a5b8b6a792b6a194a8b291b2b1a292b1a271a941b721a8b7b6a792b6a276a19491b2b13292b1a671a941b7218721b6a792b6a194a1b291b2b362b13292b1b721b6a7a276b362b162a671b721b6a7a1b2b132a671b721a276a1b2b362b132a671b6a7))).map Grid.toRows)
private def box12269_12_gram57_run32 : Option (Grid 12) := box12269_12_gram57_run32Rows.map Grid.ofRows
private theorem box12269_12_gram57_run32_eq : (box12269_12_gram57_run0.bind (run row12269Orientation.signs 32 0x21b992b6b19691a42183a9b2a1b281b2b1a292b1a251a521a5b8b6a792b6a194a8b291b2b1a292b1a271a941b721a8b7b6a792b6a276a19491b2b13292b1a671a941b7218721b6a792b6a194a1b291b2b362b13292b1b721b6a7a276b362b162a671b721b6a7a1b2b132a671b721a276a1b2b362b132a671b6a7)) = box12269_12_gram57_run32 := by decide +kernel

private def box12269_12_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram57_run32.bind (run row12269Orientation.signs 29 0x21b992b6b19691a42183a9b2a1b281b2b1a292b1a251a521a5b8b6a792b6a194a8b291b2b1a292b1a271a941b721a8b7b6a792b6a276a19491b2))).map Grid.toRows)
private def box12269_12_gram57_run64 : Option (Grid 12) := box12269_12_gram57_run64Rows.map Grid.ofRows
private theorem box12269_12_gram57_run64_eq : (box12269_12_gram57_run32.bind (run row12269Orientation.signs 29 0x21b992b6b19691a42183a9b2a1b281b2b1a292b1a251a521a5b8b6a792b6a194a8b291b2b1a292b1a271a941b721a8b7b6a792b6a276a19491b2)) = box12269_12_gram57_run64 := by decide +kernel

private theorem box12269_12_gram57_run : box12269_12_gram53_right.bind (run row12269Orientation.signs 93 0x21b992b6b19691a42183a9b2a1b281b2b1a292b1a251a521a5b8b6a792b6a194a8b291b2b1a292b1a271a941b721a8b7b6a792b6a276a19491b2b13292b1a671a941b7218721b6a792b6a194a1b291b2b362b13292b1b721b6a7a276b362b162a671b721b6a7a1b2b132a671b721a276a1b2b362b132a671b6a7a276a1b2b362a671b6a7a276a1b2a671a271b721b120a276a1b2b182b082b152b05271325132a67151209286a276b68587637263816350638652653261326032) = box12269_12_gram57_run64 :=
  run_from_eq row12269Orientation.signs 32 61 0x21b992b6b19691a42183a9b2a1b281b2b1a292b1a251a521a5b8b6a792b6a194a8b291b2b1a292b1a271a941b721a8b7b6a792b6a276a19491b2b13292b1a671a941b7218721b6a792b6a194a1b291b2b362b13292b1b721b6a7a276b362b162a671b721b6a7a1b2b132a671b721a276a1b2b362b132a671b6a7a276a1b2b362a671b6a7a276a1b2a671a271b721b120a276a1b2b182b082b152b05271325132a67151209286a276b68587637263816350638652653261326032 box12269_12_gram57_run0_eq (run_from_eq row12269Orientation.signs 32 29 0x21b992b6b19691a42183a9b2a1b281b2b1a292b1a251a521a5b8b6a792b6a194a8b291b2b1a292b1a271a941b721a8b7b6a792b6a276a19491b2b13292b1a671a941b7218721b6a792b6a194a1b291b2b362b13292b1b721b6a7a276b362b162a671b721b6a7a1b2b132a671b721a276a1b2b362b132a671b6a7 box12269_12_gram57_run32_eq (box12269_12_gram57_run64_eq))

def box12269_12_gram57 : Tree 12 := .close 93 0x21b992b6b19691a42183a9b2a1b281b2b1a292b1a251a521a5b8b6a792b6a194a8b291b2b1a292b1a271a941b721a8b7b6a792b6a276a19491b2b13292b1a671a941b7218721b6a792b6a194a1b291b2b362b13292b1b721b6a7a276b362b162a671b721b6a7a1b2b132a671b721a276a1b2b362b132a671b6a7a276a1b2b362a671b6a7a276a1b2a671a271b721b120a276a1b2b182b082b152b05271325132a67151209286a276b68587637263816350638652653261326032
private theorem box12269_12_gram57_checked : box12269_12_gram57.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram53_right = true :=
  Tree.checkToFrom_close_eq box12269_12_gram57_run (by decide +kernel)

def box12269_12_gram53 : Tree 12 := .split 4 0xb685b28565828032 3 6 (49338460039980) box12269_12_gram54 box12269_12_gram57
private theorem box12269_12_gram53_checked : box12269_12_gram53.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram52_left = true :=
  Tree.checkToFrom_split_eq box12269_12_gram53_run box12269_12_gram53_left_eq box12269_12_gram53_right_eq box12269_12_gram54_checked box12269_12_gram57_checked

private def box12269_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram52_right.bind (run row12269Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12269_12_gram58_run0 : Option (Grid 12) := box12269_12_gram58_run0Rows.map Grid.ofRows
private theorem box12269_12_gram58_run0_eq : (box12269_12_gram52_right.bind (run row12269Orientation.signs 2 0x86528632)) = box12269_12_gram58_run0 := by decide +kernel

private theorem box12269_12_gram58_run : box12269_12_gram52_right.bind (run row12269Orientation.signs 2 0x86528632) = box12269_12_gram58_run0 :=
  box12269_12_gram58_run0_eq

def box12269_12_gram58 : Tree 12 := .close 2 0x86528632
private theorem box12269_12_gram58_checked : box12269_12_gram58.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram52_right = true :=
  Tree.checkToFrom_close_eq box12269_12_gram58_run (by decide +kernel)

def box12269_12_gram52 : Tree 12 := .split 3 0xa67165326132 2 8 (-56376495298386) box12269_12_gram53 box12269_12_gram58
private theorem box12269_12_gram52_checked : box12269_12_gram52.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram51_left = true :=
  Tree.checkToFrom_split_eq box12269_12_gram52_run box12269_12_gram52_left_eq box12269_12_gram52_right_eq box12269_12_gram53_checked box12269_12_gram58_checked

private def box12269_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram51_right.bind (run row12269Orientation.signs 2 0x61326032))).map Grid.toRows)
private def box12269_12_gram59_run0 : Option (Grid 12) := box12269_12_gram59_run0Rows.map Grid.ofRows
private theorem box12269_12_gram59_run0_eq : (box12269_12_gram51_right.bind (run row12269Orientation.signs 2 0x61326032)) = box12269_12_gram59_run0 := by decide +kernel

private theorem box12269_12_gram59_run : box12269_12_gram51_right.bind (run row12269Orientation.signs 2 0x61326032) = box12269_12_gram59_run0 :=
  box12269_12_gram59_run0_eq

private def box12269_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram59_run0 0 0 2 8 (-56376495298386) false).map Grid.toRows)
private def box12269_12_gram59_left : Option (Grid 12) := box12269_12_gram59_leftRows.map Grid.ofRows
private theorem box12269_12_gram59_left_eq : splitChild? row12269Orientation.signs box12269_12_gram59_run0 0 0 2 8 (-56376495298386) false = box12269_12_gram59_left := by decide +kernel

private def box12269_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram59_run0 0 0 2 8 (-56376495298386) true).map Grid.toRows)
private def box12269_12_gram59_right : Option (Grid 12) := box12269_12_gram59_rightRows.map Grid.ofRows
private theorem box12269_12_gram59_right_eq : splitChild? row12269Orientation.signs box12269_12_gram59_run0 0 0 2 8 (-56376495298386) true = box12269_12_gram59_right := by decide +kernel

private def box12269_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram59_left.bind (run row12269Orientation.signs 4 0x6582608286308032))).map Grid.toRows)
private def box12269_12_gram60_run0 : Option (Grid 12) := box12269_12_gram60_run0Rows.map Grid.ofRows
private theorem box12269_12_gram60_run0_eq : (box12269_12_gram59_left.bind (run row12269Orientation.signs 4 0x6582608286308032)) = box12269_12_gram60_run0 := by decide +kernel

private theorem box12269_12_gram60_run : box12269_12_gram59_left.bind (run row12269Orientation.signs 4 0x6582608286308032) = box12269_12_gram60_run0 :=
  box12269_12_gram60_run0_eq

private def box12269_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram60_run0 0 0 3 6 (94839057151026) false).map Grid.toRows)
private def box12269_12_gram60_left : Option (Grid 12) := box12269_12_gram60_leftRows.map Grid.ofRows
private theorem box12269_12_gram60_left_eq : splitChild? row12269Orientation.signs box12269_12_gram60_run0 0 0 3 6 (94839057151026) false = box12269_12_gram60_left := by decide +kernel

private def box12269_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram60_run0 0 0 3 6 (94839057151026) true).map Grid.toRows)
private def box12269_12_gram60_right : Option (Grid 12) := box12269_12_gram60_rightRows.map Grid.ofRows
private theorem box12269_12_gram60_right_eq : splitChild? row12269Orientation.signs box12269_12_gram60_run0 0 0 3 6 (94839057151026) true = box12269_12_gram60_right := by decide +kernel

private def box12269_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram60_left.bind (run row12269Orientation.signs 5 0x21838162865286326532))).map Grid.toRows)
private def box12269_12_gram61_run0 : Option (Grid 12) := box12269_12_gram61_run0Rows.map Grid.ofRows
private theorem box12269_12_gram61_run0_eq : (box12269_12_gram60_left.bind (run row12269Orientation.signs 5 0x21838162865286326532)) = box12269_12_gram61_run0 := by decide +kernel

private theorem box12269_12_gram61_run : box12269_12_gram60_left.bind (run row12269Orientation.signs 5 0x21838162865286326532) = box12269_12_gram61_run0 :=
  box12269_12_gram61_run0_eq

def box12269_12_gram61 : Tree 12 := .close 5 0x21838162865286326532
private theorem box12269_12_gram61_checked : box12269_12_gram61.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram60_left = true :=
  Tree.checkToFrom_close_eq box12269_12_gram61_run (by decide +kernel)

private def box12269_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram60_right.bind (run row12269Orientation.signs 7 0x2183816286326132862186306130))).map Grid.toRows)
private def box12269_12_gram62_run0 : Option (Grid 12) := box12269_12_gram62_run0Rows.map Grid.ofRows
private theorem box12269_12_gram62_run0_eq : (box12269_12_gram60_right.bind (run row12269Orientation.signs 7 0x2183816286326132862186306130)) = box12269_12_gram62_run0 := by decide +kernel

private theorem box12269_12_gram62_run : box12269_12_gram60_right.bind (run row12269Orientation.signs 7 0x2183816286326132862186306130) = box12269_12_gram62_run0 :=
  box12269_12_gram62_run0_eq

def box12269_12_gram62 : Tree 12 := .close 7 0x2183816286326132862186306130
private theorem box12269_12_gram62_checked : box12269_12_gram62.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram60_right = true :=
  Tree.checkToFrom_close_eq box12269_12_gram62_run (by decide +kernel)

def box12269_12_gram60 : Tree 12 := .split 4 0x6582608286308032 3 6 (94839057151026) box12269_12_gram61 box12269_12_gram62
private theorem box12269_12_gram60_checked : box12269_12_gram60.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram59_left = true :=
  Tree.checkToFrom_split_eq box12269_12_gram60_run box12269_12_gram60_left_eq box12269_12_gram60_right_eq box12269_12_gram61_checked box12269_12_gram62_checked

private def box12269_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram59_right.bind (run row12269Orientation.signs 3 0x816286328132))).map Grid.toRows)
private def box12269_12_gram63_run0 : Option (Grid 12) := box12269_12_gram63_run0Rows.map Grid.ofRows
private theorem box12269_12_gram63_run0_eq : (box12269_12_gram59_right.bind (run row12269Orientation.signs 3 0x816286328132)) = box12269_12_gram63_run0 := by decide +kernel

private theorem box12269_12_gram63_run : box12269_12_gram59_right.bind (run row12269Orientation.signs 3 0x816286328132) = box12269_12_gram63_run0 :=
  box12269_12_gram63_run0_eq

def box12269_12_gram63 : Tree 12 := .close 3 0x816286328132
private theorem box12269_12_gram63_checked : box12269_12_gram63.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram59_right = true :=
  Tree.checkToFrom_close_eq box12269_12_gram63_run (by decide +kernel)

def box12269_12_gram59 : Tree 12 := .split 2 0x61326032 2 8 (-56376495298386) box12269_12_gram60 box12269_12_gram63
private theorem box12269_12_gram59_checked : box12269_12_gram59.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram51_right = true :=
  Tree.checkToFrom_split_eq box12269_12_gram59_run box12269_12_gram59_left_eq box12269_12_gram59_right_eq box12269_12_gram60_checked box12269_12_gram63_checked

def box12269_12_gram51 : Tree 12 := .split 0 0x0 3 6 (72088758595503) box12269_12_gram52 box12269_12_gram59
private theorem box12269_12_gram51_checked : box12269_12_gram51.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram43_right = true :=
  Tree.checkToFrom_split_eq box12269_12_gram51_run box12269_12_gram51_left_eq box12269_12_gram51_right_eq box12269_12_gram52_checked box12269_12_gram59_checked

def box12269_12_gram43 : Tree 12 := .split 16 0xa671321061322130321021303210213032102130321021306120321060322130 2 8 (-86164829112313) box12269_12_gram44 box12269_12_gram51
theorem box12269_12_gram43_checked : box12269_12_gram43.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box12269_12_gram43_run box12269_12_gram43_left_eq box12269_12_gram43_right_eq box12269_12_gram44_checked box12269_12_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
