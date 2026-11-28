module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

/-! # Gram checks for row 30328 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_18_gram247_run : box30328_18_gram223_right.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram223_right :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram223_right

private def box30328_18_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram223_right 0 0 0 5 (184300009580316) false).map Grid.toRows)
private def box30328_18_gram247_left : Option (Grid 12) := box30328_18_gram247_leftRows.map Grid.ofRows
private theorem box30328_18_gram247_left_eq : splitChild? row30328Orientation.signs box30328_18_gram223_right 0 0 0 5 (184300009580316) false = box30328_18_gram247_left := by decide +kernel

private def box30328_18_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram223_right 0 0 0 5 (184300009580316) true).map Grid.toRows)
private def box30328_18_gram247_right : Option (Grid 12) := box30328_18_gram247_rightRows.map Grid.ofRows
private theorem box30328_18_gram247_right_eq : splitChild? row30328Orientation.signs box30328_18_gram223_right 0 0 0 5 (184300009580316) true = box30328_18_gram247_right := by decide +kernel

private def box30328_18_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram247_left.bind (run row30328Orientation.signs 6 0xa05172b571a5a152b2512150))).map Grid.toRows)
private def box30328_18_gram248_run0 : Option (Grid 12) := box30328_18_gram248_run0Rows.map Grid.ofRows
private theorem box30328_18_gram248_run0_eq : (box30328_18_gram247_left.bind (run row30328Orientation.signs 6 0xa05172b571a5a152b2512150)) = box30328_18_gram248_run0 := by decide +kernel

private theorem box30328_18_gram248_run : box30328_18_gram247_left.bind (run row30328Orientation.signs 6 0xa05172b571a5a152b2512150) = box30328_18_gram248_run0 :=
  box30328_18_gram248_run0_eq

private def box30328_18_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram248_run0 0 0 0 7 (46314921535971) false).map Grid.toRows)
private def box30328_18_gram248_left : Option (Grid 12) := box30328_18_gram248_leftRows.map Grid.ofRows
private theorem box30328_18_gram248_left_eq : splitChild? row30328Orientation.signs box30328_18_gram248_run0 0 0 0 7 (46314921535971) false = box30328_18_gram248_left := by decide +kernel

private def box30328_18_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram248_run0 0 0 0 7 (46314921535971) true).map Grid.toRows)
private def box30328_18_gram248_right : Option (Grid 12) := box30328_18_gram248_rightRows.map Grid.ofRows
private theorem box30328_18_gram248_right_eq : splitChild? row30328Orientation.signs box30328_18_gram248_run0 0 0 0 7 (46314921535971) true = box30328_18_gram248_right := by decide +kernel

private def box30328_18_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram248_left.bind (run row30328Orientation.signs 25 0x10b7b1a571a5ba75a175b075a172b052b27175207120721072b571a5a172b2717120721072b571a5a172b271721072a07120))).map Grid.toRows)
private def box30328_18_gram249_run0 : Option (Grid 12) := box30328_18_gram249_run0Rows.map Grid.ofRows
private theorem box30328_18_gram249_run0_eq : (box30328_18_gram248_left.bind (run row30328Orientation.signs 25 0x10b7b1a571a5ba75a175b075a172b052b27175207120721072b571a5a172b2717120721072b571a5a172b271721072a07120)) = box30328_18_gram249_run0 := by decide +kernel

private theorem box30328_18_gram249_run : box30328_18_gram248_left.bind (run row30328Orientation.signs 25 0x10b7b1a571a5ba75a175b075a172b052b27175207120721072b571a5a172b2717120721072b571a5a172b271721072a07120) = box30328_18_gram249_run0 :=
  box30328_18_gram249_run0_eq

def box30328_18_gram249 : Tree 12 := .close 25 0x10b7b1a571a5ba75a175b075a172b052b27175207120721072b571a5a172b2717120721072b571a5a172b271721072a07120
private theorem box30328_18_gram249_checked : box30328_18_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram248_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram249_run (by decide +kernel)

private theorem box30328_18_gram250_run : box30328_18_gram248_right.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram248_right :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram248_right

private def box30328_18_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram248_right 0 0 5 7 (-143175304169175) false).map Grid.toRows)
private def box30328_18_gram250_left : Option (Grid 12) := box30328_18_gram250_leftRows.map Grid.ofRows
private theorem box30328_18_gram250_left_eq : splitChild? row30328Orientation.signs box30328_18_gram248_right 0 0 5 7 (-143175304169175) false = box30328_18_gram250_left := by decide +kernel

private def box30328_18_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram248_right 0 0 5 7 (-143175304169175) true).map Grid.toRows)
private def box30328_18_gram250_right : Option (Grid 12) := box30328_18_gram250_rightRows.map Grid.ofRows
private theorem box30328_18_gram250_right_eq : splitChild? row30328Orientation.signs box30328_18_gram248_right 0 0 5 7 (-143175304169175) true = box30328_18_gram250_right := by decide +kernel

private def box30328_18_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram250_left.bind (run row30328Orientation.signs 32 0x61a9a17291726172a6b076b071b072a0ba70a270b17097a2a672a0726072b052b271b071a051a1b071b072a0a270b170217092a672b571a5b052b271b071a051a1b071b072b571a5a672a172a072b052b271b071721071a5b0a5a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_18_gram251_run0 : Option (Grid 12) := box30328_18_gram251_run0Rows.map Grid.ofRows
private theorem box30328_18_gram251_run0_eq : (box30328_18_gram250_left.bind (run row30328Orientation.signs 32 0x61a9a17291726172a6b076b071b072a0ba70a270b17097a2a672a0726072b052b271b071a051a1b071b072a0a270b170217092a672b571a5b052b271b071a051a1b071b072b571a5a672a172a072b052b271b071721071a5b0a5a051712072b5a1b5b2a5ba75)) = box30328_18_gram251_run0 := by decide +kernel

private def box30328_18_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram251_run0.bind (run row30328Orientation.signs 19 0x61a9a17291726172a6b076b071b072a0ba70a270b17097a2a672a0726072b052b271b071a051))).map Grid.toRows)
private def box30328_18_gram251_run32 : Option (Grid 12) := box30328_18_gram251_run32Rows.map Grid.ofRows
private theorem box30328_18_gram251_run32_eq : (box30328_18_gram251_run0.bind (run row30328Orientation.signs 19 0x61a9a17291726172a6b076b071b072a0ba70a270b17097a2a672a0726072b052b271b071a051)) = box30328_18_gram251_run32 := by decide +kernel

private theorem box30328_18_gram251_run : box30328_18_gram250_left.bind (run row30328Orientation.signs 51 0x61a9a17291726172a6b076b071b072a0ba70a270b17097a2a672a0726072b052b271b071a051a1b071b072a0a270b170217092a672b571a5b052b271b071a051a1b071b072b571a5a672a172a072b052b271b071721071a5b0a5a051712072b5a1b5b2a5ba75) = box30328_18_gram251_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x61a9a17291726172a6b076b071b072a0ba70a270b17097a2a672a0726072b052b271b071a051a1b071b072a0a270b170217092a672b571a5b052b271b071a051a1b071b072b571a5a672a172a072b052b271b071721071a5b0a5a051712072b5a1b5b2a5ba75 box30328_18_gram251_run0_eq (box30328_18_gram251_run32_eq)

def box30328_18_gram251 : Tree 12 := .close 51 0x61a9a17291726172a6b076b071b072a0ba70a270b17097a2a672a0726072b052b271b071a051a1b071b072a0a270b170217092a672b571a5b052b271b071a051a1b071b072b571a5a672a172a072b052b271b071721071a5b0a5a051712072b5a1b5b2a5ba75
private theorem box30328_18_gram251_checked : box30328_18_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram250_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram251_run (by decide +kernel)

private def box30328_18_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram250_right.bind (run row30328Orientation.signs 19 0x50212170725072b571a5a172b2717120721072b571a5a1b7b2a672a07120a6b772b5b2a5ba75))).map Grid.toRows)
private def box30328_18_gram252_run0 : Option (Grid 12) := box30328_18_gram252_run0Rows.map Grid.ofRows
private theorem box30328_18_gram252_run0_eq : (box30328_18_gram250_right.bind (run row30328Orientation.signs 19 0x50212170725072b571a5a172b2717120721072b571a5a1b7b2a672a07120a6b772b5b2a5ba75)) = box30328_18_gram252_run0 := by decide +kernel

private theorem box30328_18_gram252_run : box30328_18_gram250_right.bind (run row30328Orientation.signs 19 0x50212170725072b571a5a172b2717120721072b571a5a1b7b2a672a07120a6b772b5b2a5ba75) = box30328_18_gram252_run0 :=
  box30328_18_gram252_run0_eq

def box30328_18_gram252 : Tree 12 := .close 19 0x50212170725072b571a5a172b2717120721072b571a5a1b7b2a672a07120a6b772b5b2a5ba75
private theorem box30328_18_gram252_checked : box30328_18_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram250_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram252_run (by decide +kernel)

def box30328_18_gram250 : Tree 12 := .split 0 0x0 5 7 (-143175304169175) box30328_18_gram251 box30328_18_gram252
private theorem box30328_18_gram250_checked : box30328_18_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram248_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram250_run box30328_18_gram250_left_eq box30328_18_gram250_right_eq box30328_18_gram251_checked box30328_18_gram252_checked

def box30328_18_gram248 : Tree 12 := .split 6 0xa05172b571a5a152b2512150 0 7 (46314921535971) box30328_18_gram249 box30328_18_gram250
private theorem box30328_18_gram248_checked : box30328_18_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram247_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram248_run box30328_18_gram248_left_eq box30328_18_gram248_right_eq box30328_18_gram249_checked box30328_18_gram250_checked

private def box30328_18_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram247_right.bind (run row30328Orientation.signs 3 0xa152b2512150))).map Grid.toRows)
private def box30328_18_gram253_run0 : Option (Grid 12) := box30328_18_gram253_run0Rows.map Grid.ofRows
private theorem box30328_18_gram253_run0_eq : (box30328_18_gram247_right.bind (run row30328Orientation.signs 3 0xa152b2512150)) = box30328_18_gram253_run0 := by decide +kernel

private theorem box30328_18_gram253_run : box30328_18_gram247_right.bind (run row30328Orientation.signs 3 0xa152b2512150) = box30328_18_gram253_run0 :=
  box30328_18_gram253_run0_eq

private def box30328_18_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram253_run0 0 0 0 7 (46314921535971) false).map Grid.toRows)
private def box30328_18_gram253_left : Option (Grid 12) := box30328_18_gram253_leftRows.map Grid.ofRows
private theorem box30328_18_gram253_left_eq : splitChild? row30328Orientation.signs box30328_18_gram253_run0 0 0 0 7 (46314921535971) false = box30328_18_gram253_left := by decide +kernel

private def box30328_18_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram253_run0 0 0 0 7 (46314921535971) true).map Grid.toRows)
private def box30328_18_gram253_right : Option (Grid 12) := box30328_18_gram253_rightRows.map Grid.ofRows
private theorem box30328_18_gram253_right_eq : splitChild? row30328Orientation.signs box30328_18_gram253_run0 0 0 0 7 (46314921535971) true = box30328_18_gram253_right := by decide +kernel

private theorem box30328_18_gram254_run : box30328_18_gram253_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram253_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram253_left

private def box30328_18_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram253_left 0 0 5 7 (-143175304169175) false).map Grid.toRows)
private def box30328_18_gram254_left : Option (Grid 12) := box30328_18_gram254_leftRows.map Grid.ofRows
private theorem box30328_18_gram254_left_eq : splitChild? row30328Orientation.signs box30328_18_gram253_left 0 0 5 7 (-143175304169175) false = box30328_18_gram254_left := by decide +kernel

private def box30328_18_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram253_left 0 0 5 7 (-143175304169175) true).map Grid.toRows)
private def box30328_18_gram254_right : Option (Grid 12) := box30328_18_gram254_rightRows.map Grid.ofRows
private theorem box30328_18_gram254_right_eq : splitChild? row30328Orientation.signs box30328_18_gram253_left 0 0 5 7 (-143175304169175) true = box30328_18_gram254_right := by decide +kernel

private def box30328_18_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram254_left.bind (run row30328Orientation.signs 32 0x61a9a672a1729172617272b1b27171b061b072a0a670b17097a692a6a2b571a5a672a0726072b052b271b0717251a051a1b071b02170712072b571a5a172a0727152b052b27172a02170712072b571a5a051a1b0b2a0a072b062b071a051712072b571a5a1b26072b2a172a0217071a5b0a5a072a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_18_gram255_run0 : Option (Grid 12) := box30328_18_gram255_run0Rows.map Grid.ofRows
private theorem box30328_18_gram255_run0_eq : (box30328_18_gram254_left.bind (run row30328Orientation.signs 32 0x61a9a672a1729172617272b1b27171b061b072a0a670b17097a692a6a2b571a5a672a0726072b052b271b0717251a051a1b071b02170712072b571a5a172a0727152b052b27172a02170712072b571a5a051a1b0b2a0a072b062b071a051712072b571a5a1b26072b2a172a0217071a5b0a5a072a05172b5a1b5b2a5ba75)) = box30328_18_gram255_run0 := by decide +kernel

private def box30328_18_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram255_run0.bind (run row30328Orientation.signs 31 0x61a9a672a1729172617272b1b27171b061b072a0a670b17097a692a6a2b571a5a672a0726072b052b271b0717251a051a1b071b02170712072b571a5a172))).map Grid.toRows)
private def box30328_18_gram255_run32 : Option (Grid 12) := box30328_18_gram255_run32Rows.map Grid.ofRows
private theorem box30328_18_gram255_run32_eq : (box30328_18_gram255_run0.bind (run row30328Orientation.signs 31 0x61a9a672a1729172617272b1b27171b061b072a0a670b17097a692a6a2b571a5a672a0726072b052b271b0717251a051a1b071b02170712072b571a5a172)) = box30328_18_gram255_run32 := by decide +kernel

private theorem box30328_18_gram255_run : box30328_18_gram254_left.bind (run row30328Orientation.signs 63 0x61a9a672a1729172617272b1b27171b061b072a0a670b17097a692a6a2b571a5a672a0726072b052b271b0717251a051a1b071b02170712072b571a5a172a0727152b052b27172a02170712072b571a5a051a1b0b2a0a072b062b071a051712072b571a5a1b26072b2a172a0217071a5b0a5a072a05172b5a1b5b2a5ba75) = box30328_18_gram255_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x61a9a672a1729172617272b1b27171b061b072a0a670b17097a692a6a2b571a5a672a0726072b052b271b0717251a051a1b071b02170712072b571a5a172a0727152b052b27172a02170712072b571a5a051a1b0b2a0a072b062b071a051712072b571a5a1b26072b2a172a0217071a5b0a5a072a05172b5a1b5b2a5ba75 box30328_18_gram255_run0_eq (box30328_18_gram255_run32_eq)

def box30328_18_gram255 : Tree 12 := .close 63 0x61a9a672a1729172617272b1b27171b061b072a0a670b17097a692a6a2b571a5a672a0726072b052b271b0717251a051a1b071b02170712072b571a5a172a0727152b052b27172a02170712072b571a5a051a1b0b2a0a072b062b071a051712072b571a5a1b26072b2a172a0217071a5b0a5a072a05172b5a1b5b2a5ba75
private theorem box30328_18_gram255_checked : box30328_18_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram254_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram255_run (by decide +kernel)

private def box30328_18_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram254_right.bind (run row30328Orientation.signs 20 0x502121707250715072b571a5a152b251217072b571a5a152b251217072b5b2512170712072b571a5))).map Grid.toRows)
private def box30328_18_gram256_run0 : Option (Grid 12) := box30328_18_gram256_run0Rows.map Grid.ofRows
private theorem box30328_18_gram256_run0_eq : (box30328_18_gram254_right.bind (run row30328Orientation.signs 20 0x502121707250715072b571a5a152b251217072b571a5a152b251217072b5b2512170712072b571a5)) = box30328_18_gram256_run0 := by decide +kernel

private theorem box30328_18_gram256_run : box30328_18_gram254_right.bind (run row30328Orientation.signs 20 0x502121707250715072b571a5a152b251217072b571a5a152b251217072b5b2512170712072b571a5) = box30328_18_gram256_run0 :=
  box30328_18_gram256_run0_eq

def box30328_18_gram256 : Tree 12 := .close 20 0x502121707250715072b571a5a152b251217072b571a5a152b251217072b5b2512170712072b571a5
private theorem box30328_18_gram256_checked : box30328_18_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram254_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram256_run (by decide +kernel)

def box30328_18_gram254 : Tree 12 := .split 0 0x0 5 7 (-143175304169175) box30328_18_gram255 box30328_18_gram256
private theorem box30328_18_gram254_checked : box30328_18_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram253_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram254_run box30328_18_gram254_left_eq box30328_18_gram254_right_eq box30328_18_gram255_checked box30328_18_gram256_checked

private theorem box30328_18_gram257_run : box30328_18_gram253_right.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram253_right :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram253_right

private def box30328_18_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram253_right 0 0 5 7 (-143175304169175) false).map Grid.toRows)
private def box30328_18_gram257_left : Option (Grid 12) := box30328_18_gram257_leftRows.map Grid.ofRows
private theorem box30328_18_gram257_left_eq : splitChild? row30328Orientation.signs box30328_18_gram253_right 0 0 5 7 (-143175304169175) false = box30328_18_gram257_left := by decide +kernel

private def box30328_18_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram253_right 0 0 5 7 (-143175304169175) true).map Grid.toRows)
private def box30328_18_gram257_right : Option (Grid 12) := box30328_18_gram257_rightRows.map Grid.ofRows
private theorem box30328_18_gram257_right_eq : splitChild? row30328Orientation.signs box30328_18_gram253_right 0 0 5 7 (-143175304169175) true = box30328_18_gram257_right := by decide +kernel

private def box30328_18_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram257_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_18_gram258_run0 : Option (Grid 12) := box30328_18_gram258_run0Rows.map Grid.ofRows
private theorem box30328_18_gram258_run0_eq : (box30328_18_gram257_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_18_gram258_run0 := by decide +kernel

private theorem box30328_18_gram258_run : box30328_18_gram257_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_18_gram258_run0 :=
  box30328_18_gram258_run0_eq

private def box30328_18_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram258_run0 0 0 0 5 (195798766917345) false).map Grid.toRows)
private def box30328_18_gram258_left : Option (Grid 12) := box30328_18_gram258_leftRows.map Grid.ofRows
private theorem box30328_18_gram258_left_eq : splitChild? row30328Orientation.signs box30328_18_gram258_run0 0 0 0 5 (195798766917345) false = box30328_18_gram258_left := by decide +kernel

private def box30328_18_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram258_run0 0 0 0 5 (195798766917345) true).map Grid.toRows)
private def box30328_18_gram258_right : Option (Grid 12) := box30328_18_gram258_rightRows.map Grid.ofRows
private theorem box30328_18_gram258_right_eq : splitChild? row30328Orientation.signs box30328_18_gram258_run0 0 0 0 5 (195798766917345) true = box30328_18_gram258_right := by decide +kernel

private def box30328_18_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram258_left.bind (run row30328Orientation.signs 32 0x9184987291728172873271b082a072a032a0a830873081b782b680b692a687658073a853865397a26572a372a0726072b052b271b071a051a1b071b072a032a0a670531063b831b792a6a2b5b1a587658673a6726572a372b052b271b071a051a6b0a1b071b072a06370b310b1a5876565726372a1723172a0726072b052b271b071a051a1b0327065207120721072b571a5a172a0726072b052b271b071a0517120721072b571a5b0a5a1b2b2512150))).map Grid.toRows)
private def box30328_18_gram259_run0 : Option (Grid 12) := box30328_18_gram259_run0Rows.map Grid.ofRows
private theorem box30328_18_gram259_run0_eq : (box30328_18_gram258_left.bind (run row30328Orientation.signs 32 0x9184987291728172873271b082a072a032a0a830873081b782b680b692a687658073a853865397a26572a372a0726072b052b271b071a051a1b071b072a032a0a670531063b831b792a6a2b5b1a587658673a6726572a372b052b271b071a051a6b0a1b071b072a06370b310b1a5876565726372a1723172a0726072b052b271b071a051a1b0327065207120721072b571a5a172a0726072b052b271b071a0517120721072b571a5b0a5a1b2b2512150)) = box30328_18_gram259_run0 := by decide +kernel

private def box30328_18_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram259_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873271b082a072a032a0a830873081b782b680b692a687658073a853865397a26572a372a0726072b052b271b071a051a1b071b072a032a0a670531063b831b792a6a2b5b1a587658673a6726572a372b052b271b071a051a6b0a1b071b072a06370b310b1a58765))).map Grid.toRows)
private def box30328_18_gram259_run32 : Option (Grid 12) := box30328_18_gram259_run32Rows.map Grid.ofRows
private theorem box30328_18_gram259_run32_eq : (box30328_18_gram259_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873271b082a072a032a0a830873081b782b680b692a687658073a853865397a26572a372a0726072b052b271b071a051a1b071b072a032a0a670531063b831b792a6a2b5b1a587658673a6726572a372b052b271b071a051a6b0a1b071b072a06370b310b1a58765)) = box30328_18_gram259_run32 := by decide +kernel

private def box30328_18_gram259_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram259_run32.bind (run row30328Orientation.signs 24 0x9184987291728172873271b082a072a032a0a830873081b782b680b692a687658073a853865397a26572a372a0726072))).map Grid.toRows)
private def box30328_18_gram259_run64 : Option (Grid 12) := box30328_18_gram259_run64Rows.map Grid.ofRows
private theorem box30328_18_gram259_run64_eq : (box30328_18_gram259_run32.bind (run row30328Orientation.signs 24 0x9184987291728172873271b082a072a032a0a830873081b782b680b692a687658073a853865397a26572a372a0726072)) = box30328_18_gram259_run64 := by decide +kernel

private theorem box30328_18_gram259_run : box30328_18_gram258_left.bind (run row30328Orientation.signs 88 0x9184987291728172873271b082a072a032a0a830873081b782b680b692a687658073a853865397a26572a372a0726072b052b271b071a051a1b071b072a032a0a670531063b831b792a6a2b5b1a587658673a6726572a372b052b271b071a051a6b0a1b071b072a06370b310b1a5876565726372a1723172a0726072b052b271b071a051a1b0327065207120721072b571a5a172a0726072b052b271b071a0517120721072b571a5b0a5a1b2b2512150) = box30328_18_gram259_run64 :=
  run_from_eq row30328Orientation.signs 32 56 0x9184987291728172873271b082a072a032a0a830873081b782b680b692a687658073a853865397a26572a372a0726072b052b271b071a051a1b071b072a032a0a670531063b831b792a6a2b5b1a587658673a6726572a372b052b271b071a051a6b0a1b071b072a06370b310b1a5876565726372a1723172a0726072b052b271b071a051a1b0327065207120721072b571a5a172a0726072b052b271b071a0517120721072b571a5b0a5a1b2b2512150 box30328_18_gram259_run0_eq (run_from_eq row30328Orientation.signs 32 24 0x9184987291728172873271b082a072a032a0a830873081b782b680b692a687658073a853865397a26572a372a0726072b052b271b071a051a1b071b072a032a0a670531063b831b792a6a2b5b1a587658673a6726572a372b052b271b071a051a6b0a1b071b072a06370b310b1a58765 box30328_18_gram259_run32_eq (box30328_18_gram259_run64_eq))

def box30328_18_gram259 : Tree 12 := .close 88 0x9184987291728172873271b082a072a032a0a830873081b782b680b692a687658073a853865397a26572a372a0726072b052b271b071a051a1b071b072a032a0a670531063b831b792a6a2b5b1a587658673a6726572a372b052b271b071a051a6b0a1b071b072a06370b310b1a5876565726372a1723172a0726072b052b271b071a051a1b0327065207120721072b571a5a172a0726072b052b271b071a0517120721072b571a5b0a5a1b2b2512150
private theorem box30328_18_gram259_checked : box30328_18_gram259.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram258_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram259_run (by decide +kernel)

private def box30328_18_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram258_right.bind (run row30328Orientation.signs 32 0x63b8a8b7b3a792a6a2b5b1a587658673a672a372a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a5876586736572a3723172a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a586736072b052b071a051ba21a1b071b0b2a0a072b052b071a051ba21a1b071b0b2a072a06370b310a2b5b1a587653172a072b052b071a051ba21a1b071b0b2a072a06520a2b5b1a5a3726372a0726072b052b071a051ba21a1b071b0b2a072a03270a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0b1a5a072b052b071a051ba21a1b071b0b2a072a0b071a051a1b071b0a072b052b271b071a051a1b07120721072b5a0b571a5a172b052b271b071a0517120721072b571a5b0a5a152b2512150))).map Grid.toRows)
private def box30328_18_gram260_run0 : Option (Grid 12) := box30328_18_gram260_run0Rows.map Grid.ofRows
private theorem box30328_18_gram260_run0_eq : (box30328_18_gram258_right.bind (run row30328Orientation.signs 32 0x63b8a8b7b3a792a6a2b5b1a587658673a672a372a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a5876586736572a3723172a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a586736072b052b071a051ba21a1b071b0b2a0a072b052b071a051ba21a1b071b0b2a072a06370b310a2b5b1a587653172a072b052b071a051ba21a1b071b0b2a072a06520a2b5b1a5a3726372a0726072b052b071a051ba21a1b071b0b2a072a03270a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0b1a5a072b052b071a051ba21a1b071b0b2a072a0b071a051a1b071b0a072b052b271b071a051a1b07120721072b5a0b571a5a172b052b271b071a0517120721072b571a5b0a5a152b2512150)) = box30328_18_gram260_run0 := by decide +kernel

private def box30328_18_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram260_run0.bind (run row30328Orientation.signs 32 0x63b8a8b7b3a792a6a2b5b1a587658673a672a372a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a5876586736572a3723172a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a586736072b052b071a051ba21a1b071b0b2a0a072b052b071a051ba21a1b071b0b2a072a06370b310a2b5b1a587653172a072b052b071a051ba21a1b071b0b2a072a06520a2b5b1a5a3726372a0726072b052b071a051ba21a1b071b0b2a072a03270a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0b1a5a072b052b071a051ba21))).map Grid.toRows)
private def box30328_18_gram260_run32 : Option (Grid 12) := box30328_18_gram260_run32Rows.map Grid.ofRows
private theorem box30328_18_gram260_run32_eq : (box30328_18_gram260_run0.bind (run row30328Orientation.signs 32 0x63b8a8b7b3a792a6a2b5b1a587658673a672a372a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a5876586736572a3723172a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a586736072b052b071a051ba21a1b071b0b2a0a072b052b071a051ba21a1b071b0b2a072a06370b310a2b5b1a587653172a072b052b071a051ba21a1b071b0b2a072a06520a2b5b1a5a3726372a0726072b052b071a051ba21a1b071b0b2a072a03270a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0b1a5a072b052b071a051ba21)) = box30328_18_gram260_run32 := by decide +kernel

private def box30328_18_gram260_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram260_run32.bind (run row30328Orientation.signs 32 0x63b8a8b7b3a792a6a2b5b1a587658673a672a372a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a5876586736572a3723172a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a586736072b052b071a051ba21a1b071b0b2a0a072b052b071a051ba21a1b071b0b2a072a06370b310a2b5b1a587653172a072b052b071a051ba21a1b071b0b2a072a06520))).map Grid.toRows)
private def box30328_18_gram260_run64 : Option (Grid 12) := box30328_18_gram260_run64Rows.map Grid.ofRows
private theorem box30328_18_gram260_run64_eq : (box30328_18_gram260_run32.bind (run row30328Orientation.signs 32 0x63b8a8b7b3a792a6a2b5b1a587658673a672a372a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a5876586736572a3723172a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a586736072b052b071a051ba21a1b071b0b2a0a072b052b071a051ba21a1b071b0b2a072a06370b310a2b5b1a587653172a072b052b071a051ba21a1b071b0b2a072a06520)) = box30328_18_gram260_run64 := by decide +kernel

private def box30328_18_gram260_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram260_run64.bind (run row30328Orientation.signs 32 0x63b8a8b7b3a792a6a2b5b1a587658673a672a372a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a5876586736572a3723172a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a586736072))).map Grid.toRows)
private def box30328_18_gram260_run96 : Option (Grid 12) := box30328_18_gram260_run96Rows.map Grid.ofRows
private theorem box30328_18_gram260_run96_eq : (box30328_18_gram260_run64.bind (run row30328Orientation.signs 32 0x63b8a8b7b3a792a6a2b5b1a587658673a672a372a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a5876586736572a3723172a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a586736072)) = box30328_18_gram260_run96 := by decide +kernel

private def box30328_18_gram260_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram260_run96.bind (run row30328Orientation.signs 21 0x63b8a8b7b3a792a6a2b5b1a587658673a672a372a0726072b052b071a051ba21a1b071b0b2a072a06370))).map Grid.toRows)
private def box30328_18_gram260_run128 : Option (Grid 12) := box30328_18_gram260_run128Rows.map Grid.ofRows
private theorem box30328_18_gram260_run128_eq : (box30328_18_gram260_run96.bind (run row30328Orientation.signs 21 0x63b8a8b7b3a792a6a2b5b1a587658673a672a372a0726072b052b071a051ba21a1b071b0b2a072a06370)) = box30328_18_gram260_run128 := by decide +kernel

private theorem box30328_18_gram260_run : box30328_18_gram258_right.bind (run row30328Orientation.signs 149 0x63b8a8b7b3a792a6a2b5b1a587658673a672a372a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a5876586736572a3723172a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a586736072b052b071a051ba21a1b071b0b2a0a072b052b071a051ba21a1b071b0b2a072a06370b310a2b5b1a587653172a072b052b071a051ba21a1b071b0b2a072a06520a2b5b1a5a3726372a0726072b052b071a051ba21a1b071b0b2a072a03270a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0b1a5a072b052b071a051ba21a1b071b0b2a072a0b071a051a1b071b0a072b052b271b071a051a1b07120721072b5a0b571a5a172b052b271b071a0517120721072b571a5b0a5a152b2512150) = box30328_18_gram260_run128 :=
  run_from_eq row30328Orientation.signs 32 117 0x63b8a8b7b3a792a6a2b5b1a587658673a672a372a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a5876586736572a3723172a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a586736072b052b071a051ba21a1b071b0b2a0a072b052b071a051ba21a1b071b0b2a072a06370b310a2b5b1a587653172a072b052b071a051ba21a1b071b0b2a072a06520a2b5b1a5a3726372a0726072b052b071a051ba21a1b071b0b2a072a03270a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0b1a5a072b052b071a051ba21a1b071b0b2a072a0b071a051a1b071b0a072b052b271b071a051a1b07120721072b5a0b571a5a172b052b271b071a0517120721072b571a5b0a5a152b2512150 box30328_18_gram260_run0_eq (run_from_eq row30328Orientation.signs 32 85 0x63b8a8b7b3a792a6a2b5b1a587658673a672a372a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a5876586736572a3723172a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a586736072b052b071a051ba21a1b071b0b2a0a072b052b071a051ba21a1b071b0b2a072a06370b310a2b5b1a587653172a072b052b071a051ba21a1b071b0b2a072a06520a2b5b1a5a3726372a0726072b052b071a051ba21a1b071b0b2a072a03270a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0b1a5a072b052b071a051ba21 box30328_18_gram260_run32_eq (run_from_eq row30328Orientation.signs 32 53 0x63b8a8b7b3a792a6a2b5b1a587658673a672a372a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a5876586736572a3723172a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a586736072b052b071a051ba21a1b071b0b2a0a072b052b071a051ba21a1b071b0b2a072a06370b310a2b5b1a587653172a072b052b071a051ba21a1b071b0b2a072a06520 box30328_18_gram260_run64_eq (run_from_eq row30328Orientation.signs 32 21 0x63b8a8b7b3a792a6a2b5b1a587658673a672a372a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a5876586736572a3723172a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a586736072 box30328_18_gram260_run96_eq (box30328_18_gram260_run128_eq))))

private def box30328_18_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram260_run128 0 0 0 7 (57813678873000) false).map Grid.toRows)
private def box30328_18_gram260_left : Option (Grid 12) := box30328_18_gram260_leftRows.map Grid.ofRows
private theorem box30328_18_gram260_left_eq : splitChild? row30328Orientation.signs box30328_18_gram260_run128 0 0 0 7 (57813678873000) false = box30328_18_gram260_left := by decide +kernel

private def box30328_18_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram260_run128 0 0 0 7 (57813678873000) true).map Grid.toRows)
private def box30328_18_gram260_right : Option (Grid 12) := box30328_18_gram260_rightRows.map Grid.ofRows
private theorem box30328_18_gram260_right_eq : splitChild? row30328Orientation.signs box30328_18_gram260_run128 0 0 0 7 (57813678873000) true = box30328_18_gram260_right := by decide +kernel

private def box30328_18_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram260_left.bind (run row30328Orientation.signs 32 0x706260717261762172a061707160763061a963b8867391a2a672a1729172a0726072a05187b076b0a1b071b072a0a670b3706370b31063b8b3a780b6a2b5867397a2a3723172a0726072b052b271b071a051ba21a1b071b072a0b3706370327021707210))).map Grid.toRows)
private def box30328_18_gram261_run0 : Option (Grid 12) := box30328_18_gram261_run0Rows.map Grid.ofRows
private theorem box30328_18_gram261_run0_eq : (box30328_18_gram260_left.bind (run row30328Orientation.signs 32 0x706260717261762172a061707160763061a963b8867391a2a672a1729172a0726072a05187b076b0a1b071b072a0a670b3706370b31063b8b3a780b6a2b5867397a2a3723172a0726072b052b271b071a051ba21a1b071b072a0b3706370327021707210)) = box30328_18_gram261_run0 := by decide +kernel

private def box30328_18_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram261_run0.bind (run row30328Orientation.signs 18 0x706260717261762172a061707160763061a963b8867391a2a672a1729172a0726072a051))).map Grid.toRows)
private def box30328_18_gram261_run32 : Option (Grid 12) := box30328_18_gram261_run32Rows.map Grid.ofRows
private theorem box30328_18_gram261_run32_eq : (box30328_18_gram261_run0.bind (run row30328Orientation.signs 18 0x706260717261762172a061707160763061a963b8867391a2a672a1729172a0726072a051)) = box30328_18_gram261_run32 := by decide +kernel

private theorem box30328_18_gram261_run : box30328_18_gram260_left.bind (run row30328Orientation.signs 50 0x706260717261762172a061707160763061a963b8867391a2a672a1729172a0726072a05187b076b0a1b071b072a0a670b3706370b31063b8b3a780b6a2b5867397a2a3723172a0726072b052b271b071a051ba21a1b071b072a0b3706370327021707210) = box30328_18_gram261_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x706260717261762172a061707160763061a963b8867391a2a672a1729172a0726072a05187b076b0a1b071b072a0a670b3706370b31063b8b3a780b6a2b5867397a2a3723172a0726072b052b271b071a051ba21a1b071b072a0b3706370327021707210 box30328_18_gram261_run0_eq (box30328_18_gram261_run32_eq)

def box30328_18_gram261 : Tree 12 := .close 50 0x706260717261762172a061707160763061a963b8867391a2a672a1729172a0726072a05187b076b0a1b071b072a0a670b3706370b31063b8b3a780b6a2b5867397a2a3723172a0726072b052b271b071a051ba21a1b071b072a0b3706370327021707210
private theorem box30328_18_gram261_checked : box30328_18_gram261.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram260_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram261_run (by decide +kernel)

private def box30328_18_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram260_right.bind (run row30328Orientation.signs 32 0x608386738073876370636072873282a0637087608730763063b882b6b3a586738073875380a2b310531063b882b68673a8533170b310531063b886533172637053703270))).map Grid.toRows)
private def box30328_18_gram262_run0 : Option (Grid 12) := box30328_18_gram262_run0Rows.map Grid.ofRows
private theorem box30328_18_gram262_run0_eq : (box30328_18_gram260_right.bind (run row30328Orientation.signs 32 0x608386738073876370636072873282a0637087608730763063b882b6b3a586738073875380a2b310531063b882b68673a8533170b310531063b886533172637053703270)) = box30328_18_gram262_run0 := by decide +kernel

private def box30328_18_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram262_run0.bind (run row30328Orientation.signs 2 0x60838673))).map Grid.toRows)
private def box30328_18_gram262_run32 : Option (Grid 12) := box30328_18_gram262_run32Rows.map Grid.ofRows
private theorem box30328_18_gram262_run32_eq : (box30328_18_gram262_run0.bind (run row30328Orientation.signs 2 0x60838673)) = box30328_18_gram262_run32 := by decide +kernel

private theorem box30328_18_gram262_run : box30328_18_gram260_right.bind (run row30328Orientation.signs 34 0x608386738073876370636072873282a0637087608730763063b882b6b3a586738073875380a2b310531063b882b68673a8533170b310531063b886533172637053703270) = box30328_18_gram262_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x608386738073876370636072873282a0637087608730763063b882b6b3a586738073875380a2b310531063b882b68673a8533170b310531063b886533172637053703270 box30328_18_gram262_run0_eq (box30328_18_gram262_run32_eq)

def box30328_18_gram262 : Tree 12 := .close 34 0x608386738073876370636072873282a0637087608730763063b882b6b3a586738073875380a2b310531063b882b68673a8533170b310531063b886533172637053703270
private theorem box30328_18_gram262_checked : box30328_18_gram262.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram260_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram262_run (by decide +kernel)

def box30328_18_gram260 : Tree 12 := .split 149 0x63b8a8b7b3a792a6a2b5b1a587658673a672a372a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a5876586736572a3723172a0726072b052b071a051ba21a1b071b0b2a072a0637032706520b31063b8b3a7a2b5b1a586736072b052b071a051ba21a1b071b0b2a0a072b052b071a051ba21a1b071b0b2a072a06370b310a2b5b1a587653172a072b052b071a051ba21a1b071b0b2a072a06520a2b5b1a5a3726372a0726072b052b071a051ba21a1b071b0b2a072a03270a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0b1a5a072b052b071a051ba21a1b071b0b2a072a0b071a051a1b071b0a072b052b271b071a051a1b07120721072b5a0b571a5a172b052b271b071a0517120721072b571a5b0a5a152b2512150 0 7 (57813678873000) box30328_18_gram261 box30328_18_gram262
private theorem box30328_18_gram260_checked : box30328_18_gram260.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram258_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram260_run box30328_18_gram260_left_eq box30328_18_gram260_right_eq box30328_18_gram261_checked box30328_18_gram262_checked

def box30328_18_gram258 : Tree 12 := .split 1 0xba75 0 5 (195798766917345) box30328_18_gram259 box30328_18_gram260
private theorem box30328_18_gram258_checked : box30328_18_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram257_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram258_run box30328_18_gram258_left_eq box30328_18_gram258_right_eq box30328_18_gram259_checked box30328_18_gram260_checked

private def box30328_18_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram257_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_18_gram263_run0 : Option (Grid 12) := box30328_18_gram263_run0Rows.map Grid.ofRows
private theorem box30328_18_gram263_run0_eq : (box30328_18_gram257_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_18_gram263_run0 := by decide +kernel

private theorem box30328_18_gram263_run : box30328_18_gram257_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_18_gram263_run0 :=
  box30328_18_gram263_run0_eq

private def box30328_18_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram263_run0 0 0 0 5 (195798766917345) false).map Grid.toRows)
private def box30328_18_gram263_left : Option (Grid 12) := box30328_18_gram263_leftRows.map Grid.ofRows
private theorem box30328_18_gram263_left_eq : splitChild? row30328Orientation.signs box30328_18_gram263_run0 0 0 0 5 (195798766917345) false = box30328_18_gram263_left := by decide +kernel

private def box30328_18_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram263_run0 0 0 0 5 (195798766917345) true).map Grid.toRows)
private def box30328_18_gram263_right : Option (Grid 12) := box30328_18_gram263_rightRows.map Grid.ofRows
private theorem box30328_18_gram263_right_eq : splitChild? row30328Orientation.signs box30328_18_gram263_run0 0 0 0 5 (195798766917345) true = box30328_18_gram263_right := by decide +kernel

private def box30328_18_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram263_left.bind (run row30328Orientation.signs 32 0x807380a2a8728762873276b1a051705171b082a072a032a0a870a860a830873061a982b680b6a2b5b1a586758073a6726572a372a17291726172a0726072b052b271a0517051a6b0a1b071b072a0ba7032702170a0b797a692a6a2b572b5a8758765a67265726072b052b271b071a0517210b1a571a5a175a1727251712072b571a5b0a5a152b2512150))).map Grid.toRows)
private def box30328_18_gram264_run0 : Option (Grid 12) := box30328_18_gram264_run0Rows.map Grid.ofRows
private theorem box30328_18_gram264_run0_eq : (box30328_18_gram263_left.bind (run row30328Orientation.signs 32 0x807380a2a8728762873276b1a051705171b082a072a032a0a870a860a830873061a982b680b6a2b5b1a586758073a6726572a372a17291726172a0726072b052b271a0517051a6b0a1b071b072a0ba7032702170a0b797a692a6a2b572b5a8758765a67265726072b052b271b071a0517210b1a571a5a175a1727251712072b571a5b0a5a152b2512150)) = box30328_18_gram264_run0 := by decide +kernel

private def box30328_18_gram264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram264_run0.bind (run row30328Orientation.signs 32 0x807380a2a8728762873276b1a051705171b082a072a032a0a870a860a830873061a982b680b6a2b5b1a586758073a6726572a372a17291726172a0726072b052b271a0517051a6b0a1b0))).map Grid.toRows)
private def box30328_18_gram264_run32 : Option (Grid 12) := box30328_18_gram264_run32Rows.map Grid.ofRows
private theorem box30328_18_gram264_run32_eq : (box30328_18_gram264_run0.bind (run row30328Orientation.signs 32 0x807380a2a8728762873276b1a051705171b082a072a032a0a870a860a830873061a982b680b6a2b5b1a586758073a6726572a372a17291726172a0726072b052b271a0517051a6b0a1b0)) = box30328_18_gram264_run32 := by decide +kernel

private def box30328_18_gram264_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram264_run32.bind (run row30328Orientation.signs 5 0x807380a2a87287628732))).map Grid.toRows)
private def box30328_18_gram264_run64 : Option (Grid 12) := box30328_18_gram264_run64Rows.map Grid.ofRows
private theorem box30328_18_gram264_run64_eq : (box30328_18_gram264_run32.bind (run row30328Orientation.signs 5 0x807380a2a87287628732)) = box30328_18_gram264_run64 := by decide +kernel

private theorem box30328_18_gram264_run : box30328_18_gram263_left.bind (run row30328Orientation.signs 69 0x807380a2a8728762873276b1a051705171b082a072a032a0a870a860a830873061a982b680b6a2b5b1a586758073a6726572a372a17291726172a0726072b052b271a0517051a6b0a1b071b072a0ba7032702170a0b797a692a6a2b572b5a8758765a67265726072b052b271b071a0517210b1a571a5a175a1727251712072b571a5b0a5a152b2512150) = box30328_18_gram264_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x807380a2a8728762873276b1a051705171b082a072a032a0a870a860a830873061a982b680b6a2b5b1a586758073a6726572a372a17291726172a0726072b052b271a0517051a6b0a1b071b072a0ba7032702170a0b797a692a6a2b572b5a8758765a67265726072b052b271b071a0517210b1a571a5a175a1727251712072b571a5b0a5a152b2512150 box30328_18_gram264_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x807380a2a8728762873276b1a051705171b082a072a032a0a870a860a830873061a982b680b6a2b5b1a586758073a6726572a372a17291726172a0726072b052b271a0517051a6b0a1b0 box30328_18_gram264_run32_eq (box30328_18_gram264_run64_eq))

def box30328_18_gram264 : Tree 12 := .close 69 0x807380a2a8728762873276b1a051705171b082a072a032a0a870a860a830873061a982b680b6a2b5b1a586758073a6726572a372a17291726172a0726072b052b271a0517051a6b0a1b071b072a0ba7032702170a0b797a692a6a2b572b5a8758765a67265726072b052b271b071a0517210b1a571a5a175a1727251712072b571a5b0a5a152b2512150
private theorem box30328_18_gram264_checked : box30328_18_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram263_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram264_run (by decide +kernel)

private def box30328_18_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram263_right.bind (run row30328Orientation.signs 32 0x918498a2a872987281729271a82182a072a0873082b681948673807380a29172a051a82171b063b8a8b782b687658194867397a26572a17291728172b052b27171b082a072a06370b31063b8a8b782b6a2b587658673807397a265723172a0726072b052b271b071a05172a0b31092a6a2b5b1a5a1758765a672b071a05171b0637065206372a1723172a0726072b052b271b0713270217071207210a2b572b5b1a571a5b275a175b052b2717210a1b7712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_18_gram265_run0 : Option (Grid 12) := box30328_18_gram265_run0Rows.map Grid.ofRows
private theorem box30328_18_gram265_run0_eq : (box30328_18_gram263_right.bind (run row30328Orientation.signs 32 0x918498a2a872987281729271a82182a072a0873082b681948673807380a29172a051a82171b063b8a8b782b687658194867397a26572a17291728172b052b27171b082a072a06370b31063b8a8b782b6a2b587658673807397a265723172a0726072b052b271b071a05172a0b31092a6a2b5b1a5a1758765a672b071a05171b0637065206372a1723172a0726072b052b271b0713270217071207210a2b572b5b1a571a5b275a175b052b2717210a1b7712072b571a5a152b2512150)) = box30328_18_gram265_run0 := by decide +kernel

private def box30328_18_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram265_run0.bind (run row30328Orientation.signs 32 0x918498a2a872987281729271a82182a072a0873082b681948673807380a29172a051a82171b063b8a8b782b687658194867397a26572a17291728172b052b27171b082a072a06370b31063b8a8b782b6a2b587658673807397a265723172a0726072b052b271b071a05172a0b31092a6a2b5b1a5a1758765a672b071))).map Grid.toRows)
private def box30328_18_gram265_run32 : Option (Grid 12) := box30328_18_gram265_run32Rows.map Grid.ofRows
private theorem box30328_18_gram265_run32_eq : (box30328_18_gram265_run0.bind (run row30328Orientation.signs 32 0x918498a2a872987281729271a82182a072a0873082b681948673807380a29172a051a82171b063b8a8b782b687658194867397a26572a17291728172b052b27171b082a072a06370b31063b8a8b782b6a2b587658673807397a265723172a0726072b052b271b071a05172a0b31092a6a2b5b1a5a1758765a672b071)) = box30328_18_gram265_run32 := by decide +kernel

private def box30328_18_gram265_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram265_run32.bind (run row30328Orientation.signs 30 0x918498a2a872987281729271a82182a072a0873082b681948673807380a29172a051a82171b063b8a8b782b687658194867397a26572a17291728172))).map Grid.toRows)
private def box30328_18_gram265_run64 : Option (Grid 12) := box30328_18_gram265_run64Rows.map Grid.ofRows
private theorem box30328_18_gram265_run64_eq : (box30328_18_gram265_run32.bind (run row30328Orientation.signs 30 0x918498a2a872987281729271a82182a072a0873082b681948673807380a29172a051a82171b063b8a8b782b687658194867397a26572a17291728172)) = box30328_18_gram265_run64 := by decide +kernel

private theorem box30328_18_gram265_run : box30328_18_gram263_right.bind (run row30328Orientation.signs 94 0x918498a2a872987281729271a82182a072a0873082b681948673807380a29172a051a82171b063b8a8b782b687658194867397a26572a17291728172b052b27171b082a072a06370b31063b8a8b782b6a2b587658673807397a265723172a0726072b052b271b071a05172a0b31092a6a2b5b1a5a1758765a672b071a05171b0637065206372a1723172a0726072b052b271b0713270217071207210a2b572b5b1a571a5b275a175b052b2717210a1b7712072b571a5a152b2512150) = box30328_18_gram265_run64 :=
  run_from_eq row30328Orientation.signs 32 62 0x918498a2a872987281729271a82182a072a0873082b681948673807380a29172a051a82171b063b8a8b782b687658194867397a26572a17291728172b052b27171b082a072a06370b31063b8a8b782b6a2b587658673807397a265723172a0726072b052b271b071a05172a0b31092a6a2b5b1a5a1758765a672b071a05171b0637065206372a1723172a0726072b052b271b0713270217071207210a2b572b5b1a571a5b275a175b052b2717210a1b7712072b571a5a152b2512150 box30328_18_gram265_run0_eq (run_from_eq row30328Orientation.signs 32 30 0x918498a2a872987281729271a82182a072a0873082b681948673807380a29172a051a82171b063b8a8b782b687658194867397a26572a17291728172b052b27171b082a072a06370b31063b8a8b782b6a2b587658673807397a265723172a0726072b052b271b071a05172a0b31092a6a2b5b1a5a1758765a672b071 box30328_18_gram265_run32_eq (box30328_18_gram265_run64_eq))

def box30328_18_gram265 : Tree 12 := .close 94 0x918498a2a872987281729271a82182a072a0873082b681948673807380a29172a051a82171b063b8a8b782b687658194867397a26572a17291728172b052b27171b082a072a06370b31063b8a8b782b6a2b587658673807397a265723172a0726072b052b271b071a05172a0b31092a6a2b5b1a5a1758765a672b071a05171b0637065206372a1723172a0726072b052b271b0713270217071207210a2b572b5b1a571a5b275a175b052b2717210a1b7712072b571a5a152b2512150
private theorem box30328_18_gram265_checked : box30328_18_gram265.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram263_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram265_run (by decide +kernel)

def box30328_18_gram263 : Tree 12 := .split 1 0xba75 0 5 (195798766917345) box30328_18_gram264 box30328_18_gram265
private theorem box30328_18_gram263_checked : box30328_18_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram257_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram263_run box30328_18_gram263_left_eq box30328_18_gram263_right_eq box30328_18_gram264_checked box30328_18_gram265_checked

def box30328_18_gram257 : Tree 12 := .split 0 0x0 5 7 (-143175304169175) box30328_18_gram258 box30328_18_gram263
private theorem box30328_18_gram257_checked : box30328_18_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram253_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram257_run box30328_18_gram257_left_eq box30328_18_gram257_right_eq box30328_18_gram258_checked box30328_18_gram263_checked

def box30328_18_gram253 : Tree 12 := .split 3 0xa152b2512150 0 7 (46314921535971) box30328_18_gram254 box30328_18_gram257
private theorem box30328_18_gram253_checked : box30328_18_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram247_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram253_run box30328_18_gram253_left_eq box30328_18_gram253_right_eq box30328_18_gram254_checked box30328_18_gram257_checked

def box30328_18_gram247 : Tree 12 := .split 0 0x0 0 5 (184300009580316) box30328_18_gram248 box30328_18_gram253
theorem box30328_18_gram247_checked : box30328_18_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram223_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram247_run box30328_18_gram247_left_eq box30328_18_gram247_right_eq box30328_18_gram248_checked box30328_18_gram253_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
