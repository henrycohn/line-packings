module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_31_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram622_right.bind (run row30328Orientation.signs 7 0xa17272b571a5b251725071502150))).map Grid.toRows)
private def box30328_31_gram632_run0 : Option (Grid 12) := box30328_31_gram632_run0Rows.map Grid.ofRows
private theorem box30328_31_gram632_run0_eq : (box30328_31_gram622_right.bind (run row30328Orientation.signs 7 0xa17272b571a5b251725071502150)) = box30328_31_gram632_run0 := by decide +kernel

private theorem box30328_31_gram632_run : box30328_31_gram622_right.bind (run row30328Orientation.signs 7 0xa17272b571a5b251725071502150) = box30328_31_gram632_run0 :=
  box30328_31_gram632_run0_eq

private def box30328_31_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram632_run0 0 0 0 7 (64039745413261) false).map Grid.toRows)
private def box30328_31_gram632_left : Option (Grid 12) := box30328_31_gram632_leftRows.map Grid.ofRows
private theorem box30328_31_gram632_left_eq : splitChild? row30328Orientation.signs box30328_31_gram632_run0 0 0 0 7 (64039745413261) false = box30328_31_gram632_left := by decide +kernel

private def box30328_31_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram632_run0 0 0 0 7 (64039745413261) true).map Grid.toRows)
private def box30328_31_gram632_right : Option (Grid 12) := box30328_31_gram632_rightRows.map Grid.ofRows
private theorem box30328_31_gram632_right_eq : splitChild? row30328Orientation.signs box30328_31_gram632_run0 0 0 0 7 (64039745413261) true = box30328_31_gram632_right := by decide +kernel

private def box30328_31_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram632_left.bind (run row30328Orientation.signs 28 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5a051a1b0a0b5b052b2a0b0a5a051a1b0a0b5b052b2a0a0b5b0a5b052a051))).map Grid.toRows)
private def box30328_31_gram633_run0 : Option (Grid 12) := box30328_31_gram633_run0Rows.map Grid.ofRows
private theorem box30328_31_gram633_run0_eq : (box30328_31_gram632_left.bind (run row30328Orientation.signs 28 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5a051a1b0a0b5b052b2a0b0a5a051a1b0a0b5b052b2a0a0b5b0a5b052a051)) = box30328_31_gram633_run0 := by decide +kernel

private theorem box30328_31_gram633_run : box30328_31_gram632_left.bind (run row30328Orientation.signs 28 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5a051a1b0a0b5b052b2a0b0a5a051a1b0a0b5b052b2a0a0b5b0a5b052a051) = box30328_31_gram633_run0 :=
  box30328_31_gram633_run0_eq

private def box30328_31_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram633_run0 0 0 5 7 (-160472443225627) false).map Grid.toRows)
private def box30328_31_gram633_left : Option (Grid 12) := box30328_31_gram633_leftRows.map Grid.ofRows
private theorem box30328_31_gram633_left_eq : splitChild? row30328Orientation.signs box30328_31_gram633_run0 0 0 5 7 (-160472443225627) false = box30328_31_gram633_left := by decide +kernel

private def box30328_31_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram633_run0 0 0 5 7 (-160472443225627) true).map Grid.toRows)
private def box30328_31_gram633_right : Option (Grid 12) := box30328_31_gram633_rightRows.map Grid.ofRows
private theorem box30328_31_gram633_right_eq : splitChild? row30328Orientation.signs box30328_31_gram633_run0 0 0 5 7 (-160472443225627) true = box30328_31_gram633_right := by decide +kernel

private def box30328_31_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram633_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram634_run0 : Option (Grid 12) := box30328_31_gram634_run0Rows.map Grid.ofRows
private theorem box30328_31_gram634_run0_eq : (box30328_31_gram633_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram634_run0 := by decide +kernel

private theorem box30328_31_gram634_run : box30328_31_gram633_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram634_run0 :=
  box30328_31_gram634_run0_eq

def box30328_31_gram634 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram634_checked : box30328_31_gram634.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram633_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram634_run (by decide +kernel)

private def box30328_31_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram633_right.bind (run row30328Orientation.signs 32 0x63b8b3a7a2b5b1a58673a072b052a051a1b0b2a0a370b31063b831b7b3a7a2b5b1a5a072b052b071a051a1b0b2a0a370b310a2b5b1a5b052a051a1b0b2a0a072b052b071a051a1b0b2a082a0637082b6a2b5b1a5a1758673a0726072b052b271b071a051637032703170712031207210a2b5b1a5b275a175217563726072715232707210a8b772b571a5ba7580738753a1b0b2a05370))).map Grid.toRows)
private def box30328_31_gram635_run0 : Option (Grid 12) := box30328_31_gram635_run0Rows.map Grid.ofRows
private theorem box30328_31_gram635_run0_eq : (box30328_31_gram633_right.bind (run row30328Orientation.signs 32 0x63b8b3a7a2b5b1a58673a072b052a051a1b0b2a0a370b31063b831b7b3a7a2b5b1a5a072b052b071a051a1b0b2a0a370b310a2b5b1a5b052a051a1b0b2a0a072b052b071a051a1b0b2a082a0637082b6a2b5b1a5a1758673a0726072b052b271b071a051637032703170712031207210a2b5b1a5b275a175217563726072715232707210a8b772b571a5ba7580738753a1b0b2a05370)) = box30328_31_gram635_run0 := by decide +kernel

private def box30328_31_gram635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram635_run0.bind (run row30328Orientation.signs 32 0x63b8b3a7a2b5b1a58673a072b052a051a1b0b2a0a370b31063b831b7b3a7a2b5b1a5a072b052b071a051a1b0b2a0a370b310a2b5b1a5b052a051a1b0b2a0a072b052b071a051a1b0b2a082a0637082b6a2b5b1a5a175))).map Grid.toRows)
private def box30328_31_gram635_run32 : Option (Grid 12) := box30328_31_gram635_run32Rows.map Grid.ofRows
private theorem box30328_31_gram635_run32_eq : (box30328_31_gram635_run0.bind (run row30328Orientation.signs 32 0x63b8b3a7a2b5b1a58673a072b052a051a1b0b2a0a370b31063b831b7b3a7a2b5b1a5a072b052b071a051a1b0b2a0a370b310a2b5b1a5b052a051a1b0b2a0a072b052b071a051a1b0b2a082a0637082b6a2b5b1a5a175)) = box30328_31_gram635_run32 := by decide +kernel

private def box30328_31_gram635_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram635_run32.bind (run row30328Orientation.signs 11 0x63b8b3a7a2b5b1a58673a072b052a051a1b0b2a0a370))).map Grid.toRows)
private def box30328_31_gram635_run64 : Option (Grid 12) := box30328_31_gram635_run64Rows.map Grid.ofRows
private theorem box30328_31_gram635_run64_eq : (box30328_31_gram635_run32.bind (run row30328Orientation.signs 11 0x63b8b3a7a2b5b1a58673a072b052a051a1b0b2a0a370)) = box30328_31_gram635_run64 := by decide +kernel

private theorem box30328_31_gram635_run : box30328_31_gram633_right.bind (run row30328Orientation.signs 75 0x63b8b3a7a2b5b1a58673a072b052a051a1b0b2a0a370b31063b831b7b3a7a2b5b1a5a072b052b071a051a1b0b2a0a370b310a2b5b1a5b052a051a1b0b2a0a072b052b071a051a1b0b2a082a0637082b6a2b5b1a5a1758673a0726072b052b271b071a051637032703170712031207210a2b5b1a5b275a175217563726072715232707210a8b772b571a5ba7580738753a1b0b2a05370) = box30328_31_gram635_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x63b8b3a7a2b5b1a58673a072b052a051a1b0b2a0a370b31063b831b7b3a7a2b5b1a5a072b052b071a051a1b0b2a0a370b310a2b5b1a5b052a051a1b0b2a0a072b052b071a051a1b0b2a082a0637082b6a2b5b1a5a1758673a0726072b052b271b071a051637032703170712031207210a2b5b1a5b275a175217563726072715232707210a8b772b571a5ba7580738753a1b0b2a05370 box30328_31_gram635_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x63b8b3a7a2b5b1a58673a072b052a051a1b0b2a0a370b31063b831b7b3a7a2b5b1a5a072b052b071a051a1b0b2a0a370b310a2b5b1a5b052a051a1b0b2a0a072b052b071a051a1b0b2a082a0637082b6a2b5b1a5a175 box30328_31_gram635_run32_eq (box30328_31_gram635_run64_eq))

private def box30328_31_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram635_run64 0 0 0 5 (204096584101893) false).map Grid.toRows)
private def box30328_31_gram635_left : Option (Grid 12) := box30328_31_gram635_leftRows.map Grid.ofRows
private theorem box30328_31_gram635_left_eq : splitChild? row30328Orientation.signs box30328_31_gram635_run64 0 0 0 5 (204096584101893) false = box30328_31_gram635_left := by decide +kernel

private def box30328_31_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram635_run64 0 0 0 5 (204096584101893) true).map Grid.toRows)
private def box30328_31_gram635_right : Option (Grid 12) := box30328_31_gram635_rightRows.map Grid.ofRows
private theorem box30328_31_gram635_right_eq : splitChild? row30328Orientation.signs box30328_31_gram635_run64 0 0 0 5 (204096584101893) true = box30328_31_gram635_right := by decide +kernel

private def box30328_31_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram635_left.bind (run row30328Orientation.signs 32 0x61a991849872a6729172817261728732927187b0a6b0a1b071b072a0321082b692a68673825397a280a29172a0726072b052b0717251a05187b0a6b0a1b0b2a063703270317087303120531063b881b7b3a782b692a6a2b5b1a58673825397a280a2a672a1723172a07260727152b052b271b0717251a051a1b0a370637032707120b3107210a8b782b692a6a2b5b1a5b27586738073a85387538253a672a172a07260727152b052b271b0717251a051a1b053702150))).map Grid.toRows)
private def box30328_31_gram636_run0 : Option (Grid 12) := box30328_31_gram636_run0Rows.map Grid.ofRows
private theorem box30328_31_gram636_run0_eq : (box30328_31_gram635_left.bind (run row30328Orientation.signs 32 0x61a991849872a6729172817261728732927187b0a6b0a1b071b072a0321082b692a68673825397a280a29172a0726072b052b0717251a05187b0a6b0a1b0b2a063703270317087303120531063b881b7b3a782b692a6a2b5b1a58673825397a280a2a672a1723172a07260727152b052b271b0717251a051a1b0a370637032707120b3107210a8b782b692a6a2b5b1a5b27586738073a85387538253a672a172a07260727152b052b271b0717251a051a1b053702150)) = box30328_31_gram636_run0 := by decide +kernel

private def box30328_31_gram636_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram636_run0.bind (run row30328Orientation.signs 32 0x61a991849872a6729172817261728732927187b0a6b0a1b071b072a0321082b692a68673825397a280a29172a0726072b052b0717251a05187b0a6b0a1b0b2a063703270317087303120531063b881b7b3a782b692a6a2b5b1a58673825397a280a2a672a1723172a07260727152b052b271b0717251))).map Grid.toRows)
private def box30328_31_gram636_run32 : Option (Grid 12) := box30328_31_gram636_run32Rows.map Grid.ofRows
private theorem box30328_31_gram636_run32_eq : (box30328_31_gram636_run0.bind (run row30328Orientation.signs 32 0x61a991849872a6729172817261728732927187b0a6b0a1b071b072a0321082b692a68673825397a280a29172a0726072b052b0717251a05187b0a6b0a1b0b2a063703270317087303120531063b881b7b3a782b692a6a2b5b1a58673825397a280a2a672a1723172a07260727152b052b271b0717251)) = box30328_31_gram636_run32 := by decide +kernel

private def box30328_31_gram636_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram636_run32.bind (run row30328Orientation.signs 27 0x61a991849872a6729172817261728732927187b0a6b0a1b071b072a0321082b692a68673825397a280a29172a0726072b052b0717251))).map Grid.toRows)
private def box30328_31_gram636_run64 : Option (Grid 12) := box30328_31_gram636_run64Rows.map Grid.ofRows
private theorem box30328_31_gram636_run64_eq : (box30328_31_gram636_run32.bind (run row30328Orientation.signs 27 0x61a991849872a6729172817261728732927187b0a6b0a1b071b072a0321082b692a68673825397a280a29172a0726072b052b0717251)) = box30328_31_gram636_run64 := by decide +kernel

private theorem box30328_31_gram636_run : box30328_31_gram635_left.bind (run row30328Orientation.signs 91 0x61a991849872a6729172817261728732927187b0a6b0a1b071b072a0321082b692a68673825397a280a29172a0726072b052b0717251a05187b0a6b0a1b0b2a063703270317087303120531063b881b7b3a782b692a6a2b5b1a58673825397a280a2a672a1723172a07260727152b052b271b0717251a051a1b0a370637032707120b3107210a8b782b692a6a2b5b1a5b27586738073a85387538253a672a172a07260727152b052b271b0717251a051a1b053702150) = box30328_31_gram636_run64 :=
  run_from_eq row30328Orientation.signs 32 59 0x61a991849872a6729172817261728732927187b0a6b0a1b071b072a0321082b692a68673825397a280a29172a0726072b052b0717251a05187b0a6b0a1b0b2a063703270317087303120531063b881b7b3a782b692a6a2b5b1a58673825397a280a2a672a1723172a07260727152b052b271b0717251a051a1b0a370637032707120b3107210a8b782b692a6a2b5b1a5b27586738073a85387538253a672a172a07260727152b052b271b0717251a051a1b053702150 box30328_31_gram636_run0_eq (run_from_eq row30328Orientation.signs 32 27 0x61a991849872a6729172817261728732927187b0a6b0a1b071b072a0321082b692a68673825397a280a29172a0726072b052b0717251a05187b0a6b0a1b0b2a063703270317087303120531063b881b7b3a782b692a6a2b5b1a58673825397a280a2a672a1723172a07260727152b052b271b0717251 box30328_31_gram636_run32_eq (box30328_31_gram636_run64_eq))

def box30328_31_gram636 : Tree 12 := .close 91 0x61a991849872a6729172817261728732927187b0a6b0a1b071b072a0321082b692a68673825397a280a29172a0726072b052b0717251a05187b0a6b0a1b0b2a063703270317087303120531063b881b7b3a782b692a6a2b5b1a58673825397a280a2a672a1723172a07260727152b052b271b0717251a051a1b0a370637032707120b3107210a8b782b692a6a2b5b1a5b27586738073a85387538253a672a172a07260727152b052b271b0717251a051a1b053702150
private theorem box30328_31_gram636_checked : box30328_31_gram636.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram635_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram636_run (by decide +kernel)

private def box30328_31_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram635_right.bind (run row30328Orientation.signs 32 0x91849872917281728732927172518730321082b686738073825397a280a2637032703170312063b881b782b692a6a2b5a8538753a6726072b3527152b271725153703270725071502150))).map Grid.toRows)
private def box30328_31_gram637_run0 : Option (Grid 12) := box30328_31_gram637_run0Rows.map Grid.ofRows
private theorem box30328_31_gram637_run0_eq : (box30328_31_gram635_right.bind (run row30328Orientation.signs 32 0x91849872917281728732927172518730321082b686738073825397a280a2637032703170312063b881b782b692a6a2b5a8538753a6726072b3527152b271725153703270725071502150)) = box30328_31_gram637_run0 := by decide +kernel

private def box30328_31_gram637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram637_run0.bind (run row30328Orientation.signs 5 0x91849872917281728732))).map Grid.toRows)
private def box30328_31_gram637_run32 : Option (Grid 12) := box30328_31_gram637_run32Rows.map Grid.ofRows
private theorem box30328_31_gram637_run32_eq : (box30328_31_gram637_run0.bind (run row30328Orientation.signs 5 0x91849872917281728732)) = box30328_31_gram637_run32 := by decide +kernel

private theorem box30328_31_gram637_run : box30328_31_gram635_right.bind (run row30328Orientation.signs 37 0x91849872917281728732927172518730321082b686738073825397a280a2637032703170312063b881b782b692a6a2b5a8538753a6726072b3527152b271725153703270725071502150) = box30328_31_gram637_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x91849872917281728732927172518730321082b686738073825397a280a2637032703170312063b881b782b692a6a2b5a8538753a6726072b3527152b271725153703270725071502150 box30328_31_gram637_run0_eq (box30328_31_gram637_run32_eq)

def box30328_31_gram637 : Tree 12 := .close 37 0x91849872917281728732927172518730321082b686738073825397a280a2637032703170312063b881b782b692a6a2b5a8538753a6726072b3527152b271725153703270725071502150
private theorem box30328_31_gram637_checked : box30328_31_gram637.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram635_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram637_run (by decide +kernel)

def box30328_31_gram635 : Tree 12 := .split 75 0x63b8b3a7a2b5b1a58673a072b052a051a1b0b2a0a370b31063b831b7b3a7a2b5b1a5a072b052b071a051a1b0b2a0a370b310a2b5b1a5b052a051a1b0b2a0a072b052b071a051a1b0b2a082a0637082b6a2b5b1a5a1758673a0726072b052b271b071a051637032703170712031207210a2b5b1a5b275a175217563726072715232707210a8b772b571a5ba7580738753a1b0b2a05370 0 5 (204096584101893) box30328_31_gram636 box30328_31_gram637
private theorem box30328_31_gram635_checked : box30328_31_gram635.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram633_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram635_run box30328_31_gram635_left_eq box30328_31_gram635_right_eq box30328_31_gram636_checked box30328_31_gram637_checked

def box30328_31_gram633 : Tree 12 := .split 28 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5a051a1b0a0b5b052b2a0b0a5a051a1b0a0b5b052b2a0a0b5b0a5b052a051 5 7 (-160472443225627) box30328_31_gram634 box30328_31_gram635
private theorem box30328_31_gram633_checked : box30328_31_gram633.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram632_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram633_run box30328_31_gram633_left_eq box30328_31_gram633_right_eq box30328_31_gram634_checked box30328_31_gram635_checked

private def box30328_31_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram632_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram638_run0 : Option (Grid 12) := box30328_31_gram638_run0Rows.map Grid.ofRows
private theorem box30328_31_gram638_run0_eq : (box30328_31_gram632_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram638_run0 := by decide +kernel

private theorem box30328_31_gram638_run : box30328_31_gram632_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram638_run0 :=
  box30328_31_gram638_run0_eq

def box30328_31_gram638 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram638_checked : box30328_31_gram638.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram632_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram638_run (by decide +kernel)

def box30328_31_gram632 : Tree 12 := .split 7 0xa17272b571a5b251725071502150 0 7 (64039745413261) box30328_31_gram633 box30328_31_gram638
theorem box30328_31_gram632_checked : box30328_31_gram632.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram622_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram632_run box30328_31_gram632_left_eq box30328_31_gram632_right_eq box30328_31_gram633_checked box30328_31_gram638_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
