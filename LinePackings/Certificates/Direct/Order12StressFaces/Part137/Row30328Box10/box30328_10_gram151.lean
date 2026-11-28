module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

/-! # Gram checks for row 30328 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_10_gram151_run : box30328_10_gram150_left.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram150_left :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram150_left

private def box30328_10_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram150_left 0 0 5 7 (-161311345794201) false).map Grid.toRows)
private def box30328_10_gram151_left : Option (Grid 12) := box30328_10_gram151_leftRows.map Grid.ofRows
private theorem box30328_10_gram151_left_eq : splitChild? row30328Orientation.signs box30328_10_gram150_left 0 0 5 7 (-161311345794201) false = box30328_10_gram151_left := by decide +kernel

private def box30328_10_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram150_left 0 0 5 7 (-161311345794201) true).map Grid.toRows)
private def box30328_10_gram151_right : Option (Grid 12) := box30328_10_gram151_rightRows.map Grid.ofRows
private theorem box30328_10_gram151_right_eq : splitChild? row30328Orientation.signs box30328_10_gram150_left 0 0 5 7 (-161311345794201) true = box30328_10_gram151_right := by decide +kernel

private def box30328_10_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram151_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_10_gram152_run0 : Option (Grid 12) := box30328_10_gram152_run0Rows.map Grid.ofRows
private theorem box30328_10_gram152_run0_eq : (box30328_10_gram151_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_10_gram152_run0 := by decide +kernel

private theorem box30328_10_gram152_run : box30328_10_gram151_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_10_gram152_run0 :=
  box30328_10_gram152_run0_eq

private def box30328_10_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram152_run0 0 0 0 5 (182465252328023) false).map Grid.toRows)
private def box30328_10_gram152_left : Option (Grid 12) := box30328_10_gram152_leftRows.map Grid.ofRows
private theorem box30328_10_gram152_left_eq : splitChild? row30328Orientation.signs box30328_10_gram152_run0 0 0 0 5 (182465252328023) false = box30328_10_gram152_left := by decide +kernel

private def box30328_10_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram152_run0 0 0 0 5 (182465252328023) true).map Grid.toRows)
private def box30328_10_gram152_right : Option (Grid 12) := box30328_10_gram152_rightRows.map Grid.ofRows
private theorem box30328_10_gram152_right_eq : splitChild? row30328Orientation.signs box30328_10_gram152_run0 0 0 0 5 (182465252328023) true = box30328_10_gram152_right := by decide +kernel

private def box30328_10_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram152_left.bind (run row30328Orientation.signs 6 0x6120a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_10_gram153_run0 : Option (Grid 12) := box30328_10_gram153_run0Rows.map Grid.ofRows
private theorem box30328_10_gram153_run0_eq : (box30328_10_gram152_left.bind (run row30328Orientation.signs 6 0x6120a0b5b0a5b052a0512150)) = box30328_10_gram153_run0 := by decide +kernel

private theorem box30328_10_gram153_run : box30328_10_gram152_left.bind (run row30328Orientation.signs 6 0x6120a0b5b0a5b052a0512150) = box30328_10_gram153_run0 :=
  box30328_10_gram153_run0_eq

private def box30328_10_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram153_run0 0 0 0 7 (42338082536305) false).map Grid.toRows)
private def box30328_10_gram153_left : Option (Grid 12) := box30328_10_gram153_leftRows.map Grid.ofRows
private theorem box30328_10_gram153_left_eq : splitChild? row30328Orientation.signs box30328_10_gram153_run0 0 0 0 7 (42338082536305) false = box30328_10_gram153_left := by decide +kernel

private def box30328_10_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram153_run0 0 0 0 7 (42338082536305) true).map Grid.toRows)
private def box30328_10_gram153_right : Option (Grid 12) := box30328_10_gram153_rightRows.map Grid.ofRows
private theorem box30328_10_gram153_right_eq : splitChild? row30328Orientation.signs box30328_10_gram153_run0 0 0 0 7 (42338082536305) true = box30328_10_gram153_right := by decide +kernel

private def box30328_10_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram153_left.bind (run row30328Orientation.signs 32 0xb71071a2b0a2a172a2b172b1a0b1b271b071a1b071b072a0ba70a270b170217072b571a5a172a072b052b271b071a051a1b071b072a0ba70712072b571a5a172a072b052b27172a07120))).map Grid.toRows)
private def box30328_10_gram154_run0 : Option (Grid 12) := box30328_10_gram154_run0Rows.map Grid.ofRows
private theorem box30328_10_gram154_run0_eq : (box30328_10_gram153_left.bind (run row30328Orientation.signs 32 0xb71071a2b0a2a172a2b172b1a0b1b271b071a1b071b072a0ba70a270b170217072b571a5a172a072b052b271b071a051a1b071b072a0ba70712072b571a5a172a072b052b27172a07120)) = box30328_10_gram154_run0 := by decide +kernel

private def box30328_10_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram154_run0.bind (run row30328Orientation.signs 5 0xb71071a2b0a2a172a2b1))).map Grid.toRows)
private def box30328_10_gram154_run32 : Option (Grid 12) := box30328_10_gram154_run32Rows.map Grid.ofRows
private theorem box30328_10_gram154_run32_eq : (box30328_10_gram154_run0.bind (run row30328Orientation.signs 5 0xb71071a2b0a2a172a2b1)) = box30328_10_gram154_run32 := by decide +kernel

private theorem box30328_10_gram154_run : box30328_10_gram153_left.bind (run row30328Orientation.signs 37 0xb71071a2b0a2a172a2b172b1a0b1b271b071a1b071b072a0ba70a270b170217072b571a5a172a072b052b271b071a051a1b071b072a0ba70712072b571a5a172a072b052b27172a07120) = box30328_10_gram154_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0xb71071a2b0a2a172a2b172b1a0b1b271b071a1b071b072a0ba70a270b170217072b571a5a172a072b052b271b071a051a1b071b072a0ba70712072b571a5a172a072b052b27172a07120 box30328_10_gram154_run0_eq (box30328_10_gram154_run32_eq)

def box30328_10_gram154 : Tree 12 := .close 37 0xb71071a2b0a2a172a2b172b1a0b1b271b071a1b071b072a0ba70a270b170217072b571a5a172a072b052b271b071a051a1b071b072a0ba70712072b571a5a172a072b052b27172a07120
private theorem box30328_10_gram154_checked : box30328_10_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram153_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram154_run (by decide +kernel)

private theorem box30328_10_gram155_run : box30328_10_gram153_right.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram153_right :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram153_right

private def box30328_10_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram153_right 0 0 5 7 (-183565563210422) false).map Grid.toRows)
private def box30328_10_gram155_left : Option (Grid 12) := box30328_10_gram155_leftRows.map Grid.ofRows
private theorem box30328_10_gram155_left_eq : splitChild? row30328Orientation.signs box30328_10_gram153_right 0 0 5 7 (-183565563210422) false = box30328_10_gram155_left := by decide +kernel

private def box30328_10_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram153_right 0 0 5 7 (-183565563210422) true).map Grid.toRows)
private def box30328_10_gram155_right : Option (Grid 12) := box30328_10_gram155_rightRows.map Grid.ofRows
private theorem box30328_10_gram155_right_eq : splitChild? row30328Orientation.signs box30328_10_gram153_right 0 0 5 7 (-183565563210422) true = box30328_10_gram155_right := by decide +kernel

private def box30328_10_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram155_left.bind (run row30328Orientation.signs 32 0x7062605260717261762176b072a0a2707160651021ba61a965b2a67291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba90a2a0726072b052b071a051ba2176b0a1b071b0b2a072a0ba70a270b170a0726072b052b271b071a051ba21a1b071b072a092a672b571a5a672a072b052b271b071a051a1b071b072a0a67071a5a0726072b052a05121ba72b5a1b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_10_gram156_run0 : Option (Grid 12) := box30328_10_gram156_run0Rows.map Grid.ofRows
private theorem box30328_10_gram156_run0_eq : (box30328_10_gram155_left.bind (run row30328Orientation.signs 32 0x7062605260717261762176b072a0a2707160651021ba61a965b2a67291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba90a2a0726072b052b071a051ba2176b0a1b071b0b2a072a0ba70a270b170a0726072b052b271b071a051ba21a1b071b072a092a672b571a5a672a072b052b271b071a051a1b071b072a0a67071a5a0726072b052a05121ba72b5a1b5b2a5b0a5ba75)) = box30328_10_gram156_run0 := by decide +kernel

private def box30328_10_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram156_run0.bind (run row30328Orientation.signs 32 0x7062605260717261762176b072a0a2707160651021ba61a965b2a67291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba90a2a0726072b052b071a051ba2176b0a1b071b0b2a072a0ba70a270b170a0726072))).map Grid.toRows)
private def box30328_10_gram156_run32 : Option (Grid 12) := box30328_10_gram156_run32Rows.map Grid.ofRows
private theorem box30328_10_gram156_run32_eq : (box30328_10_gram156_run0.bind (run row30328Orientation.signs 32 0x7062605260717261762176b072a0a2707160651021ba61a965b2a67291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba90a2a0726072b052b071a051ba2176b0a1b071b0b2a072a0ba70a270b170a0726072)) = box30328_10_gram156_run32 := by decide +kernel

private def box30328_10_gram156_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram156_run32.bind (run row30328Orientation.signs 17 0x7062605260717261762176b072a0a2707160651021ba61a965b2a67291726172a072))).map Grid.toRows)
private def box30328_10_gram156_run64 : Option (Grid 12) := box30328_10_gram156_run64Rows.map Grid.ofRows
private theorem box30328_10_gram156_run64_eq : (box30328_10_gram156_run32.bind (run row30328Orientation.signs 17 0x7062605260717261762176b072a0a2707160651021ba61a965b2a67291726172a072)) = box30328_10_gram156_run64 := by decide +kernel

private theorem box30328_10_gram156_run : box30328_10_gram155_left.bind (run row30328Orientation.signs 81 0x7062605260717261762176b072a0a2707160651021ba61a965b2a67291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba90a2a0726072b052b071a051ba2176b0a1b071b0b2a072a0ba70a270b170a0726072b052b271b071a051ba21a1b071b072a092a672b571a5a672a072b052b271b071a051a1b071b072a0a67071a5a0726072b052a05121ba72b5a1b5b2a5b0a5ba75) = box30328_10_gram156_run64 :=
  run_from_eq row30328Orientation.signs 32 49 0x7062605260717261762176b072a0a2707160651021ba61a965b2a67291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba90a2a0726072b052b071a051ba2176b0a1b071b0b2a072a0ba70a270b170a0726072b052b271b071a051ba21a1b071b072a092a672b571a5a672a072b052b271b071a051a1b071b072a0a67071a5a0726072b052a05121ba72b5a1b5b2a5b0a5ba75 box30328_10_gram156_run0_eq (run_from_eq row30328Orientation.signs 32 17 0x7062605260717261762176b072a0a2707160651021ba61a965b2a67291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba90a2a0726072b052b071a051ba2176b0a1b071b0b2a072a0ba70a270b170a0726072 box30328_10_gram156_run32_eq (box30328_10_gram156_run64_eq))

def box30328_10_gram156 : Tree 12 := .close 81 0x7062605260717261762176b072a0a2707160651021ba61a965b2a67291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba90a2a0726072b052b071a051ba2176b0a1b071b0b2a072a0ba70a270b170a0726072b052b271b071a051ba21a1b071b072a092a672b571a5a672a072b052b271b071a051a1b071b072a0a67071a5a0726072b052a05121ba72b5a1b5b2a5b0a5ba75
private theorem box30328_10_gram156_checked : box30328_10_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram155_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram156_run (by decide +kernel)

private def box30328_10_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram155_right.bind (run row30328Orientation.signs 32 0x762176b072a021ba61a970a2a672a17291726172a0726072b052b071a051ba21a6b0a1b071b097a0b2a072a0ba70a270217072b571a590a2a0726072b052b271b071a051a1b071b072a092a672b571a5a672a172a072b052b271b071a05172a0712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_10_gram157_run0 : Option (Grid 12) := box30328_10_gram157_run0Rows.map Grid.ofRows
private theorem box30328_10_gram157_run0_eq : (box30328_10_gram155_right.bind (run row30328Orientation.signs 32 0x762176b072a021ba61a970a2a672a17291726172a0726072b052b071a051ba21a6b0a1b071b097a0b2a072a0ba70a270217072b571a590a2a0726072b052b271b071a051a1b071b072a092a672b571a5a672a172a072b052b271b071a05172a0712072b5a1b5a0b5b2a571a5ba75)) = box30328_10_gram157_run0 := by decide +kernel

private def box30328_10_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram157_run0.bind (run row30328Orientation.signs 23 0x762176b072a021ba61a970a2a672a17291726172a0726072b052b071a051ba21a6b0a1b071b097a0b2a072a0ba70))).map Grid.toRows)
private def box30328_10_gram157_run32 : Option (Grid 12) := box30328_10_gram157_run32Rows.map Grid.ofRows
private theorem box30328_10_gram157_run32_eq : (box30328_10_gram157_run0.bind (run row30328Orientation.signs 23 0x762176b072a021ba61a970a2a672a17291726172a0726072b052b071a051ba21a6b0a1b071b097a0b2a072a0ba70)) = box30328_10_gram157_run32 := by decide +kernel

private theorem box30328_10_gram157_run : box30328_10_gram155_right.bind (run row30328Orientation.signs 55 0x762176b072a021ba61a970a2a672a17291726172a0726072b052b071a051ba21a6b0a1b071b097a0b2a072a0ba70a270217072b571a590a2a0726072b052b271b071a051a1b071b072a092a672b571a5a672a172a072b052b271b071a05172a0712072b5a1b5a0b5b2a571a5ba75) = box30328_10_gram157_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x762176b072a021ba61a970a2a672a17291726172a0726072b052b071a051ba21a6b0a1b071b097a0b2a072a0ba70a270217072b571a590a2a0726072b052b271b071a051a1b071b072a092a672b571a5a672a172a072b052b271b071a05172a0712072b5a1b5a0b5b2a571a5ba75 box30328_10_gram157_run0_eq (box30328_10_gram157_run32_eq)

def box30328_10_gram157 : Tree 12 := .close 55 0x762176b072a021ba61a970a2a672a17291726172a0726072b052b071a051ba21a6b0a1b071b097a0b2a072a0ba70a270217072b571a590a2a0726072b052b271b071a051a1b071b072a092a672b571a5a672a172a072b052b271b071a05172a0712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_10_gram157_checked : box30328_10_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram155_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram157_run (by decide +kernel)

def box30328_10_gram155 : Tree 12 := .split 0 0x0 5 7 (-183565563210422) box30328_10_gram156 box30328_10_gram157
private theorem box30328_10_gram155_checked : box30328_10_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram153_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram155_run box30328_10_gram155_left_eq box30328_10_gram155_right_eq box30328_10_gram156_checked box30328_10_gram157_checked

def box30328_10_gram153 : Tree 12 := .split 6 0x6120a0b5b0a5b052a0512150 0 7 (42338082536305) box30328_10_gram154 box30328_10_gram155
private theorem box30328_10_gram153_checked : box30328_10_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram152_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram153_run box30328_10_gram153_left_eq box30328_10_gram153_right_eq box30328_10_gram154_checked box30328_10_gram155_checked

private def box30328_10_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram152_right.bind (run row30328Orientation.signs 5 0xa0516120a1b2a0522150))).map Grid.toRows)
private def box30328_10_gram158_run0 : Option (Grid 12) := box30328_10_gram158_run0Rows.map Grid.ofRows
private theorem box30328_10_gram158_run0_eq : (box30328_10_gram152_right.bind (run row30328Orientation.signs 5 0xa0516120a1b2a0522150)) = box30328_10_gram158_run0 := by decide +kernel

private theorem box30328_10_gram158_run : box30328_10_gram152_right.bind (run row30328Orientation.signs 5 0xa0516120a1b2a0522150) = box30328_10_gram158_run0 :=
  box30328_10_gram158_run0_eq

private def box30328_10_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram158_run0 0 0 0 7 (42338082536305) false).map Grid.toRows)
private def box30328_10_gram158_left : Option (Grid 12) := box30328_10_gram158_leftRows.map Grid.ofRows
private theorem box30328_10_gram158_left_eq : splitChild? row30328Orientation.signs box30328_10_gram158_run0 0 0 0 7 (42338082536305) false = box30328_10_gram158_left := by decide +kernel

private def box30328_10_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram158_run0 0 0 0 7 (42338082536305) true).map Grid.toRows)
private def box30328_10_gram158_right : Option (Grid 12) := box30328_10_gram158_rightRows.map Grid.ofRows
private theorem box30328_10_gram158_right_eq : splitChild? row30328Orientation.signs box30328_10_gram158_run0 0 0 0 7 (42338082536305) true = box30328_10_gram158_right := by decide +kernel

private def box30328_10_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram158_left.bind (run row30328Orientation.signs 1 0x72a0))).map Grid.toRows)
private def box30328_10_gram159_run0 : Option (Grid 12) := box30328_10_gram159_run0Rows.map Grid.ofRows
private theorem box30328_10_gram159_run0_eq : (box30328_10_gram158_left.bind (run row30328Orientation.signs 1 0x72a0)) = box30328_10_gram159_run0 := by decide +kernel

private theorem box30328_10_gram159_run : box30328_10_gram158_left.bind (run row30328Orientation.signs 1 0x72a0) = box30328_10_gram159_run0 :=
  box30328_10_gram159_run0_eq

private def box30328_10_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram159_run0 0 0 5 7 (-183565563210422) false).map Grid.toRows)
private def box30328_10_gram159_left : Option (Grid 12) := box30328_10_gram159_leftRows.map Grid.ofRows
private theorem box30328_10_gram159_left_eq : splitChild? row30328Orientation.signs box30328_10_gram159_run0 0 0 5 7 (-183565563210422) false = box30328_10_gram159_left := by decide +kernel

private def box30328_10_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram159_run0 0 0 5 7 (-183565563210422) true).map Grid.toRows)
private def box30328_10_gram159_right : Option (Grid 12) := box30328_10_gram159_rightRows.map Grid.ofRows
private theorem box30328_10_gram159_right_eq : splitChild? row30328Orientation.signs box30328_10_gram159_run0 0 0 5 7 (-183565563210422) true = box30328_10_gram159_right := by decide +kernel

private def box30328_10_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram159_left.bind (run row30328Orientation.signs 32 0xa072a2b172b1a0b172a1b271a1b071b0b170217021ba71a2b0a2a172a072a2b172b1a0b1b271b07121707120721021ba72b571a5b1a2a172b052b271ba217120721021ba72b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_10_gram160_run0 : Option (Grid 12) := box30328_10_gram160_run0Rows.map Grid.ofRows
private theorem box30328_10_gram160_run0_eq : (box30328_10_gram159_left.bind (run row30328Orientation.signs 32 0xa072a2b172b1a0b172a1b271a1b071b0b170217021ba71a2b0a2a172a072a2b172b1a0b1b271b07121707120721021ba72b571a5b1a2a172b052b271ba217120721021ba72b5a1b5b2a571a5ba75)) = box30328_10_gram160_run0 := by decide +kernel

private def box30328_10_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram160_run0.bind (run row30328Orientation.signs 7 0xa072a2b172b1a0b172a1b271a1b0))).map Grid.toRows)
private def box30328_10_gram160_run32 : Option (Grid 12) := box30328_10_gram160_run32Rows.map Grid.ofRows
private theorem box30328_10_gram160_run32_eq : (box30328_10_gram160_run0.bind (run row30328Orientation.signs 7 0xa072a2b172b1a0b172a1b271a1b0)) = box30328_10_gram160_run32 := by decide +kernel

private theorem box30328_10_gram160_run : box30328_10_gram159_left.bind (run row30328Orientation.signs 39 0xa072a2b172b1a0b172a1b271a1b071b0b170217021ba71a2b0a2a172a072a2b172b1a0b1b271b07121707120721021ba72b571a5b1a2a172b052b271ba217120721021ba72b5a1b5b2a571a5ba75) = box30328_10_gram160_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0xa072a2b172b1a0b172a1b271a1b071b0b170217021ba71a2b0a2a172a072a2b172b1a0b1b271b07121707120721021ba72b571a5b1a2a172b052b271ba217120721021ba72b5a1b5b2a571a5ba75 box30328_10_gram160_run0_eq (box30328_10_gram160_run32_eq)

def box30328_10_gram160 : Tree 12 := .close 39 0xa072a2b172b1a0b172a1b271a1b071b0b170217021ba71a2b0a2a172a072a2b172b1a0b1b271b07121707120721021ba72b571a5b1a2a172b052b271ba217120721021ba72b5a1b5b2a571a5ba75
private theorem box30328_10_gram160_checked : box30328_10_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram159_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram160_run (by decide +kernel)

private def box30328_10_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram159_right.bind (run row30328Orientation.signs 29 0x10b7b1a571a2a1727152b052a2b172b1b2717251ba21a1b071b0b170217072b571a5a172a072b052b2717120721021ba72b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_10_gram161_run0 : Option (Grid 12) := box30328_10_gram161_run0Rows.map Grid.ofRows
private theorem box30328_10_gram161_run0_eq : (box30328_10_gram159_right.bind (run row30328Orientation.signs 29 0x10b7b1a571a2a1727152b052a2b172b1b2717251ba21a1b071b0b170217072b571a5a172a072b052b2717120721021ba72b5b2a571a5b0a5ba75)) = box30328_10_gram161_run0 := by decide +kernel

private theorem box30328_10_gram161_run : box30328_10_gram159_right.bind (run row30328Orientation.signs 29 0x10b7b1a571a2a1727152b052a2b172b1b2717251ba21a1b071b0b170217072b571a5a172a072b052b2717120721021ba72b5b2a571a5b0a5ba75) = box30328_10_gram161_run0 :=
  box30328_10_gram161_run0_eq

def box30328_10_gram161 : Tree 12 := .close 29 0x10b7b1a571a2a1727152b052a2b172b1b2717251ba21a1b071b0b170217072b571a5a172a072b052b2717120721021ba72b5b2a571a5b0a5ba75
private theorem box30328_10_gram161_checked : box30328_10_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram159_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram161_run (by decide +kernel)

def box30328_10_gram159 : Tree 12 := .split 1 0x72a0 5 7 (-183565563210422) box30328_10_gram160 box30328_10_gram161
private theorem box30328_10_gram159_checked : box30328_10_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram158_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram159_run box30328_10_gram159_left_eq box30328_10_gram159_right_eq box30328_10_gram160_checked box30328_10_gram161_checked

private theorem box30328_10_gram162_run : box30328_10_gram158_right.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram158_right :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram158_right

private def box30328_10_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram158_right 0 0 5 7 (-183565563210422) false).map Grid.toRows)
private def box30328_10_gram162_left : Option (Grid 12) := box30328_10_gram162_leftRows.map Grid.ofRows
private theorem box30328_10_gram162_left_eq : splitChild? row30328Orientation.signs box30328_10_gram158_right 0 0 5 7 (-183565563210422) false = box30328_10_gram162_left := by decide +kernel

private def box30328_10_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram158_right 0 0 5 7 (-183565563210422) true).map Grid.toRows)
private def box30328_10_gram162_right : Option (Grid 12) := box30328_10_gram162_rightRows.map Grid.ofRows
private theorem box30328_10_gram162_right_eq : splitChild? row30328Orientation.signs box30328_10_gram158_right 0 0 5 7 (-183565563210422) true = box30328_10_gram162_right := by decide +kernel

private def box30328_10_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram162_left.bind (run row30328Orientation.signs 32 0x107570a2a2b1a0b1b2617261a1b061a9a0b5b1a5b0a2a67291726172a2b1a0b1ba21a6b0a1b071b0b2a072a021ba92a6a0b5b1a5b0a597a2b0a2a2b1a0b1ba21a6b0a1b0b2a021ba92a6a0b5b0a5b1a2b0a2a672a172a0726072a2b1a0b1b271b07121ba72b571a5ba75a172b05272b1b27172507150))).map Grid.toRows)
private def box30328_10_gram163_run0 : Option (Grid 12) := box30328_10_gram163_run0Rows.map Grid.ofRows
private theorem box30328_10_gram163_run0_eq : (box30328_10_gram162_left.bind (run row30328Orientation.signs 32 0x107570a2a2b1a0b1b2617261a1b061a9a0b5b1a5b0a2a67291726172a2b1a0b1ba21a6b0a1b071b0b2a072a021ba92a6a0b5b1a5b0a597a2b0a2a2b1a0b1ba21a6b0a1b0b2a021ba92a6a0b5b0a5b1a2b0a2a672a172a0726072a2b1a0b1b271b07121ba72b571a5ba75a172b05272b1b27172507150)) = box30328_10_gram163_run0 := by decide +kernel

private def box30328_10_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram163_run0.bind (run row30328Orientation.signs 27 0x107570a2a2b1a0b1b2617261a1b061a9a0b5b1a5b0a2a67291726172a2b1a0b1ba21a6b0a1b071b0b2a072a021ba92a6a0b5b1a5b0a5))).map Grid.toRows)
private def box30328_10_gram163_run32 : Option (Grid 12) := box30328_10_gram163_run32Rows.map Grid.ofRows
private theorem box30328_10_gram163_run32_eq : (box30328_10_gram163_run0.bind (run row30328Orientation.signs 27 0x107570a2a2b1a0b1b2617261a1b061a9a0b5b1a5b0a2a67291726172a2b1a0b1ba21a6b0a1b071b0b2a072a021ba92a6a0b5b1a5b0a5)) = box30328_10_gram163_run32 := by decide +kernel

private theorem box30328_10_gram163_run : box30328_10_gram162_left.bind (run row30328Orientation.signs 59 0x107570a2a2b1a0b1b2617261a1b061a9a0b5b1a5b0a2a67291726172a2b1a0b1ba21a6b0a1b071b0b2a072a021ba92a6a0b5b1a5b0a597a2b0a2a2b1a0b1ba21a6b0a1b0b2a021ba92a6a0b5b0a5b1a2b0a2a672a172a0726072a2b1a0b1b271b07121ba72b571a5ba75a172b05272b1b27172507150) = box30328_10_gram163_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x107570a2a2b1a0b1b2617261a1b061a9a0b5b1a5b0a2a67291726172a2b1a0b1ba21a6b0a1b071b0b2a072a021ba92a6a0b5b1a5b0a597a2b0a2a2b1a0b1ba21a6b0a1b0b2a021ba92a6a0b5b0a5b1a2b0a2a672a172a0726072a2b1a0b1b271b07121ba72b571a5ba75a172b05272b1b27172507150 box30328_10_gram163_run0_eq (box30328_10_gram163_run32_eq)

def box30328_10_gram163 : Tree 12 := .close 59 0x107570a2a2b1a0b1b2617261a1b061a9a0b5b1a5b0a2a67291726172a2b1a0b1ba21a6b0a1b071b0b2a072a021ba92a6a0b5b1a5b0a597a2b0a2a2b1a0b1ba21a6b0a1b0b2a021ba92a6a0b5b0a5b1a2b0a2a672a172a0726072a2b1a0b1b271b07121ba72b571a5ba75a172b05272b1b27172507150
private theorem box30328_10_gram163_checked : box30328_10_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram162_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram163_run (by decide +kernel)

private def box30328_10_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram162_right.bind (run row30328Orientation.signs 32 0xa096a072607290629271607172617621a6b07160721061a991762176a2b597a2a672a1726172a0726072b062a0b19271b07160719761ba21a6b0a1b0b2a072a0716021ba61a992a6a2b5b1a597a2b0a291726172a0726072b071a051ba21a6b0a1b071b0b2a072a021ba92a6a2b5b1a597a2a672a0726072b052b071a051ba21a6b0a1b071b0b2a072a021ba92a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a021baa0726072b052b271b071a051ba21a1b071b072a0217021ba72b571a5b0a2a672a072b071a051ba21a1b0b2a072a0712021ba71a5b0a2a072a0b1b071a051ba21a1b07120721072b5a0b571a5b052b2a1a05121baa1b5b0a5ba75))).map Grid.toRows)
private def box30328_10_gram164_run0 : Option (Grid 12) := box30328_10_gram164_run0Rows.map Grid.ofRows
private theorem box30328_10_gram164_run0_eq : (box30328_10_gram162_right.bind (run row30328Orientation.signs 32 0xa096a072607290629271607172617621a6b07160721061a991762176a2b597a2a672a1726172a0726072b062a0b19271b07160719761ba21a6b0a1b0b2a072a0716021ba61a992a6a2b5b1a597a2b0a291726172a0726072b071a051ba21a6b0a1b071b0b2a072a021ba92a6a2b5b1a597a2a672a0726072b052b071a051ba21a6b0a1b071b0b2a072a021ba92a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a021baa0726072b052b271b071a051ba21a1b071b072a0217021ba72b571a5b0a2a672a072b071a051ba21a1b0b2a072a0712021ba71a5b0a2a072a0b1b071a051ba21a1b07120721072b5a0b571a5b052b2a1a05121baa1b5b0a5ba75)) = box30328_10_gram164_run0 := by decide +kernel

private def box30328_10_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram164_run0.bind (run row30328Orientation.signs 32 0xa096a072607290629271607172617621a6b07160721061a991762176a2b597a2a672a1726172a0726072b062a0b19271b07160719761ba21a6b0a1b0b2a072a0716021ba61a992a6a2b5b1a597a2b0a291726172a0726072b071a051ba21a6b0a1b071b0b2a072a021ba92a6a2b5b1a597a2a672a0726072b052b071a051ba21a6b0a1b071b0b2a072a021ba92a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a021baa0726072b052b271b071a051ba21a1b071b072a0217021ba72b5))).map Grid.toRows)
private def box30328_10_gram164_run32 : Option (Grid 12) := box30328_10_gram164_run32Rows.map Grid.ofRows
private theorem box30328_10_gram164_run32_eq : (box30328_10_gram164_run0.bind (run row30328Orientation.signs 32 0xa096a072607290629271607172617621a6b07160721061a991762176a2b597a2a672a1726172a0726072b062a0b19271b07160719761ba21a6b0a1b0b2a072a0716021ba61a992a6a2b5b1a597a2b0a291726172a0726072b071a051ba21a6b0a1b071b0b2a072a021ba92a6a2b5b1a597a2a672a0726072b052b071a051ba21a6b0a1b071b0b2a072a021ba92a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a021baa0726072b052b271b071a051ba21a1b071b072a0217021ba72b5)) = box30328_10_gram164_run32 := by decide +kernel

private def box30328_10_gram164_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram164_run32.bind (run row30328Orientation.signs 32 0xa096a072607290629271607172617621a6b07160721061a991762176a2b597a2a672a1726172a0726072b062a0b19271b07160719761ba21a6b0a1b0b2a072a0716021ba61a992a6a2b5b1a597a2b0a291726172a0726072b071a051ba21a6b0a1b071b0b2a072a021ba92a6a2b5b1a597a2a672a0726072b052b071a051ba21a6b0))).map Grid.toRows)
private def box30328_10_gram164_run64 : Option (Grid 12) := box30328_10_gram164_run64Rows.map Grid.ofRows
private theorem box30328_10_gram164_run64_eq : (box30328_10_gram164_run32.bind (run row30328Orientation.signs 32 0xa096a072607290629271607172617621a6b07160721061a991762176a2b597a2a672a1726172a0726072b062a0b19271b07160719761ba21a6b0a1b0b2a072a0716021ba61a992a6a2b5b1a597a2b0a291726172a0726072b071a051ba21a6b0a1b071b0b2a072a021ba92a6a2b5b1a597a2a672a0726072b052b071a051ba21a6b0)) = box30328_10_gram164_run64 := by decide +kernel

private def box30328_10_gram164_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram164_run64.bind (run row30328Orientation.signs 32 0xa096a072607290629271607172617621a6b07160721061a991762176a2b597a2a672a1726172a0726072b062a0b19271b07160719761ba21a6b0a1b0b2a072a07160))).map Grid.toRows)
private def box30328_10_gram164_run96 : Option (Grid 12) := box30328_10_gram164_run96Rows.map Grid.ofRows
private theorem box30328_10_gram164_run96_eq : (box30328_10_gram164_run64.bind (run row30328Orientation.signs 32 0xa096a072607290629271607172617621a6b07160721061a991762176a2b597a2a672a1726172a0726072b062a0b19271b07160719761ba21a6b0a1b0b2a072a07160)) = box30328_10_gram164_run96 := by decide +kernel

private def box30328_10_gram164_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram164_run96.bind (run row30328Orientation.signs 1 0xa096))).map Grid.toRows)
private def box30328_10_gram164_run128 : Option (Grid 12) := box30328_10_gram164_run128Rows.map Grid.ofRows
private theorem box30328_10_gram164_run128_eq : (box30328_10_gram164_run96.bind (run row30328Orientation.signs 1 0xa096)) = box30328_10_gram164_run128 := by decide +kernel

private theorem box30328_10_gram164_run : box30328_10_gram162_right.bind (run row30328Orientation.signs 129 0xa096a072607290629271607172617621a6b07160721061a991762176a2b597a2a672a1726172a0726072b062a0b19271b07160719761ba21a6b0a1b0b2a072a0716021ba61a992a6a2b5b1a597a2b0a291726172a0726072b071a051ba21a6b0a1b071b0b2a072a021ba92a6a2b5b1a597a2a672a0726072b052b071a051ba21a6b0a1b071b0b2a072a021ba92a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a021baa0726072b052b271b071a051ba21a1b071b072a0217021ba72b571a5b0a2a672a072b071a051ba21a1b0b2a072a0712021ba71a5b0a2a072a0b1b071a051ba21a1b07120721072b5a0b571a5b052b2a1a05121baa1b5b0a5ba75) = box30328_10_gram164_run128 :=
  run_from_eq row30328Orientation.signs 32 97 0xa096a072607290629271607172617621a6b07160721061a991762176a2b597a2a672a1726172a0726072b062a0b19271b07160719761ba21a6b0a1b0b2a072a0716021ba61a992a6a2b5b1a597a2b0a291726172a0726072b071a051ba21a6b0a1b071b0b2a072a021ba92a6a2b5b1a597a2a672a0726072b052b071a051ba21a6b0a1b071b0b2a072a021ba92a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a021baa0726072b052b271b071a051ba21a1b071b072a0217021ba72b571a5b0a2a672a072b071a051ba21a1b0b2a072a0712021ba71a5b0a2a072a0b1b071a051ba21a1b07120721072b5a0b571a5b052b2a1a05121baa1b5b0a5ba75 box30328_10_gram164_run0_eq (run_from_eq row30328Orientation.signs 32 65 0xa096a072607290629271607172617621a6b07160721061a991762176a2b597a2a672a1726172a0726072b062a0b19271b07160719761ba21a6b0a1b0b2a072a0716021ba61a992a6a2b5b1a597a2b0a291726172a0726072b071a051ba21a6b0a1b071b0b2a072a021ba92a6a2b5b1a597a2a672a0726072b052b071a051ba21a6b0a1b071b0b2a072a021ba92a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a021baa0726072b052b271b071a051ba21a1b071b072a0217021ba72b5 box30328_10_gram164_run32_eq (run_from_eq row30328Orientation.signs 32 33 0xa096a072607290629271607172617621a6b07160721061a991762176a2b597a2a672a1726172a0726072b062a0b19271b07160719761ba21a6b0a1b0b2a072a0716021ba61a992a6a2b5b1a597a2b0a291726172a0726072b071a051ba21a6b0a1b071b0b2a072a021ba92a6a2b5b1a597a2a672a0726072b052b071a051ba21a6b0 box30328_10_gram164_run64_eq (run_from_eq row30328Orientation.signs 32 1 0xa096a072607290629271607172617621a6b07160721061a991762176a2b597a2a672a1726172a0726072b062a0b19271b07160719761ba21a6b0a1b0b2a072a07160 box30328_10_gram164_run96_eq (box30328_10_gram164_run128_eq))))

def box30328_10_gram164 : Tree 12 := .close 129 0xa096a072607290629271607172617621a6b07160721061a991762176a2b597a2a672a1726172a0726072b062a0b19271b07160719761ba21a6b0a1b0b2a072a0716021ba61a992a6a2b5b1a597a2b0a291726172a0726072b071a051ba21a6b0a1b071b0b2a072a021ba92a6a2b5b1a597a2a672a0726072b052b071a051ba21a6b0a1b071b0b2a072a021ba92a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a021baa0726072b052b271b071a051ba21a1b071b072a0217021ba72b571a5b0a2a672a072b071a051ba21a1b0b2a072a0712021ba71a5b0a2a072a0b1b071a051ba21a1b07120721072b5a0b571a5b052b2a1a05121baa1b5b0a5ba75
private theorem box30328_10_gram164_checked : box30328_10_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram162_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram164_run (by decide +kernel)

def box30328_10_gram162 : Tree 12 := .split 0 0x0 5 7 (-183565563210422) box30328_10_gram163 box30328_10_gram164
private theorem box30328_10_gram162_checked : box30328_10_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram158_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram162_run box30328_10_gram162_left_eq box30328_10_gram162_right_eq box30328_10_gram163_checked box30328_10_gram164_checked

def box30328_10_gram158 : Tree 12 := .split 5 0xa0516120a1b2a0522150 0 7 (42338082536305) box30328_10_gram159 box30328_10_gram162
private theorem box30328_10_gram158_checked : box30328_10_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram152_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram158_run box30328_10_gram158_left_eq box30328_10_gram158_right_eq box30328_10_gram159_checked box30328_10_gram162_checked

def box30328_10_gram152 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (182465252328023) box30328_10_gram153 box30328_10_gram158
private theorem box30328_10_gram152_checked : box30328_10_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram151_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram152_run box30328_10_gram152_left_eq box30328_10_gram152_right_eq box30328_10_gram153_checked box30328_10_gram158_checked

private theorem box30328_10_gram165_run : box30328_10_gram151_right.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram151_right :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram151_right

private def box30328_10_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram151_right 0 0 0 5 (182465252328023) false).map Grid.toRows)
private def box30328_10_gram165_left : Option (Grid 12) := box30328_10_gram165_leftRows.map Grid.ofRows
private theorem box30328_10_gram165_left_eq : splitChild? row30328Orientation.signs box30328_10_gram151_right 0 0 0 5 (182465252328023) false = box30328_10_gram165_left := by decide +kernel

private def box30328_10_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram151_right 0 0 0 5 (182465252328023) true).map Grid.toRows)
private def box30328_10_gram165_right : Option (Grid 12) := box30328_10_gram165_rightRows.map Grid.ofRows
private theorem box30328_10_gram165_right_eq : splitChild? row30328Orientation.signs box30328_10_gram151_right 0 0 0 5 (182465252328023) true = box30328_10_gram165_right := by decide +kernel

private def box30328_10_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram165_left.bind (run row30328Orientation.signs 8 0x72a0a051712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_10_gram166_run0 : Option (Grid 12) := box30328_10_gram166_run0Rows.map Grid.ofRows
private theorem box30328_10_gram166_run0_eq : (box30328_10_gram165_left.bind (run row30328Orientation.signs 8 0x72a0a051712072b571a5a152b2512150)) = box30328_10_gram166_run0 := by decide +kernel

private theorem box30328_10_gram166_run : box30328_10_gram165_left.bind (run row30328Orientation.signs 8 0x72a0a051712072b571a5a152b2512150) = box30328_10_gram166_run0 :=
  box30328_10_gram166_run0_eq

private def box30328_10_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram166_run0 0 0 0 7 (42338082536305) false).map Grid.toRows)
private def box30328_10_gram166_left : Option (Grid 12) := box30328_10_gram166_leftRows.map Grid.ofRows
private theorem box30328_10_gram166_left_eq : splitChild? row30328Orientation.signs box30328_10_gram166_run0 0 0 0 7 (42338082536305) false = box30328_10_gram166_left := by decide +kernel

private def box30328_10_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram166_run0 0 0 0 7 (42338082536305) true).map Grid.toRows)
private def box30328_10_gram166_right : Option (Grid 12) := box30328_10_gram166_rightRows.map Grid.ofRows
private theorem box30328_10_gram166_right_eq : splitChild? row30328Orientation.signs box30328_10_gram166_run0 0 0 0 7 (42338082536305) true = box30328_10_gram166_right := by decide +kernel

private def box30328_10_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram166_left.bind (run row30328Orientation.signs 8 0x7150712072b571a5a172b27171207210))).map Grid.toRows)
private def box30328_10_gram167_run0 : Option (Grid 12) := box30328_10_gram167_run0Rows.map Grid.ofRows
private theorem box30328_10_gram167_run0_eq : (box30328_10_gram166_left.bind (run row30328Orientation.signs 8 0x7150712072b571a5a172b27171207210)) = box30328_10_gram167_run0 := by decide +kernel

private theorem box30328_10_gram167_run : box30328_10_gram166_left.bind (run row30328Orientation.signs 8 0x7150712072b571a5a172b27171207210) = box30328_10_gram167_run0 :=
  box30328_10_gram167_run0_eq

def box30328_10_gram167 : Tree 12 := .close 8 0x7150712072b571a5a172b27171207210
private theorem box30328_10_gram167_checked : box30328_10_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram166_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram167_run (by decide +kernel)

private theorem box30328_10_gram168_run : box30328_10_gram166_right.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram166_right :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram166_right

private def box30328_10_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram166_right 0 0 5 7 (-139057128377980) false).map Grid.toRows)
private def box30328_10_gram168_left : Option (Grid 12) := box30328_10_gram168_leftRows.map Grid.ofRows
private theorem box30328_10_gram168_left_eq : splitChild? row30328Orientation.signs box30328_10_gram166_right 0 0 5 7 (-139057128377980) false = box30328_10_gram168_left := by decide +kernel

private def box30328_10_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram166_right 0 0 5 7 (-139057128377980) true).map Grid.toRows)
private def box30328_10_gram168_right : Option (Grid 12) := box30328_10_gram168_rightRows.map Grid.ofRows
private theorem box30328_10_gram168_right_eq : splitChild? row30328Orientation.signs box30328_10_gram166_right 0 0 5 7 (-139057128377980) true = box30328_10_gram168_right := by decide +kernel

private def box30328_10_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram168_left.bind (run row30328Orientation.signs 31 0xb052b271b07171b072a0a270b170217072b571a5a072b052b271b071a051a1b07210b0a771a5a172a072b052b271a0517120721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_10_gram169_run0 : Option (Grid 12) := box30328_10_gram169_run0Rows.map Grid.ofRows
private theorem box30328_10_gram169_run0_eq : (box30328_10_gram168_left.bind (run row30328Orientation.signs 31 0xb052b271b07171b072a0a270b170217072b571a5a072b052b271b071a051a1b07210b0a771a5a172a072b052b271a0517120721072b5a1b5b2a571a5ba75)) = box30328_10_gram169_run0 := by decide +kernel

private theorem box30328_10_gram169_run : box30328_10_gram168_left.bind (run row30328Orientation.signs 31 0xb052b271b07171b072a0a270b170217072b571a5a072b052b271b071a051a1b07210b0a771a5a172a072b052b271a0517120721072b5a1b5b2a571a5ba75) = box30328_10_gram169_run0 :=
  box30328_10_gram169_run0_eq

def box30328_10_gram169 : Tree 12 := .close 31 0xb052b271b07171b072a0a270b170217072b571a5a072b052b271b071a051a1b07210b0a771a5a172a072b052b271a0517120721072b5a1b5b2a571a5ba75
private theorem box30328_10_gram169_checked : box30328_10_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram168_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram169_run (by decide +kernel)

private def box30328_10_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram168_right.bind (run row30328Orientation.signs 14 0xb710b0a771a5b075a172b052b271a05171207210a1b772b571a5ba75))).map Grid.toRows)
private def box30328_10_gram170_run0 : Option (Grid 12) := box30328_10_gram170_run0Rows.map Grid.ofRows
private theorem box30328_10_gram170_run0_eq : (box30328_10_gram168_right.bind (run row30328Orientation.signs 14 0xb710b0a771a5b075a172b052b271a05171207210a1b772b571a5ba75)) = box30328_10_gram170_run0 := by decide +kernel

private theorem box30328_10_gram170_run : box30328_10_gram168_right.bind (run row30328Orientation.signs 14 0xb710b0a771a5b075a172b052b271a05171207210a1b772b571a5ba75) = box30328_10_gram170_run0 :=
  box30328_10_gram170_run0_eq

def box30328_10_gram170 : Tree 12 := .close 14 0xb710b0a771a5b075a172b052b271a05171207210a1b772b571a5ba75
private theorem box30328_10_gram170_checked : box30328_10_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram168_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram170_run (by decide +kernel)

def box30328_10_gram168 : Tree 12 := .split 0 0x0 5 7 (-139057128377980) box30328_10_gram169 box30328_10_gram170
private theorem box30328_10_gram168_checked : box30328_10_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram166_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram168_run box30328_10_gram168_left_eq box30328_10_gram168_right_eq box30328_10_gram169_checked box30328_10_gram170_checked

def box30328_10_gram166 : Tree 12 := .split 8 0x72a0a051712072b571a5a152b2512150 0 7 (42338082536305) box30328_10_gram167 box30328_10_gram168
private theorem box30328_10_gram166_checked : box30328_10_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram165_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram166_run box30328_10_gram166_left_eq box30328_10_gram166_right_eq box30328_10_gram167_checked box30328_10_gram168_checked

private def box30328_10_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram165_right.bind (run row30328Orientation.signs 5 0xa0516120a152b2512150))).map Grid.toRows)
private def box30328_10_gram171_run0 : Option (Grid 12) := box30328_10_gram171_run0Rows.map Grid.ofRows
private theorem box30328_10_gram171_run0_eq : (box30328_10_gram165_right.bind (run row30328Orientation.signs 5 0xa0516120a152b2512150)) = box30328_10_gram171_run0 := by decide +kernel

private theorem box30328_10_gram171_run : box30328_10_gram165_right.bind (run row30328Orientation.signs 5 0xa0516120a152b2512150) = box30328_10_gram171_run0 :=
  box30328_10_gram171_run0_eq

private def box30328_10_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram171_run0 0 0 0 7 (42338082536305) false).map Grid.toRows)
private def box30328_10_gram171_left : Option (Grid 12) := box30328_10_gram171_leftRows.map Grid.ofRows
private theorem box30328_10_gram171_left_eq : splitChild? row30328Orientation.signs box30328_10_gram171_run0 0 0 0 7 (42338082536305) false = box30328_10_gram171_left := by decide +kernel

private def box30328_10_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram171_run0 0 0 0 7 (42338082536305) true).map Grid.toRows)
private def box30328_10_gram171_right : Option (Grid 12) := box30328_10_gram171_rightRows.map Grid.ofRows
private theorem box30328_10_gram171_right_eq : splitChild? row30328Orientation.signs box30328_10_gram171_run0 0 0 0 7 (42338082536305) true = box30328_10_gram171_right := by decide +kernel

private def box30328_10_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram171_left.bind (run row30328Orientation.signs 1 0x72a0))).map Grid.toRows)
private def box30328_10_gram172_run0 : Option (Grid 12) := box30328_10_gram172_run0Rows.map Grid.ofRows
private theorem box30328_10_gram172_run0_eq : (box30328_10_gram171_left.bind (run row30328Orientation.signs 1 0x72a0)) = box30328_10_gram172_run0 := by decide +kernel

private theorem box30328_10_gram172_run : box30328_10_gram171_left.bind (run row30328Orientation.signs 1 0x72a0) = box30328_10_gram172_run0 :=
  box30328_10_gram172_run0_eq

private def box30328_10_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram172_run0 0 0 5 7 (-139057128377980) false).map Grid.toRows)
private def box30328_10_gram172_left : Option (Grid 12) := box30328_10_gram172_leftRows.map Grid.ofRows
private theorem box30328_10_gram172_left_eq : splitChild? row30328Orientation.signs box30328_10_gram172_run0 0 0 5 7 (-139057128377980) false = box30328_10_gram172_left := by decide +kernel

private def box30328_10_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram172_run0 0 0 5 7 (-139057128377980) true).map Grid.toRows)
private def box30328_10_gram172_right : Option (Grid 12) := box30328_10_gram172_rightRows.map Grid.ofRows
private theorem box30328_10_gram172_right_eq : splitChild? row30328Orientation.signs box30328_10_gram172_run0 0 0 5 7 (-139057128377980) true = box30328_10_gram172_right := by decide +kernel

private def box30328_10_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram172_left.bind (run row30328Orientation.signs 32 0xb052b271b07171b072a0b17071a5a172a072b052b271b0717251a051a1b071b02170712072b571a5a072a152b052b071b251a0512170712072b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_10_gram173_run0 : Option (Grid 12) := box30328_10_gram173_run0Rows.map Grid.ofRows
private theorem box30328_10_gram173_run0_eq : (box30328_10_gram172_left.bind (run row30328Orientation.signs 32 0xb052b271b07171b072a0b17071a5a172a072b052b271b0717251a051a1b071b02170712072b571a5a072a152b052b071b251a0512170712072b5a1b5b2a571a5b0a5ba75)) = box30328_10_gram173_run0 := by decide +kernel

private def box30328_10_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram173_run0.bind (run row30328Orientation.signs 2 0xb052b271))).map Grid.toRows)
private def box30328_10_gram173_run32 : Option (Grid 12) := box30328_10_gram173_run32Rows.map Grid.ofRows
private theorem box30328_10_gram173_run32_eq : (box30328_10_gram173_run0.bind (run row30328Orientation.signs 2 0xb052b271)) = box30328_10_gram173_run32 := by decide +kernel

private theorem box30328_10_gram173_run : box30328_10_gram172_left.bind (run row30328Orientation.signs 34 0xb052b271b07171b072a0b17071a5a172a072b052b271b0717251a051a1b071b02170712072b571a5a072a152b052b071b251a0512170712072b5a1b5b2a571a5b0a5ba75) = box30328_10_gram173_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0xb052b271b07171b072a0b17071a5a172a072b052b271b0717251a051a1b071b02170712072b571a5a072a152b052b071b251a0512170712072b5a1b5b2a571a5b0a5ba75 box30328_10_gram173_run0_eq (box30328_10_gram173_run32_eq)

def box30328_10_gram173 : Tree 12 := .close 34 0xb052b271b07171b072a0b17071a5a172a072b052b271b0717251a051a1b071b02170712072b571a5a072a152b052b071b251a0512170712072b5a1b5b2a571a5b0a5ba75
private theorem box30328_10_gram173_checked : box30328_10_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram172_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram173_run (by decide +kernel)

private def box30328_10_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram172_right.bind (run row30328Orientation.signs 6 0x502121707250712072b571a5))).map Grid.toRows)
private def box30328_10_gram174_run0 : Option (Grid 12) := box30328_10_gram174_run0Rows.map Grid.ofRows
private theorem box30328_10_gram174_run0_eq : (box30328_10_gram172_right.bind (run row30328Orientation.signs 6 0x502121707250712072b571a5)) = box30328_10_gram174_run0 := by decide +kernel

private theorem box30328_10_gram174_run : box30328_10_gram172_right.bind (run row30328Orientation.signs 6 0x502121707250712072b571a5) = box30328_10_gram174_run0 :=
  box30328_10_gram174_run0_eq

def box30328_10_gram174 : Tree 12 := .close 6 0x502121707250712072b571a5
private theorem box30328_10_gram174_checked : box30328_10_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram172_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram174_run (by decide +kernel)

def box30328_10_gram172 : Tree 12 := .split 1 0x72a0 5 7 (-139057128377980) box30328_10_gram173 box30328_10_gram174
private theorem box30328_10_gram172_checked : box30328_10_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram171_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram172_run box30328_10_gram172_left_eq box30328_10_gram172_right_eq box30328_10_gram173_checked box30328_10_gram174_checked

private theorem box30328_10_gram175_run : box30328_10_gram171_right.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram171_right :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram171_right

private def box30328_10_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram171_right 0 0 5 7 (-139057128377980) false).map Grid.toRows)
private def box30328_10_gram175_left : Option (Grid 12) := box30328_10_gram175_leftRows.map Grid.ofRows
private theorem box30328_10_gram175_left_eq : splitChild? row30328Orientation.signs box30328_10_gram171_right 0 0 5 7 (-139057128377980) false = box30328_10_gram175_left := by decide +kernel

private def box30328_10_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram171_right 0 0 5 7 (-139057128377980) true).map Grid.toRows)
private def box30328_10_gram175_right : Option (Grid 12) := box30328_10_gram175_rightRows.map Grid.ofRows
private theorem box30328_10_gram175_right_eq : splitChild? row30328Orientation.signs box30328_10_gram171_right 0 0 5 7 (-139057128377980) true = box30328_10_gram175_right := by decide +kernel

private def box30328_10_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram175_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_10_gram176_run0 : Option (Grid 12) := box30328_10_gram176_run0Rows.map Grid.ofRows
private theorem box30328_10_gram176_run0_eq : (box30328_10_gram175_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_10_gram176_run0 := by decide +kernel

private theorem box30328_10_gram176_run : box30328_10_gram175_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_10_gram176_run0 :=
  box30328_10_gram176_run0_eq

private def box30328_10_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram176_run0 0 0 0 5 (194142516477333) false).map Grid.toRows)
private def box30328_10_gram176_left : Option (Grid 12) := box30328_10_gram176_leftRows.map Grid.ofRows
private theorem box30328_10_gram176_left_eq : splitChild? row30328Orientation.signs box30328_10_gram176_run0 0 0 0 5 (194142516477333) false = box30328_10_gram176_left := by decide +kernel

private def box30328_10_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram176_run0 0 0 0 5 (194142516477333) true).map Grid.toRows)
private def box30328_10_gram176_right : Option (Grid 12) := box30328_10_gram176_rightRows.map Grid.ofRows
private theorem box30328_10_gram176_right_eq : splitChild? row30328Orientation.signs box30328_10_gram176_run0 0 0 0 5 (194142516477333) true = box30328_10_gram176_right := by decide +kernel

private def box30328_10_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram176_left.bind (run row30328Orientation.signs 32 0x762176b071b072a061a9a672a17291726172a0726072b052b271b071a051a1b071b0b1702170721092a6a2b572b571a5b27597a2a672a172a072b052b271b071a0517120721092a672b571a5b0a5a1b2b2512150))).map Grid.toRows)
private def box30328_10_gram177_run0 : Option (Grid 12) := box30328_10_gram177_run0Rows.map Grid.ofRows
private theorem box30328_10_gram177_run0_eq : (box30328_10_gram176_left.bind (run row30328Orientation.signs 32 0x762176b071b072a061a9a672a17291726172a0726072b052b271b071a051a1b071b0b1702170721092a6a2b572b571a5b27597a2a672a172a072b052b271b071a0517120721092a672b571a5b0a5a1b2b2512150)) = box30328_10_gram177_run0 := by decide +kernel

private def box30328_10_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram177_run0.bind (run row30328Orientation.signs 10 0x762176b071b072a061a9a672a17291726172a072))).map Grid.toRows)
private def box30328_10_gram177_run32 : Option (Grid 12) := box30328_10_gram177_run32Rows.map Grid.ofRows
private theorem box30328_10_gram177_run32_eq : (box30328_10_gram177_run0.bind (run row30328Orientation.signs 10 0x762176b071b072a061a9a672a17291726172a072)) = box30328_10_gram177_run32 := by decide +kernel

private theorem box30328_10_gram177_run : box30328_10_gram176_left.bind (run row30328Orientation.signs 42 0x762176b071b072a061a9a672a17291726172a0726072b052b271b071a051a1b071b0b1702170721092a6a2b572b571a5b27597a2a672a172a072b052b271b071a0517120721092a672b571a5b0a5a1b2b2512150) = box30328_10_gram177_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x762176b071b072a061a9a672a17291726172a0726072b052b271b071a051a1b071b0b1702170721092a6a2b572b571a5b27597a2a672a172a072b052b271b071a0517120721092a672b571a5b0a5a1b2b2512150 box30328_10_gram177_run0_eq (box30328_10_gram177_run32_eq)

def box30328_10_gram177 : Tree 12 := .close 42 0x762176b071b072a061a9a672a17291726172a0726072b052b271b071a051a1b071b0b1702170721092a6a2b572b571a5b27597a2a672a172a072b052b271b071a0517120721092a672b571a5b0a5a1b2b2512150
private theorem box30328_10_gram177_checked : box30328_10_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram176_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram177_run (by decide +kernel)

private def box30328_10_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram176_right.bind (run row30328Orientation.signs 32 0x50626071651061a9a1729172607271b072a0a670a2b597a2a6726072b052b271b071a051ba21a1b071b02170721092a6a2b572b5b1a571a5a672a1726172a072b052b271b071a0517120721072b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_10_gram178_run0 : Option (Grid 12) := box30328_10_gram178_run0Rows.map Grid.ofRows
private theorem box30328_10_gram178_run0_eq : (box30328_10_gram176_right.bind (run row30328Orientation.signs 32 0x50626071651061a9a1729172607271b072a0a670a2b597a2a6726072b052b271b071a051ba21a1b071b02170721092a6a2b572b5b1a571a5a672a1726172a072b052b271b071a0517120721072b571a5a152b052b2512150)) = box30328_10_gram178_run0 := by decide +kernel

private def box30328_10_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram178_run0.bind (run row30328Orientation.signs 12 0x50626071651061a9a1729172607271b072a0a670a2b597a2))).map Grid.toRows)
private def box30328_10_gram178_run32 : Option (Grid 12) := box30328_10_gram178_run32Rows.map Grid.ofRows
private theorem box30328_10_gram178_run32_eq : (box30328_10_gram178_run0.bind (run row30328Orientation.signs 12 0x50626071651061a9a1729172607271b072a0a670a2b597a2)) = box30328_10_gram178_run32 := by decide +kernel

private theorem box30328_10_gram178_run : box30328_10_gram176_right.bind (run row30328Orientation.signs 44 0x50626071651061a9a1729172607271b072a0a670a2b597a2a6726072b052b271b071a051ba21a1b071b02170721092a6a2b572b5b1a571a5a672a1726172a072b052b271b071a0517120721072b571a5a152b052b2512150) = box30328_10_gram178_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x50626071651061a9a1729172607271b072a0a670a2b597a2a6726072b052b271b071a051ba21a1b071b02170721092a6a2b572b5b1a571a5a672a1726172a072b052b271b071a0517120721072b571a5a152b052b2512150 box30328_10_gram178_run0_eq (box30328_10_gram178_run32_eq)

def box30328_10_gram178 : Tree 12 := .close 44 0x50626071651061a9a1729172607271b072a0a670a2b597a2a6726072b052b271b071a051ba21a1b071b02170721092a6a2b572b5b1a571a5a672a1726172a072b052b271b071a0517120721072b571a5a152b052b2512150
private theorem box30328_10_gram178_checked : box30328_10_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram176_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram178_run (by decide +kernel)

def box30328_10_gram176 : Tree 12 := .split 1 0xba75 0 5 (194142516477333) box30328_10_gram177 box30328_10_gram178
private theorem box30328_10_gram176_checked : box30328_10_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram175_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram176_run box30328_10_gram176_left_eq box30328_10_gram176_right_eq box30328_10_gram177_checked box30328_10_gram178_checked

private theorem box30328_10_gram179_run : box30328_10_gram175_right.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram175_right :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram175_right

private def box30328_10_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram175_right 0 0 0 5 (194142516477333) false).map Grid.toRows)
private def box30328_10_gram179_left : Option (Grid 12) := box30328_10_gram179_leftRows.map Grid.ofRows
private theorem box30328_10_gram179_left_eq : splitChild? row30328Orientation.signs box30328_10_gram175_right 0 0 0 5 (194142516477333) false = box30328_10_gram179_left := by decide +kernel

private def box30328_10_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram175_right 0 0 0 5 (194142516477333) true).map Grid.toRows)
private def box30328_10_gram179_right : Option (Grid 12) := box30328_10_gram179_rightRows.map Grid.ofRows
private theorem box30328_10_gram179_right_eq : splitChild? row30328Orientation.signs box30328_10_gram175_right 0 0 0 5 (194142516477333) true = box30328_10_gram179_right := by decide +kernel

private def box30328_10_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram179_left.bind (run row30328Orientation.signs 9 0x217072507150712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_10_gram180_run0 : Option (Grid 12) := box30328_10_gram180_run0Rows.map Grid.ofRows
private theorem box30328_10_gram180_run0_eq : (box30328_10_gram179_left.bind (run row30328Orientation.signs 9 0x217072507150712072b571a5a152b2512150)) = box30328_10_gram180_run0 := by decide +kernel

private theorem box30328_10_gram180_run : box30328_10_gram179_left.bind (run row30328Orientation.signs 9 0x217072507150712072b571a5a152b2512150) = box30328_10_gram180_run0 :=
  box30328_10_gram180_run0_eq

def box30328_10_gram180 : Tree 12 := .close 9 0x217072507150712072b571a5a152b2512150
private theorem box30328_10_gram180_checked : box30328_10_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram179_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram180_run (by decide +kernel)

private def box30328_10_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram179_right.bind (run row30328Orientation.signs 28 0x61a9a1729172617271b072a0a6706072b052b271a0512170721097a692a672b571a5a175a672b27172512170712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_10_gram181_run0 : Option (Grid 12) := box30328_10_gram181_run0Rows.map Grid.ofRows
private theorem box30328_10_gram181_run0_eq : (box30328_10_gram179_right.bind (run row30328Orientation.signs 28 0x61a9a1729172617271b072a0a6706072b052b271a0512170721097a692a672b571a5a175a672b27172512170712072b571a5a152b2512150)) = box30328_10_gram181_run0 := by decide +kernel

private theorem box30328_10_gram181_run : box30328_10_gram179_right.bind (run row30328Orientation.signs 28 0x61a9a1729172617271b072a0a6706072b052b271a0512170721097a692a672b571a5a175a672b27172512170712072b571a5a152b2512150) = box30328_10_gram181_run0 :=
  box30328_10_gram181_run0_eq

def box30328_10_gram181 : Tree 12 := .close 28 0x61a9a1729172617271b072a0a6706072b052b271a0512170721097a692a672b571a5a175a672b27172512170712072b571a5a152b2512150
private theorem box30328_10_gram181_checked : box30328_10_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram179_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram181_run (by decide +kernel)

def box30328_10_gram179 : Tree 12 := .split 0 0x0 0 5 (194142516477333) box30328_10_gram180 box30328_10_gram181
private theorem box30328_10_gram179_checked : box30328_10_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram175_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram179_run box30328_10_gram179_left_eq box30328_10_gram179_right_eq box30328_10_gram180_checked box30328_10_gram181_checked

def box30328_10_gram175 : Tree 12 := .split 0 0x0 5 7 (-139057128377980) box30328_10_gram176 box30328_10_gram179
private theorem box30328_10_gram175_checked : box30328_10_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram171_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram175_run box30328_10_gram175_left_eq box30328_10_gram175_right_eq box30328_10_gram176_checked box30328_10_gram179_checked

def box30328_10_gram171 : Tree 12 := .split 5 0xa0516120a152b2512150 0 7 (42338082536305) box30328_10_gram172 box30328_10_gram175
private theorem box30328_10_gram171_checked : box30328_10_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram165_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram171_run box30328_10_gram171_left_eq box30328_10_gram171_right_eq box30328_10_gram172_checked box30328_10_gram175_checked

def box30328_10_gram165 : Tree 12 := .split 0 0x0 0 5 (182465252328023) box30328_10_gram166 box30328_10_gram171
private theorem box30328_10_gram165_checked : box30328_10_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram151_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram165_run box30328_10_gram165_left_eq box30328_10_gram165_right_eq box30328_10_gram166_checked box30328_10_gram171_checked

def box30328_10_gram151 : Tree 12 := .split 0 0x0 5 7 (-161311345794201) box30328_10_gram152 box30328_10_gram165
theorem box30328_10_gram151_checked : box30328_10_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram150_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram151_run box30328_10_gram151_left_eq box30328_10_gram151_right_eq box30328_10_gram152_checked box30328_10_gram165_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
