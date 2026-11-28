module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box15.Bounds

/-! # Gram checks for row 26277 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26277_15_gram30_run : box26277_15_gram6_right.bind (run row26277Orientation.signs 0 0x0) = box26277_15_gram6_right :=
  run_from_zero row26277Orientation.signs 0 box26277_15_gram6_right

private def box26277_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram6_right 0 0 0 7 (80247028800549) false).map Grid.toRows)
private def box26277_15_gram30_left : Option (Grid 12) := box26277_15_gram30_leftRows.map Grid.ofRows
private theorem box26277_15_gram30_left_eq : splitChild? row26277Orientation.signs box26277_15_gram6_right 0 0 0 7 (80247028800549) false = box26277_15_gram30_left := by decide +kernel

private def box26277_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram6_right 0 0 0 7 (80247028800549) true).map Grid.toRows)
private def box26277_15_gram30_right : Option (Grid 12) := box26277_15_gram30_rightRows.map Grid.ofRows
private theorem box26277_15_gram30_right_eq : splitChild? row26277Orientation.signs box26277_15_gram6_right 0 0 0 7 (80247028800549) true = box26277_15_gram30_right := by decide +kernel

private def box26277_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram30_left.bind (run row26277Orientation.signs 3 0x714071307340))).map Grid.toRows)
private def box26277_15_gram31_run0 : Option (Grid 12) := box26277_15_gram31_run0Rows.map Grid.ofRows
private theorem box26277_15_gram31_run0_eq : (box26277_15_gram30_left.bind (run row26277Orientation.signs 3 0x714071307340)) = box26277_15_gram31_run0 := by decide +kernel

private theorem box26277_15_gram31_run : box26277_15_gram30_left.bind (run row26277Orientation.signs 3 0x714071307340) = box26277_15_gram31_run0 :=
  box26277_15_gram31_run0_eq

private def box26277_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram31_run0 0 0 0 11 (178387813903313) false).map Grid.toRows)
private def box26277_15_gram31_left : Option (Grid 12) := box26277_15_gram31_leftRows.map Grid.ofRows
private theorem box26277_15_gram31_left_eq : splitChild? row26277Orientation.signs box26277_15_gram31_run0 0 0 0 11 (178387813903313) false = box26277_15_gram31_left := by decide +kernel

private def box26277_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram31_run0 0 0 0 11 (178387813903313) true).map Grid.toRows)
private def box26277_15_gram31_right : Option (Grid 12) := box26277_15_gram31_rightRows.map Grid.ofRows
private theorem box26277_15_gram31_right_eq : splitChild? row26277Orientation.signs box26277_15_gram31_run0 0 0 0 11 (178387813903313) true = box26277_15_gram31_right := by decide +kernel

private theorem box26277_15_gram32_run : box26277_15_gram31_left.bind (run row26277Orientation.signs 0 0x0) = box26277_15_gram31_left :=
  run_from_zero row26277Orientation.signs 0 box26277_15_gram31_left

private def box26277_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram31_left 0 0 0 7 (55061700377075) false).map Grid.toRows)
private def box26277_15_gram32_left : Option (Grid 12) := box26277_15_gram32_leftRows.map Grid.ofRows
private theorem box26277_15_gram32_left_eq : splitChild? row26277Orientation.signs box26277_15_gram31_left 0 0 0 7 (55061700377075) false = box26277_15_gram32_left := by decide +kernel

private def box26277_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram31_left 0 0 0 7 (55061700377075) true).map Grid.toRows)
private def box26277_15_gram32_right : Option (Grid 12) := box26277_15_gram32_rightRows.map Grid.ofRows
private theorem box26277_15_gram32_right_eq : splitChild? row26277Orientation.signs box26277_15_gram31_left 0 0 0 7 (55061700377075) true = box26277_15_gram32_right := by decide +kernel

private def box26277_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram32_left.bind (run row26277Orientation.signs 5 0x80b787b380b3b340b470))).map Grid.toRows)
private def box26277_15_gram33_run0 : Option (Grid 12) := box26277_15_gram33_run0Rows.map Grid.ofRows
private theorem box26277_15_gram33_run0_eq : (box26277_15_gram32_left.bind (run row26277Orientation.signs 5 0x80b787b380b3b340b470)) = box26277_15_gram33_run0 := by decide +kernel

private theorem box26277_15_gram33_run : box26277_15_gram32_left.bind (run row26277Orientation.signs 5 0x80b787b380b3b340b470) = box26277_15_gram33_run0 :=
  box26277_15_gram33_run0_eq

private def box26277_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram33_run0 0 0 0 11 (162732292030250) false).map Grid.toRows)
private def box26277_15_gram33_left : Option (Grid 12) := box26277_15_gram33_leftRows.map Grid.ofRows
private theorem box26277_15_gram33_left_eq : splitChild? row26277Orientation.signs box26277_15_gram33_run0 0 0 0 11 (162732292030250) false = box26277_15_gram33_left := by decide +kernel

private def box26277_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram33_run0 0 0 0 11 (162732292030250) true).map Grid.toRows)
private def box26277_15_gram33_right : Option (Grid 12) := box26277_15_gram33_rightRows.map Grid.ofRows
private theorem box26277_15_gram33_right_eq : splitChild? row26277Orientation.signs box26277_15_gram33_run0 0 0 0 11 (162732292030250) true = box26277_15_gram33_right := by decide +kernel

private def box26277_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram33_left.bind (run row26277Orientation.signs 11 0xb28787b082b0b270873073b870b880b780b387b0b340))).map Grid.toRows)
private def box26277_15_gram34_run0 : Option (Grid 12) := box26277_15_gram34_run0Rows.map Grid.ofRows
private theorem box26277_15_gram34_run0_eq : (box26277_15_gram33_left.bind (run row26277Orientation.signs 11 0xb28787b082b0b270873073b870b880b780b387b0b340)) = box26277_15_gram34_run0 := by decide +kernel

private theorem box26277_15_gram34_run : box26277_15_gram33_left.bind (run row26277Orientation.signs 11 0xb28787b082b0b270873073b870b880b780b387b0b340) = box26277_15_gram34_run0 :=
  box26277_15_gram34_run0_eq

def box26277_15_gram34 : Tree 12 := .close 11 0xb28787b082b0b270873073b870b880b780b387b0b340
private theorem box26277_15_gram34_checked : box26277_15_gram34.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box26277_15_gram34_run (by decide +kernel)

private def box26277_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram33_right.bind (run row26277Orientation.signs 13 0xb28782b187b0b27021708730b130713073b880b787b380b3b340))).map Grid.toRows)
private def box26277_15_gram35_run0 : Option (Grid 12) := box26277_15_gram35_run0Rows.map Grid.ofRows
private theorem box26277_15_gram35_run0_eq : (box26277_15_gram33_right.bind (run row26277Orientation.signs 13 0xb28782b187b0b27021708730b130713073b880b787b380b3b340)) = box26277_15_gram35_run0 := by decide +kernel

private theorem box26277_15_gram35_run : box26277_15_gram33_right.bind (run row26277Orientation.signs 13 0xb28782b187b0b27021708730b130713073b880b787b380b3b340) = box26277_15_gram35_run0 :=
  box26277_15_gram35_run0_eq

def box26277_15_gram35 : Tree 12 := .close 13 0xb28782b187b0b27021708730b130713073b880b787b380b3b340
private theorem box26277_15_gram35_checked : box26277_15_gram35.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box26277_15_gram35_run (by decide +kernel)

def box26277_15_gram33 : Tree 12 := .split 5 0x80b787b380b3b340b470 0 11 (162732292030250) box26277_15_gram34 box26277_15_gram35
private theorem box26277_15_gram33_checked : box26277_15_gram33.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box26277_15_gram33_run box26277_15_gram33_left_eq box26277_15_gram33_right_eq box26277_15_gram34_checked box26277_15_gram35_checked

private def box26277_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram32_right.bind (run row26277Orientation.signs 3 0x8073b4707140))).map Grid.toRows)
private def box26277_15_gram36_run0 : Option (Grid 12) := box26277_15_gram36_run0Rows.map Grid.ofRows
private theorem box26277_15_gram36_run0_eq : (box26277_15_gram32_right.bind (run row26277Orientation.signs 3 0x8073b4707140)) = box26277_15_gram36_run0 := by decide +kernel

private theorem box26277_15_gram36_run : box26277_15_gram32_right.bind (run row26277Orientation.signs 3 0x8073b4707140) = box26277_15_gram36_run0 :=
  box26277_15_gram36_run0_eq

private def box26277_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram36_run0 0 0 0 11 (162732292030250) false).map Grid.toRows)
private def box26277_15_gram36_left : Option (Grid 12) := box26277_15_gram36_leftRows.map Grid.ofRows
private theorem box26277_15_gram36_left_eq : splitChild? row26277Orientation.signs box26277_15_gram36_run0 0 0 0 11 (162732292030250) false = box26277_15_gram36_left := by decide +kernel

private def box26277_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram36_run0 0 0 0 11 (162732292030250) true).map Grid.toRows)
private def box26277_15_gram36_right : Option (Grid 12) := box26277_15_gram36_rightRows.map Grid.ofRows
private theorem box26277_15_gram36_right_eq : splitChild? row26277Orientation.signs box26277_15_gram36_run0 0 0 0 11 (162732292030250) true = box26277_15_gram36_right := by decide +kernel

private def box26277_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram36_left.bind (run row26277Orientation.signs 14 0x70b8804387b084b0873073b880b780b387b187b0b470b340b140b130))).map Grid.toRows)
private def box26277_15_gram37_run0 : Option (Grid 12) := box26277_15_gram37_run0Rows.map Grid.ofRows
private theorem box26277_15_gram37_run0_eq : (box26277_15_gram36_left.bind (run row26277Orientation.signs 14 0x70b8804387b084b0873073b880b780b387b187b0b470b340b140b130)) = box26277_15_gram37_run0 := by decide +kernel

private theorem box26277_15_gram37_run : box26277_15_gram36_left.bind (run row26277Orientation.signs 14 0x70b8804387b084b0873073b880b780b387b187b0b470b340b140b130) = box26277_15_gram37_run0 :=
  box26277_15_gram37_run0_eq

def box26277_15_gram37 : Tree 12 := .close 14 0x70b8804387b084b0873073b880b780b387b187b0b470b340b140b130
private theorem box26277_15_gram37_checked : box26277_15_gram37.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box26277_15_gram37_run (by decide +kernel)

private def box26277_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram36_right.bind (run row26277Orientation.signs 18 0xb087704387b0873073b870b880b7807387b187b0b340b140b13073b880b787b3b470b340))).map Grid.toRows)
private def box26277_15_gram38_run0 : Option (Grid 12) := box26277_15_gram38_run0Rows.map Grid.ofRows
private theorem box26277_15_gram38_run0_eq : (box26277_15_gram36_right.bind (run row26277Orientation.signs 18 0xb087704387b0873073b870b880b7807387b187b0b340b140b13073b880b787b3b470b340)) = box26277_15_gram38_run0 := by decide +kernel

private theorem box26277_15_gram38_run : box26277_15_gram36_right.bind (run row26277Orientation.signs 18 0xb087704387b0873073b870b880b7807387b187b0b340b140b13073b880b787b3b470b340) = box26277_15_gram38_run0 :=
  box26277_15_gram38_run0_eq

def box26277_15_gram38 : Tree 12 := .close 18 0xb087704387b0873073b870b880b7807387b187b0b340b140b13073b880b787b3b470b340
private theorem box26277_15_gram38_checked : box26277_15_gram38.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box26277_15_gram38_run (by decide +kernel)

def box26277_15_gram36 : Tree 12 := .split 3 0x8073b4707140 0 11 (162732292030250) box26277_15_gram37 box26277_15_gram38
private theorem box26277_15_gram36_checked : box26277_15_gram36.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram32_right = true :=
  Tree.checkToFrom_split_eq box26277_15_gram36_run box26277_15_gram36_left_eq box26277_15_gram36_right_eq box26277_15_gram37_checked box26277_15_gram38_checked

def box26277_15_gram32 : Tree 12 := .split 0 0x0 0 7 (55061700377075) box26277_15_gram33 box26277_15_gram36
private theorem box26277_15_gram32_checked : box26277_15_gram32.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box26277_15_gram32_run box26277_15_gram32_left_eq box26277_15_gram32_right_eq box26277_15_gram33_checked box26277_15_gram36_checked

private def box26277_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram31_right.bind (run row26277Orientation.signs 3 0x917597b1b140))).map Grid.toRows)
private def box26277_15_gram39_run0 : Option (Grid 12) := box26277_15_gram39_run0Rows.map Grid.ofRows
private theorem box26277_15_gram39_run0_eq : (box26277_15_gram31_right.bind (run row26277Orientation.signs 3 0x917597b1b140)) = box26277_15_gram39_run0 := by decide +kernel

private theorem box26277_15_gram39_run : box26277_15_gram31_right.bind (run row26277Orientation.signs 3 0x917597b1b140) = box26277_15_gram39_run0 :=
  box26277_15_gram39_run0_eq

private def box26277_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram39_run0 0 0 0 7 (55061700377075) false).map Grid.toRows)
private def box26277_15_gram39_left : Option (Grid 12) := box26277_15_gram39_leftRows.map Grid.ofRows
private theorem box26277_15_gram39_left_eq : splitChild? row26277Orientation.signs box26277_15_gram39_run0 0 0 0 7 (55061700377075) false = box26277_15_gram39_left := by decide +kernel

private def box26277_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram39_run0 0 0 0 7 (55061700377075) true).map Grid.toRows)
private def box26277_15_gram39_right : Option (Grid 12) := box26277_15_gram39_rightRows.map Grid.ofRows
private theorem box26277_15_gram39_right_eq : splitChild? row26277Orientation.signs box26277_15_gram39_run0 0 0 0 7 (55061700377075) true = box26277_15_gram39_right := by decide +kernel

private def box26277_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram39_left.bind (run row26277Orientation.signs 32 0x928382538592539293829352853298b192b182b193515341982182b032b0b370b27032702170b3407340b1407140b13092b782b780b7917570b2b07297b154718741b2707140))).map Grid.toRows)
private def box26277_15_gram40_run0 : Option (Grid 12) := box26277_15_gram40_run0Rows.map Grid.ofRows
private theorem box26277_15_gram40_run0_eq : (box26277_15_gram39_left.bind (run row26277Orientation.signs 32 0x928382538592539293829352853298b192b182b193515341982182b032b0b370b27032702170b3407340b1407140b13092b782b780b7917570b2b07297b154718741b2707140)) = box26277_15_gram40_run0 := by decide +kernel

private def box26277_15_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram40_run0.bind (run row26277Orientation.signs 3 0x928382538592))).map Grid.toRows)
private def box26277_15_gram40_run32 : Option (Grid 12) := box26277_15_gram40_run32Rows.map Grid.ofRows
private theorem box26277_15_gram40_run32_eq : (box26277_15_gram40_run0.bind (run row26277Orientation.signs 3 0x928382538592)) = box26277_15_gram40_run32 := by decide +kernel

private theorem box26277_15_gram40_run : box26277_15_gram39_left.bind (run row26277Orientation.signs 35 0x928382538592539293829352853298b192b182b193515341982182b032b0b370b27032702170b3407340b1407140b13092b782b780b7917570b2b07297b154718741b2707140) = box26277_15_gram40_run32 :=
  run_from_eq row26277Orientation.signs 32 3 0x928382538592539293829352853298b192b182b193515341982182b032b0b370b27032702170b3407340b1407140b13092b782b780b7917570b2b07297b154718741b2707140 box26277_15_gram40_run0_eq (box26277_15_gram40_run32_eq)

def box26277_15_gram40 : Tree 12 := .close 35 0x928382538592539293829352853298b192b182b193515341982182b032b0b370b27032702170b3407340b1407140b13092b782b780b7917570b2b07297b154718741b2707140
private theorem box26277_15_gram40_checked : box26277_15_gram40.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram39_left = true :=
  Tree.checkToFrom_close_eq box26277_15_gram40_run (by decide +kernel)

private def box26277_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram39_right.bind (run row26277Orientation.signs 2 0xb3707340))).map Grid.toRows)
private def box26277_15_gram41_run0 : Option (Grid 12) := box26277_15_gram41_run0Rows.map Grid.ofRows
private theorem box26277_15_gram41_run0_eq : (box26277_15_gram39_right.bind (run row26277Orientation.signs 2 0xb3707340)) = box26277_15_gram41_run0 := by decide +kernel

private theorem box26277_15_gram41_run : box26277_15_gram39_right.bind (run row26277Orientation.signs 2 0xb3707340) = box26277_15_gram41_run0 :=
  box26277_15_gram41_run0_eq

private def box26277_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram41_run0 0 0 0 11 (194043335776376) false).map Grid.toRows)
private def box26277_15_gram41_left : Option (Grid 12) := box26277_15_gram41_leftRows.map Grid.ofRows
private theorem box26277_15_gram41_left_eq : splitChild? row26277Orientation.signs box26277_15_gram41_run0 0 0 0 11 (194043335776376) false = box26277_15_gram41_left := by decide +kernel

private def box26277_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram41_run0 0 0 0 11 (194043335776376) true).map Grid.toRows)
private def box26277_15_gram41_right : Option (Grid 12) := box26277_15_gram41_rightRows.map Grid.ofRows
private theorem box26277_15_gram41_right_eq : splitChild? row26277Orientation.signs box26277_15_gram41_run0 0 0 0 11 (194043335776376) true = box26277_15_gram41_right := by decide +kernel

private def box26277_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram41_left.bind (run row26277Orientation.signs 9 0xb38787b3b370873073b880b787b3b340b470))).map Grid.toRows)
private def box26277_15_gram42_run0 : Option (Grid 12) := box26277_15_gram42_run0Rows.map Grid.ofRows
private theorem box26277_15_gram42_run0_eq : (box26277_15_gram41_left.bind (run row26277Orientation.signs 9 0xb38787b3b370873073b880b787b3b340b470)) = box26277_15_gram42_run0 := by decide +kernel

private theorem box26277_15_gram42_run : box26277_15_gram41_left.bind (run row26277Orientation.signs 9 0xb38787b3b370873073b880b787b3b340b470) = box26277_15_gram42_run0 :=
  box26277_15_gram42_run0_eq

def box26277_15_gram42 : Tree 12 := .close 9 0xb38787b3b370873073b880b787b3b340b470
private theorem box26277_15_gram42_checked : box26277_15_gram42.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box26277_15_gram42_run (by decide +kernel)

private def box26277_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram41_right.bind (run row26277Orientation.signs 8 0x70b880b787b3873073b880b787b3b340))).map Grid.toRows)
private def box26277_15_gram43_run0 : Option (Grid 12) := box26277_15_gram43_run0Rows.map Grid.ofRows
private theorem box26277_15_gram43_run0_eq : (box26277_15_gram41_right.bind (run row26277Orientation.signs 8 0x70b880b787b3873073b880b787b3b340)) = box26277_15_gram43_run0 := by decide +kernel

private theorem box26277_15_gram43_run : box26277_15_gram41_right.bind (run row26277Orientation.signs 8 0x70b880b787b3873073b880b787b3b340) = box26277_15_gram43_run0 :=
  box26277_15_gram43_run0_eq

def box26277_15_gram43 : Tree 12 := .close 8 0x70b880b787b3873073b880b787b3b340
private theorem box26277_15_gram43_checked : box26277_15_gram43.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box26277_15_gram43_run (by decide +kernel)

def box26277_15_gram41 : Tree 12 := .split 2 0xb3707340 0 11 (194043335776376) box26277_15_gram42 box26277_15_gram43
private theorem box26277_15_gram41_checked : box26277_15_gram41.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box26277_15_gram41_run box26277_15_gram41_left_eq box26277_15_gram41_right_eq box26277_15_gram42_checked box26277_15_gram43_checked

def box26277_15_gram39 : Tree 12 := .split 3 0x917597b1b140 0 7 (55061700377075) box26277_15_gram40 box26277_15_gram41
private theorem box26277_15_gram39_checked : box26277_15_gram39.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram31_right = true :=
  Tree.checkToFrom_split_eq box26277_15_gram39_run box26277_15_gram39_left_eq box26277_15_gram39_right_eq box26277_15_gram40_checked box26277_15_gram41_checked

def box26277_15_gram31 : Tree 12 := .split 3 0x714071307340 0 11 (178387813903313) box26277_15_gram32 box26277_15_gram39
private theorem box26277_15_gram31_checked : box26277_15_gram31.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box26277_15_gram31_run box26277_15_gram31_left_eq box26277_15_gram31_right_eq box26277_15_gram32_checked box26277_15_gram39_checked

private def box26277_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram30_right.bind (run row26277Orientation.signs 2 0x50415470))).map Grid.toRows)
private def box26277_15_gram44_run0 : Option (Grid 12) := box26277_15_gram44_run0Rows.map Grid.ofRows
private theorem box26277_15_gram44_run0_eq : (box26277_15_gram30_right.bind (run row26277Orientation.signs 2 0x50415470)) = box26277_15_gram44_run0 := by decide +kernel

private theorem box26277_15_gram44_run : box26277_15_gram30_right.bind (run row26277Orientation.signs 2 0x50415470) = box26277_15_gram44_run0 :=
  box26277_15_gram44_run0_eq

private def box26277_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram44_run0 0 0 0 11 (178387813903313) false).map Grid.toRows)
private def box26277_15_gram44_left : Option (Grid 12) := box26277_15_gram44_leftRows.map Grid.ofRows
private theorem box26277_15_gram44_left_eq : splitChild? row26277Orientation.signs box26277_15_gram44_run0 0 0 0 11 (178387813903313) false = box26277_15_gram44_left := by decide +kernel

private def box26277_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram44_run0 0 0 0 11 (178387813903313) true).map Grid.toRows)
private def box26277_15_gram44_right : Option (Grid 12) := box26277_15_gram44_rightRows.map Grid.ofRows
private theorem box26277_15_gram44_right_eq : splitChild? row26277Orientation.signs box26277_15_gram44_run0 0 0 0 11 (178387813903313) true = box26277_15_gram44_right := by decide +kernel

private def box26277_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram44_left.bind (run row26277Orientation.signs 4 0xb340b341b140b130))).map Grid.toRows)
private def box26277_15_gram45_run0 : Option (Grid 12) := box26277_15_gram45_run0Rows.map Grid.ofRows
private theorem box26277_15_gram45_run0_eq : (box26277_15_gram44_left.bind (run row26277Orientation.signs 4 0xb340b341b140b130)) = box26277_15_gram45_run0 := by decide +kernel

private theorem box26277_15_gram45_run : box26277_15_gram44_left.bind (run row26277Orientation.signs 4 0xb340b341b140b130) = box26277_15_gram45_run0 :=
  box26277_15_gram45_run0_eq

private def box26277_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram45_run0 0 0 0 7 (105350909814690) false).map Grid.toRows)
private def box26277_15_gram45_left : Option (Grid 12) := box26277_15_gram45_leftRows.map Grid.ofRows
private theorem box26277_15_gram45_left_eq : splitChild? row26277Orientation.signs box26277_15_gram45_run0 0 0 0 7 (105350909814690) false = box26277_15_gram45_left := by decide +kernel

private def box26277_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram45_run0 0 0 0 7 (105350909814690) true).map Grid.toRows)
private def box26277_15_gram45_right : Option (Grid 12) := box26277_15_gram45_rightRows.map Grid.ofRows
private theorem box26277_15_gram45_right_eq : splitChild? row26277Orientation.signs box26277_15_gram45_run0 0 0 0 7 (105350909814690) true = box26277_15_gram45_right := by decide +kernel

private def box26277_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram45_left.bind (run row26277Orientation.signs 3 0x807373407140))).map Grid.toRows)
private def box26277_15_gram46_run0 : Option (Grid 12) := box26277_15_gram46_run0Rows.map Grid.ofRows
private theorem box26277_15_gram46_run0_eq : (box26277_15_gram45_left.bind (run row26277Orientation.signs 3 0x807373407140)) = box26277_15_gram46_run0 := by decide +kernel

private theorem box26277_15_gram46_run : box26277_15_gram45_left.bind (run row26277Orientation.signs 3 0x807373407140) = box26277_15_gram46_run0 :=
  box26277_15_gram46_run0_eq

private def box26277_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram46_run0 0 0 0 11 (162732292030250) false).map Grid.toRows)
private def box26277_15_gram46_left : Option (Grid 12) := box26277_15_gram46_leftRows.map Grid.ofRows
private theorem box26277_15_gram46_left_eq : splitChild? row26277Orientation.signs box26277_15_gram46_run0 0 0 0 11 (162732292030250) false = box26277_15_gram46_left := by decide +kernel

private def box26277_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram46_run0 0 0 0 11 (162732292030250) true).map Grid.toRows)
private def box26277_15_gram46_right : Option (Grid 12) := box26277_15_gram46_rightRows.map Grid.ofRows
private theorem box26277_15_gram46_right_eq : splitChild? row26277Orientation.signs box26277_15_gram46_run0 0 0 0 11 (162732292030250) true = box26277_15_gram46_right := by decide +kernel

private def box26277_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram46_left.bind (run row26277Orientation.signs 15 0x80b780b387b1b130b387817387b1b130b38787b187b042b0b270b340b140))).map Grid.toRows)
private def box26277_15_gram47_run0 : Option (Grid 12) := box26277_15_gram47_run0Rows.map Grid.ofRows
private theorem box26277_15_gram47_run0_eq : (box26277_15_gram46_left.bind (run row26277Orientation.signs 15 0x80b780b387b1b130b387817387b1b130b38787b187b042b0b270b340b140)) = box26277_15_gram47_run0 := by decide +kernel

private theorem box26277_15_gram47_run : box26277_15_gram46_left.bind (run row26277Orientation.signs 15 0x80b780b387b1b130b387817387b1b130b38787b187b042b0b270b340b140) = box26277_15_gram47_run0 :=
  box26277_15_gram47_run0_eq

private def box26277_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram47_run0 0 0 0 7 (92798969307619) false).map Grid.toRows)
private def box26277_15_gram47_left : Option (Grid 12) := box26277_15_gram47_leftRows.map Grid.ofRows
private theorem box26277_15_gram47_left_eq : splitChild? row26277Orientation.signs box26277_15_gram47_run0 0 0 0 7 (92798969307619) false = box26277_15_gram47_left := by decide +kernel

private def box26277_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram47_run0 0 0 0 7 (92798969307619) true).map Grid.toRows)
private def box26277_15_gram47_right : Option (Grid 12) := box26277_15_gram47_rightRows.map Grid.ofRows
private theorem box26277_15_gram47_right_eq : splitChild? row26277Orientation.signs box26277_15_gram47_run0 0 0 0 7 (92798969307619) true = box26277_15_gram47_right := by decide +kernel

private def box26277_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram47_left.bind (run row26277Orientation.signs 10 0xb38787b08740b340843080b7804387b084b0b470))).map Grid.toRows)
private def box26277_15_gram48_run0 : Option (Grid 12) := box26277_15_gram48_run0Rows.map Grid.ofRows
private theorem box26277_15_gram48_run0_eq : (box26277_15_gram47_left.bind (run row26277Orientation.signs 10 0xb38787b08740b340843080b7804387b084b0b470)) = box26277_15_gram48_run0 := by decide +kernel

private theorem box26277_15_gram48_run : box26277_15_gram47_left.bind (run row26277Orientation.signs 10 0xb38787b08740b340843080b7804387b084b0b470) = box26277_15_gram48_run0 :=
  box26277_15_gram48_run0_eq

def box26277_15_gram48 : Tree 12 := .close 10 0xb38787b08740b340843080b7804387b084b0b470
private theorem box26277_15_gram48_checked : box26277_15_gram48.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box26277_15_gram48_run (by decide +kernel)

private def box26277_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram47_right.bind (run row26277Orientation.signs 32 0x97b39753935093b890b7b3879087978573648573807387b19871905187b076406340b140b430b13085b793b780b7b387918797b591656574b57381738073607287b1b541534150417640b340b140b430b130b3878173607276425471637187b0b4704270764073407140))).map Grid.toRows)
private def box26277_15_gram49_run0 : Option (Grid 12) := box26277_15_gram49_run0Rows.map Grid.ofRows
private theorem box26277_15_gram49_run0_eq : (box26277_15_gram47_right.bind (run row26277Orientation.signs 32 0x97b39753935093b890b7b3879087978573648573807387b19871905187b076406340b140b430b13085b793b780b7b387918797b591656574b57381738073607287b1b541534150417640b340b140b430b130b3878173607276425471637187b0b4704270764073407140)) = box26277_15_gram49_run0 := by decide +kernel

private def box26277_15_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram49_run0.bind (run row26277Orientation.signs 21 0x97b39753935093b890b7b3879087978573648573807387b19871905187b076406340b140b430b13085b7))).map Grid.toRows)
private def box26277_15_gram49_run32 : Option (Grid 12) := box26277_15_gram49_run32Rows.map Grid.ofRows
private theorem box26277_15_gram49_run32_eq : (box26277_15_gram49_run0.bind (run row26277Orientation.signs 21 0x97b39753935093b890b7b3879087978573648573807387b19871905187b076406340b140b430b13085b7)) = box26277_15_gram49_run32 := by decide +kernel

private theorem box26277_15_gram49_run : box26277_15_gram47_right.bind (run row26277Orientation.signs 53 0x97b39753935093b890b7b3879087978573648573807387b19871905187b076406340b140b430b13085b793b780b7b387918797b591656574b57381738073607287b1b541534150417640b340b140b430b130b3878173607276425471637187b0b4704270764073407140) = box26277_15_gram49_run32 :=
  run_from_eq row26277Orientation.signs 32 21 0x97b39753935093b890b7b3879087978573648573807387b19871905187b076406340b140b430b13085b793b780b7b387918797b591656574b57381738073607287b1b541534150417640b340b140b430b130b3878173607276425471637187b0b4704270764073407140 box26277_15_gram49_run0_eq (box26277_15_gram49_run32_eq)

def box26277_15_gram49 : Tree 12 := .close 53 0x97b39753935093b890b7b3879087978573648573807387b19871905187b076406340b140b430b13085b793b780b7b387918797b591656574b57381738073607287b1b541534150417640b340b140b430b130b3878173607276425471637187b0b4704270764073407140
private theorem box26277_15_gram49_checked : box26277_15_gram49.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram47_right = true :=
  Tree.checkToFrom_close_eq box26277_15_gram49_run (by decide +kernel)

def box26277_15_gram47 : Tree 12 := .split 15 0x80b780b387b1b130b387817387b1b130b38787b187b042b0b270b340b140 0 7 (92798969307619) box26277_15_gram48 box26277_15_gram49
private theorem box26277_15_gram47_checked : box26277_15_gram47.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram46_left = true :=
  Tree.checkToFrom_split_eq box26277_15_gram47_run box26277_15_gram47_left_eq box26277_15_gram47_right_eq box26277_15_gram48_checked box26277_15_gram49_checked

private def box26277_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram46_right.bind (run row26277Orientation.signs 32 0x97b397535390935093b890b79087937597b397535041987093b854b793b790b7907597b39873975393b893b7987097b5907590b480b3b573b430b387947587b15341b130813054b780b7b38797b580b3b57387b1b430b130813080b7b38780b387b1b530b130813080b7b38780b387b1b13073b8b387817387b1b340b13073b8b38787b187b0b470b340b140))).map Grid.toRows)
private def box26277_15_gram50_run0 : Option (Grid 12) := box26277_15_gram50_run0Rows.map Grid.ofRows
private theorem box26277_15_gram50_run0_eq : (box26277_15_gram46_right.bind (run row26277Orientation.signs 32 0x97b397535390935093b890b79087937597b397535041987093b854b793b790b7907597b39873975393b893b7987097b5907590b480b3b573b430b387947587b15341b130813054b780b7b38797b580b3b57387b1b430b130813080b7b38780b387b1b530b130813080b7b38780b387b1b13073b8b387817387b1b340b13073b8b38787b187b0b470b340b140)) = box26277_15_gram50_run0 := by decide +kernel

private def box26277_15_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram50_run0.bind (run row26277Orientation.signs 32 0x97b397535390935093b890b79087937597b397535041987093b854b793b790b7907597b39873975393b893b7987097b5907590b480b3b573b430b387947587b15341b130813054b780b7b387))).map Grid.toRows)
private def box26277_15_gram50_run32 : Option (Grid 12) := box26277_15_gram50_run32Rows.map Grid.ofRows
private theorem box26277_15_gram50_run32_eq : (box26277_15_gram50_run0.bind (run row26277Orientation.signs 32 0x97b397535390935093b890b79087937597b397535041987093b854b793b790b7907597b39873975393b893b7987097b5907590b480b3b573b430b387947587b15341b130813054b780b7b387)) = box26277_15_gram50_run32 := by decide +kernel

private def box26277_15_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram50_run32.bind (run row26277Orientation.signs 6 0x97b397535390935093b890b7))).map Grid.toRows)
private def box26277_15_gram50_run64 : Option (Grid 12) := box26277_15_gram50_run64Rows.map Grid.ofRows
private theorem box26277_15_gram50_run64_eq : (box26277_15_gram50_run32.bind (run row26277Orientation.signs 6 0x97b397535390935093b890b7)) = box26277_15_gram50_run64 := by decide +kernel

private theorem box26277_15_gram50_run : box26277_15_gram46_right.bind (run row26277Orientation.signs 70 0x97b397535390935093b890b79087937597b397535041987093b854b793b790b7907597b39873975393b893b7987097b5907590b480b3b573b430b387947587b15341b130813054b780b7b38797b580b3b57387b1b430b130813080b7b38780b387b1b530b130813080b7b38780b387b1b13073b8b387817387b1b340b13073b8b38787b187b0b470b340b140) = box26277_15_gram50_run64 :=
  run_from_eq row26277Orientation.signs 32 38 0x97b397535390935093b890b79087937597b397535041987093b854b793b790b7907597b39873975393b893b7987097b5907590b480b3b573b430b387947587b15341b130813054b780b7b38797b580b3b57387b1b430b130813080b7b38780b387b1b530b130813080b7b38780b387b1b13073b8b387817387b1b340b13073b8b38787b187b0b470b340b140 box26277_15_gram50_run0_eq (run_from_eq row26277Orientation.signs 32 6 0x97b397535390935093b890b79087937597b397535041987093b854b793b790b7907597b39873975393b893b7987097b5907590b480b3b573b430b387947587b15341b130813054b780b7b387 box26277_15_gram50_run32_eq (box26277_15_gram50_run64_eq))

def box26277_15_gram50 : Tree 12 := .close 70 0x97b397535390935093b890b79087937597b397535041987093b854b793b790b7907597b39873975393b893b7987097b5907590b480b3b573b430b387947587b15341b130813054b780b7b38797b580b3b57387b1b430b130813080b7b38780b387b1b530b130813080b7b38780b387b1b13073b8b387817387b1b340b13073b8b38787b187b0b470b340b140
private theorem box26277_15_gram50_checked : box26277_15_gram50.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box26277_15_gram50_run (by decide +kernel)

def box26277_15_gram46 : Tree 12 := .split 3 0x807373407140 0 11 (162732292030250) box26277_15_gram47 box26277_15_gram50
private theorem box26277_15_gram46_checked : box26277_15_gram46.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram45_left = true :=
  Tree.checkToFrom_split_eq box26277_15_gram46_run box26277_15_gram46_left_eq box26277_15_gram46_right_eq box26277_15_gram47_checked box26277_15_gram50_checked

private def box26277_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram45_right.bind (run row26277Orientation.signs 32 0xb38797b5916590b4817387b19650b530b130b387947590b4817387b17140b130b38797b594758173703287b1b530b130b387817387b1325065407140b130b3875273817371536072703287b1b130b3877364325063406574527371536072703287b163715341504187b054703270764071407320))).map Grid.toRows)
private def box26277_15_gram51_run0 : Option (Grid 12) := box26277_15_gram51_run0Rows.map Grid.ofRows
private theorem box26277_15_gram51_run0_eq : (box26277_15_gram45_right.bind (run row26277Orientation.signs 32 0xb38797b5916590b4817387b19650b530b130b387947590b4817387b17140b130b38797b594758173703287b1b530b130b387817387b1325065407140b130b3875273817371536072703287b1b130b3877364325063406574527371536072703287b163715341504187b054703270764071407320)) = box26277_15_gram51_run0 := by decide +kernel

private def box26277_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram51_run0.bind (run row26277Orientation.signs 26 0xb38797b5916590b4817387b19650b530b130b387947590b4817387b17140b130b38797b594758173703287b1b530b130b3878173))).map Grid.toRows)
private def box26277_15_gram51_run32 : Option (Grid 12) := box26277_15_gram51_run32Rows.map Grid.ofRows
private theorem box26277_15_gram51_run32_eq : (box26277_15_gram51_run0.bind (run row26277Orientation.signs 26 0xb38797b5916590b4817387b19650b530b130b387947590b4817387b17140b130b38797b594758173703287b1b530b130b3878173)) = box26277_15_gram51_run32 := by decide +kernel

private theorem box26277_15_gram51_run : box26277_15_gram45_right.bind (run row26277Orientation.signs 58 0xb38797b5916590b4817387b19650b530b130b387947590b4817387b17140b130b38797b594758173703287b1b530b130b387817387b1325065407140b130b3875273817371536072703287b1b130b3877364325063406574527371536072703287b163715341504187b054703270764071407320) = box26277_15_gram51_run32 :=
  run_from_eq row26277Orientation.signs 32 26 0xb38797b5916590b4817387b19650b530b130b387947590b4817387b17140b130b38797b594758173703287b1b530b130b387817387b1325065407140b130b3875273817371536072703287b1b130b3877364325063406574527371536072703287b163715341504187b054703270764071407320 box26277_15_gram51_run0_eq (box26277_15_gram51_run32_eq)

private def box26277_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram51_run32 0 0 0 11 (162732292030250) false).map Grid.toRows)
private def box26277_15_gram51_left : Option (Grid 12) := box26277_15_gram51_leftRows.map Grid.ofRows
private theorem box26277_15_gram51_left_eq : splitChild? row26277Orientation.signs box26277_15_gram51_run32 0 0 0 11 (162732292030250) false = box26277_15_gram51_left := by decide +kernel

private def box26277_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram51_run32 0 0 0 11 (162732292030250) true).map Grid.toRows)
private def box26277_15_gram51_right : Option (Grid 12) := box26277_15_gram51_rightRows.map Grid.ofRows
private theorem box26277_15_gram51_right_eq : splitChild? row26277Orientation.signs box26277_15_gram51_run32 0 0 0 11 (162732292030250) true = box26277_15_gram51_right := by decide +kernel

private def box26277_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram51_left.bind (run row26277Orientation.signs 32 0x70b990b797b3975390537032905132b0b270935093b891b8b387908797b590b480b3703287b19871937132b0b530b430b13094b793b7b387918797b590759165b273817387b19871b2709650b340b140b530b130))).map Grid.toRows)
private def box26277_15_gram52_run0 : Option (Grid 12) := box26277_15_gram52_run0Rows.map Grid.ofRows
private theorem box26277_15_gram52_run0_eq : (box26277_15_gram51_left.bind (run row26277Orientation.signs 32 0x70b990b797b3975390537032905132b0b270935093b891b8b387908797b590b480b3703287b19871937132b0b530b430b13094b793b7b387918797b590759165b273817387b19871b2709650b340b140b530b130)) = box26277_15_gram52_run0 := by decide +kernel

private def box26277_15_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram52_run0.bind (run row26277Orientation.signs 10 0x70b990b797b3975390537032905132b0b2709350))).map Grid.toRows)
private def box26277_15_gram52_run32 : Option (Grid 12) := box26277_15_gram52_run32Rows.map Grid.ofRows
private theorem box26277_15_gram52_run32_eq : (box26277_15_gram52_run0.bind (run row26277Orientation.signs 10 0x70b990b797b3975390537032905132b0b2709350)) = box26277_15_gram52_run32 := by decide +kernel

private theorem box26277_15_gram52_run : box26277_15_gram51_left.bind (run row26277Orientation.signs 42 0x70b990b797b3975390537032905132b0b270935093b891b8b387908797b590b480b3703287b19871937132b0b530b430b13094b793b7b387918797b590759165b273817387b19871b2709650b340b140b530b130) = box26277_15_gram52_run32 :=
  run_from_eq row26277Orientation.signs 32 10 0x70b990b797b3975390537032905132b0b270935093b891b8b387908797b590b480b3703287b19871937132b0b530b430b13094b793b7b387918797b590759165b273817387b19871b2709650b340b140b530b130 box26277_15_gram52_run0_eq (box26277_15_gram52_run32_eq)

def box26277_15_gram52 : Tree 12 := .close 42 0x70b990b797b3975390537032905132b0b270935093b891b8b387908797b590b480b3703287b19871937132b0b530b430b13094b793b7b387918797b590759165b273817387b19871b2709650b340b140b530b130
private theorem box26277_15_gram52_checked : box26277_15_gram52.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram51_left = true :=
  Tree.checkToFrom_close_eq box26277_15_gram52_run (by decide +kernel)

private def box26277_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram51_right.bind (run row26277Orientation.signs 28 0x905393b890b7b3879087987597b380b3987385739753937193b891b885b793b787b19871b38797b59075817387b1b340b140b530b430b130))).map Grid.toRows)
private def box26277_15_gram53_run0 : Option (Grid 12) := box26277_15_gram53_run0Rows.map Grid.ofRows
private theorem box26277_15_gram53_run0_eq : (box26277_15_gram51_right.bind (run row26277Orientation.signs 28 0x905393b890b7b3879087987597b380b3987385739753937193b891b885b793b787b19871b38797b59075817387b1b340b140b530b430b130)) = box26277_15_gram53_run0 := by decide +kernel

private theorem box26277_15_gram53_run : box26277_15_gram51_right.bind (run row26277Orientation.signs 28 0x905393b890b7b3879087987597b380b3987385739753937193b891b885b793b787b19871b38797b59075817387b1b340b140b530b430b130) = box26277_15_gram53_run0 :=
  box26277_15_gram53_run0_eq

def box26277_15_gram53 : Tree 12 := .close 28 0x905393b890b7b3879087987597b380b3987385739753937193b891b885b793b787b19871b38797b59075817387b1b340b140b530b430b130
private theorem box26277_15_gram53_checked : box26277_15_gram53.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram51_right = true :=
  Tree.checkToFrom_close_eq box26277_15_gram53_run (by decide +kernel)

def box26277_15_gram51 : Tree 12 := .split 58 0xb38797b5916590b4817387b19650b530b130b387947590b4817387b17140b130b38797b594758173703287b1b530b130b387817387b1325065407140b130b3875273817371536072703287b1b130b3877364325063406574527371536072703287b163715341504187b054703270764071407320 0 11 (162732292030250) box26277_15_gram52 box26277_15_gram53
private theorem box26277_15_gram51_checked : box26277_15_gram51.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram45_right = true :=
  Tree.checkToFrom_split_eq box26277_15_gram51_run box26277_15_gram51_left_eq box26277_15_gram51_right_eq box26277_15_gram52_checked box26277_15_gram53_checked

def box26277_15_gram45 : Tree 12 := .split 4 0xb340b341b140b130 0 7 (105350909814690) box26277_15_gram46 box26277_15_gram51
private theorem box26277_15_gram45_checked : box26277_15_gram45.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram44_left = true :=
  Tree.checkToFrom_split_eq box26277_15_gram45_run box26277_15_gram45_left_eq box26277_15_gram45_right_eq box26277_15_gram46_checked box26277_15_gram51_checked

private theorem box26277_15_gram54_run : box26277_15_gram44_right.bind (run row26277Orientation.signs 0 0x0) = box26277_15_gram44_right :=
  run_from_zero row26277Orientation.signs 0 box26277_15_gram44_right

private def box26277_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram44_right 0 0 0 7 (105350909814690) false).map Grid.toRows)
private def box26277_15_gram54_left : Option (Grid 12) := box26277_15_gram54_leftRows.map Grid.ofRows
private theorem box26277_15_gram54_left_eq : splitChild? row26277Orientation.signs box26277_15_gram44_right 0 0 0 7 (105350909814690) false = box26277_15_gram54_left := by decide +kernel

private def box26277_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram44_right 0 0 0 7 (105350909814690) true).map Grid.toRows)
private def box26277_15_gram54_right : Option (Grid 12) := box26277_15_gram54_rightRows.map Grid.ofRows
private theorem box26277_15_gram54_right_eq : splitChild? row26277Orientation.signs box26277_15_gram44_right 0 0 0 7 (105350909814690) true = box26277_15_gram54_right := by decide +kernel

private def box26277_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram54_left.bind (run row26277Orientation.signs 3 0xb37073407140))).map Grid.toRows)
private def box26277_15_gram55_run0 : Option (Grid 12) := box26277_15_gram55_run0Rows.map Grid.ofRows
private theorem box26277_15_gram55_run0_eq : (box26277_15_gram54_left.bind (run row26277Orientation.signs 3 0xb37073407140)) = box26277_15_gram55_run0 := by decide +kernel

private theorem box26277_15_gram55_run : box26277_15_gram54_left.bind (run row26277Orientation.signs 3 0xb37073407140) = box26277_15_gram55_run0 :=
  box26277_15_gram55_run0_eq

private def box26277_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram55_run0 0 0 0 11 (194043335776376) false).map Grid.toRows)
private def box26277_15_gram55_left : Option (Grid 12) := box26277_15_gram55_leftRows.map Grid.ofRows
private theorem box26277_15_gram55_left_eq : splitChild? row26277Orientation.signs box26277_15_gram55_run0 0 0 0 11 (194043335776376) false = box26277_15_gram55_left := by decide +kernel

private def box26277_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram55_run0 0 0 0 11 (194043335776376) true).map Grid.toRows)
private def box26277_15_gram55_right : Option (Grid 12) := box26277_15_gram55_rightRows.map Grid.ofRows
private theorem box26277_15_gram55_right_eq : splitChild? row26277Orientation.signs box26277_15_gram55_run0 0 0 0 11 (194043335776376) true = box26277_15_gram55_right := by decide +kernel

private def box26277_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram55_left.bind (run row26277Orientation.signs 17 0x70b880b78073873080b787b1b13073b8b387807387b1b340b13073b887b3b470b340))).map Grid.toRows)
private def box26277_15_gram56_run0 : Option (Grid 12) := box26277_15_gram56_run0Rows.map Grid.ofRows
private theorem box26277_15_gram56_run0_eq : (box26277_15_gram55_left.bind (run row26277Orientation.signs 17 0x70b880b78073873080b787b1b13073b8b387807387b1b340b13073b887b3b470b340)) = box26277_15_gram56_run0 := by decide +kernel

private theorem box26277_15_gram56_run : box26277_15_gram55_left.bind (run row26277Orientation.signs 17 0x70b880b78073873080b787b1b13073b8b387807387b1b340b13073b887b3b470b340) = box26277_15_gram56_run0 :=
  box26277_15_gram56_run0_eq

def box26277_15_gram56 : Tree 12 := .close 17 0x70b880b78073873080b787b1b13073b8b387807387b1b340b13073b887b3b470b340
private theorem box26277_15_gram56_checked : box26277_15_gram56.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram55_left = true :=
  Tree.checkToFrom_close_eq box26277_15_gram56_run (by decide +kernel)

private def box26277_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram55_right.bind (run row26277Orientation.signs 14 0x73b8873073b880b787b1b370b13073b887b380b3b37073b8b340b470))).map Grid.toRows)
private def box26277_15_gram57_run0 : Option (Grid 12) := box26277_15_gram57_run0Rows.map Grid.ofRows
private theorem box26277_15_gram57_run0_eq : (box26277_15_gram55_right.bind (run row26277Orientation.signs 14 0x73b8873073b880b787b1b370b13073b887b380b3b37073b8b340b470)) = box26277_15_gram57_run0 := by decide +kernel

private theorem box26277_15_gram57_run : box26277_15_gram55_right.bind (run row26277Orientation.signs 14 0x73b8873073b880b787b1b370b13073b887b380b3b37073b8b340b470) = box26277_15_gram57_run0 :=
  box26277_15_gram57_run0_eq

def box26277_15_gram57 : Tree 12 := .close 14 0x73b8873073b880b787b1b370b13073b887b380b3b37073b8b340b470
private theorem box26277_15_gram57_checked : box26277_15_gram57.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram55_right = true :=
  Tree.checkToFrom_close_eq box26277_15_gram57_run (by decide +kernel)

def box26277_15_gram55 : Tree 12 := .split 3 0xb37073407140 0 11 (194043335776376) box26277_15_gram56 box26277_15_gram57
private theorem box26277_15_gram55_checked : box26277_15_gram55.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram54_left = true :=
  Tree.checkToFrom_split_eq box26277_15_gram55_run box26277_15_gram55_left_eq box26277_15_gram55_right_eq box26277_15_gram56_checked box26277_15_gram57_checked

private def box26277_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram54_right.bind (run row26277Orientation.signs 32 0x90b494757032975032507140213090b452737032947597503250654090b4736452737153703293b6947597503250b640634090b4527360727032906187b09460325090b47364527384633250b3406340b32063109475657452738073b6726072534150415470b270327076407320))).map Grid.toRows)
private def box26277_15_gram58_run0 : Option (Grid 12) := box26277_15_gram58_run0Rows.map Grid.ofRows
private theorem box26277_15_gram58_run0_eq : (box26277_15_gram54_right.bind (run row26277Orientation.signs 32 0x90b494757032975032507140213090b452737032947597503250654090b4736452737153703293b6947597503250b640634090b4527360727032906187b09460325090b47364527384633250b3406340b32063109475657452738073b6726072534150415470b270327076407320)) = box26277_15_gram58_run0 := by decide +kernel

private def box26277_15_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram58_run0.bind (run row26277Orientation.signs 23 0x90b494757032975032507140213090b452737032947597503250654090b4736452737153703293b6947597503250))).map Grid.toRows)
private def box26277_15_gram58_run32 : Option (Grid 12) := box26277_15_gram58_run32Rows.map Grid.ofRows
private theorem box26277_15_gram58_run32_eq : (box26277_15_gram58_run0.bind (run row26277Orientation.signs 23 0x90b494757032975032507140213090b452737032947597503250654090b4736452737153703293b6947597503250)) = box26277_15_gram58_run32 := by decide +kernel

private theorem box26277_15_gram58_run : box26277_15_gram54_right.bind (run row26277Orientation.signs 55 0x90b494757032975032507140213090b452737032947597503250654090b4736452737153703293b6947597503250b640634090b4527360727032906187b09460325090b47364527384633250b3406340b32063109475657452738073b6726072534150415470b270327076407320) = box26277_15_gram58_run32 :=
  run_from_eq row26277Orientation.signs 32 23 0x90b494757032975032507140213090b452737032947597503250654090b4736452737153703293b6947597503250b640634090b4527360727032906187b09460325090b47364527384633250b3406340b32063109475657452738073b6726072534150415470b270327076407320 box26277_15_gram58_run0_eq (box26277_15_gram58_run32_eq)

private def box26277_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram58_run32 0 0 0 11 (194043335776376) false).map Grid.toRows)
private def box26277_15_gram58_left : Option (Grid 12) := box26277_15_gram58_leftRows.map Grid.ofRows
private theorem box26277_15_gram58_left_eq : splitChild? row26277Orientation.signs box26277_15_gram58_run32 0 0 0 11 (194043335776376) false = box26277_15_gram58_left := by decide +kernel

private def box26277_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram58_run32 0 0 0 11 (194043335776376) true).map Grid.toRows)
private def box26277_15_gram58_right : Option (Grid 12) := box26277_15_gram58_rightRows.map Grid.ofRows
private theorem box26277_15_gram58_right_eq : splitChild? row26277Orientation.signs box26277_15_gram58_run32 0 0 0 11 (194043335776376) true = box26277_15_gram58_right := by decide +kernel

private def box26277_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram58_left.bind (run row26277Orientation.signs 32 0x8053538285b982b780b7807398529832853287b1982192503250b530b230b13093b885b782b7b387916590b492b38273527381732173715387b1b430b230b13093b873b892b7b38794759375817387b1b27097509650b340b140b130))).map Grid.toRows)
private def box26277_15_gram59_run0 : Option (Grid 12) := box26277_15_gram59_run0Rows.map Grid.ofRows
private theorem box26277_15_gram59_run0_eq : (box26277_15_gram58_left.bind (run row26277Orientation.signs 32 0x8053538285b982b780b7807398529832853287b1982192503250b530b230b13093b885b782b7b387916590b492b38273527381732173715387b1b430b230b13093b873b892b7b38794759375817387b1b27097509650b340b140b130)) = box26277_15_gram59_run0 := by decide +kernel

private def box26277_15_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram59_run0.bind (run row26277Orientation.signs 14 0x8053538285b982b780b7807398529832853287b1982192503250b530))).map Grid.toRows)
private def box26277_15_gram59_run32 : Option (Grid 12) := box26277_15_gram59_run32Rows.map Grid.ofRows
private theorem box26277_15_gram59_run32_eq : (box26277_15_gram59_run0.bind (run row26277Orientation.signs 14 0x8053538285b982b780b7807398529832853287b1982192503250b530)) = box26277_15_gram59_run32 := by decide +kernel

private theorem box26277_15_gram59_run : box26277_15_gram58_left.bind (run row26277Orientation.signs 46 0x8053538285b982b780b7807398529832853287b1982192503250b530b230b13093b885b782b7b387916590b492b38273527381732173715387b1b430b230b13093b873b892b7b38794759375817387b1b27097509650b340b140b130) = box26277_15_gram59_run32 :=
  run_from_eq row26277Orientation.signs 32 14 0x8053538285b982b780b7807398529832853287b1982192503250b530b230b13093b885b782b7b387916590b492b38273527381732173715387b1b430b230b13093b873b892b7b38794759375817387b1b27097509650b340b140b130 box26277_15_gram59_run0_eq (box26277_15_gram59_run32_eq)

def box26277_15_gram59 : Tree 12 := .close 46 0x8053538285b982b780b7807398529832853287b1982192503250b530b230b13093b885b782b7b387916590b492b38273527381732173715387b1b430b230b13093b873b892b7b38794759375817387b1b27097509650b340b140b130
private theorem box26277_15_gram59_checked : box26277_15_gram59.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram58_left = true :=
  Tree.checkToFrom_close_eq box26277_15_gram59_run (by decide +kernel)

private def box26277_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram58_right.bind (run row26277Orientation.signs 32 0x85b99832853282b1925032509840b530843093b892b782b780b7b38794759375827352738173807387b19750b230b13073b8b38790b487b1b270b340b140b130))).map Grid.toRows)
private def box26277_15_gram60_run0 : Option (Grid 12) := box26277_15_gram60_run0Rows.map Grid.ofRows
private theorem box26277_15_gram60_run0_eq : (box26277_15_gram58_right.bind (run row26277Orientation.signs 32 0x85b99832853282b1925032509840b530843093b892b782b780b7b38794759375827352738173807387b19750b230b13073b8b38790b487b1b270b340b140b130)) = box26277_15_gram60_run0 := by decide +kernel

private theorem box26277_15_gram60_run : box26277_15_gram58_right.bind (run row26277Orientation.signs 32 0x85b99832853282b1925032509840b530843093b892b782b780b7b38794759375827352738173807387b19750b230b13073b8b38790b487b1b270b340b140b130) = box26277_15_gram60_run0 :=
  box26277_15_gram60_run0_eq

def box26277_15_gram60 : Tree 12 := .close 32 0x85b99832853282b1925032509840b530843093b892b782b780b7b38794759375827352738173807387b19750b230b13073b8b38790b487b1b270b340b140b130
private theorem box26277_15_gram60_checked : box26277_15_gram60.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram58_right = true :=
  Tree.checkToFrom_close_eq box26277_15_gram60_run (by decide +kernel)

def box26277_15_gram58 : Tree 12 := .split 55 0x90b494757032975032507140213090b452737032947597503250654090b4736452737153703293b6947597503250b640634090b4527360727032906187b09460325090b47364527384633250b3406340b32063109475657452738073b6726072534150415470b270327076407320 0 11 (194043335776376) box26277_15_gram59 box26277_15_gram60
private theorem box26277_15_gram58_checked : box26277_15_gram58.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram54_right = true :=
  Tree.checkToFrom_split_eq box26277_15_gram58_run box26277_15_gram58_left_eq box26277_15_gram58_right_eq box26277_15_gram59_checked box26277_15_gram60_checked

def box26277_15_gram54 : Tree 12 := .split 0 0x0 0 7 (105350909814690) box26277_15_gram55 box26277_15_gram58
private theorem box26277_15_gram54_checked : box26277_15_gram54.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram44_right = true :=
  Tree.checkToFrom_split_eq box26277_15_gram54_run box26277_15_gram54_left_eq box26277_15_gram54_right_eq box26277_15_gram55_checked box26277_15_gram58_checked

def box26277_15_gram44 : Tree 12 := .split 2 0x50415470 0 11 (178387813903313) box26277_15_gram45 box26277_15_gram54
private theorem box26277_15_gram44_checked : box26277_15_gram44.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box26277_15_gram44_run box26277_15_gram44_left_eq box26277_15_gram44_right_eq box26277_15_gram45_checked box26277_15_gram54_checked

def box26277_15_gram30 : Tree 12 := .split 0 0x0 0 7 (80247028800549) box26277_15_gram31 box26277_15_gram44
theorem box26277_15_gram30_checked : box26277_15_gram30.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box26277_15_gram30_run box26277_15_gram30_left_eq box26277_15_gram30_right_eq box26277_15_gram31_checked box26277_15_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
