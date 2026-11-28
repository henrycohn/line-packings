module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

/-! # Gram checks for row 19941 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_19_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram45_left.bind (run row19941Orientation.signs 5 0x708193b887b381b3b731))).map Grid.toRows)
private def box19941_19_gram46_run0 : Option (Grid 12) := box19941_19_gram46_run0Rows.map Grid.ofRows
private theorem box19941_19_gram46_run0_eq : (box19941_19_gram45_left.bind (run row19941Orientation.signs 5 0x708193b887b381b3b731)) = box19941_19_gram46_run0 := by decide +kernel

private theorem box19941_19_gram46_run : box19941_19_gram45_left.bind (run row19941Orientation.signs 5 0x708193b887b381b3b731) = box19941_19_gram46_run0 :=
  box19941_19_gram46_run0_eq

private def box19941_19_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram46_run0 0 0 4 11 (46813935644152) false).map Grid.toRows)
private def box19941_19_gram46_left : Option (Grid 12) := box19941_19_gram46_leftRows.map Grid.ofRows
private theorem box19941_19_gram46_left_eq : splitChild? row19941Orientation.signs box19941_19_gram46_run0 0 0 4 11 (46813935644152) false = box19941_19_gram46_left := by decide +kernel

private def box19941_19_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram46_run0 0 0 4 11 (46813935644152) true).map Grid.toRows)
private def box19941_19_gram46_right : Option (Grid 12) := box19941_19_gram46_rightRows.map Grid.ofRows
private theorem box19941_19_gram46_right_eq : splitChild? row19941Orientation.signs box19941_19_gram46_run0 0 0 4 11 (46813935644152) true = box19941_19_gram46_right := by decide +kernel

private theorem box19941_19_gram47_run : box19941_19_gram46_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram46_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram46_left

private def box19941_19_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram46_left 0 0 1 11 (58290243255844) false).map Grid.toRows)
private def box19941_19_gram47_left : Option (Grid 12) := box19941_19_gram47_leftRows.map Grid.ofRows
private theorem box19941_19_gram47_left_eq : splitChild? row19941Orientation.signs box19941_19_gram46_left 0 0 1 11 (58290243255844) false = box19941_19_gram47_left := by decide +kernel

private def box19941_19_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram46_left 0 0 1 11 (58290243255844) true).map Grid.toRows)
private def box19941_19_gram47_right : Option (Grid 12) := box19941_19_gram47_rightRows.map Grid.ofRows
private theorem box19941_19_gram47_right_eq : splitChild? row19941Orientation.signs box19941_19_gram46_left 0 0 1 11 (58290243255844) true = box19941_19_gram47_right := by decide +kernel

private def box19941_19_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram47_left.bind (run row19941Orientation.signs 3 0xb652b251b031))).map Grid.toRows)
private def box19941_19_gram48_run0 : Option (Grid 12) := box19941_19_gram48_run0Rows.map Grid.ofRows
private theorem box19941_19_gram48_run0_eq : (box19941_19_gram47_left.bind (run row19941Orientation.signs 3 0xb652b251b031)) = box19941_19_gram48_run0 := by decide +kernel

private theorem box19941_19_gram48_run : box19941_19_gram47_left.bind (run row19941Orientation.signs 3 0xb652b251b031) = box19941_19_gram48_run0 :=
  box19941_19_gram48_run0_eq

private def box19941_19_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram48_run0 0 0 4 11 (35337628032460) false).map Grid.toRows)
private def box19941_19_gram48_left : Option (Grid 12) := box19941_19_gram48_leftRows.map Grid.ofRows
private theorem box19941_19_gram48_left_eq : splitChild? row19941Orientation.signs box19941_19_gram48_run0 0 0 4 11 (35337628032460) false = box19941_19_gram48_left := by decide +kernel

private def box19941_19_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram48_run0 0 0 4 11 (35337628032460) true).map Grid.toRows)
private def box19941_19_gram48_right : Option (Grid 12) := box19941_19_gram48_rightRows.map Grid.ofRows
private theorem box19941_19_gram48_right_eq : splitChild? row19941Orientation.signs box19941_19_gram48_run0 0 0 4 11 (35337628032460) true = box19941_19_gram48_right := by decide +kernel

private def box19941_19_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram48_left.bind (run row19941Orientation.signs 2 0x7183b073))).map Grid.toRows)
private def box19941_19_gram49_run0 : Option (Grid 12) := box19941_19_gram49_run0Rows.map Grid.ofRows
private theorem box19941_19_gram49_run0_eq : (box19941_19_gram48_left.bind (run row19941Orientation.signs 2 0x7183b073)) = box19941_19_gram49_run0 := by decide +kernel

private theorem box19941_19_gram49_run : box19941_19_gram48_left.bind (run row19941Orientation.signs 2 0x7183b073) = box19941_19_gram49_run0 :=
  box19941_19_gram49_run0_eq

private def box19941_19_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram49_run0 0 0 3 11 (-148865793861055) false).map Grid.toRows)
private def box19941_19_gram49_left : Option (Grid 12) := box19941_19_gram49_leftRows.map Grid.ofRows
private theorem box19941_19_gram49_left_eq : splitChild? row19941Orientation.signs box19941_19_gram49_run0 0 0 3 11 (-148865793861055) false = box19941_19_gram49_left := by decide +kernel

private def box19941_19_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram49_run0 0 0 3 11 (-148865793861055) true).map Grid.toRows)
private def box19941_19_gram49_right : Option (Grid 12) := box19941_19_gram49_rightRows.map Grid.ofRows
private theorem box19941_19_gram49_right_eq : splitChild? row19941Orientation.signs box19941_19_gram49_run0 0 0 3 11 (-148865793861055) true = box19941_19_gram49_right := by decide +kernel

private def box19941_19_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram49_left.bind (run row19941Orientation.signs 26 0x5362536161203210637561b460b421535362b6526052653264b163b140b1b671b25175315021213061203210b073215353b1b731))).map Grid.toRows)
private def box19941_19_gram50_run0 : Option (Grid 12) := box19941_19_gram50_run0Rows.map Grid.ofRows
private theorem box19941_19_gram50_run0_eq : (box19941_19_gram49_left.bind (run row19941Orientation.signs 26 0x5362536161203210637561b460b421535362b6526052653264b163b140b1b671b25175315021213061203210b073215353b1b731)) = box19941_19_gram50_run0 := by decide +kernel

private theorem box19941_19_gram50_run : box19941_19_gram49_left.bind (run row19941Orientation.signs 26 0x5362536161203210637561b460b421535362b6526052653264b163b140b1b671b25175315021213061203210b073215353b1b731) = box19941_19_gram50_run0 :=
  box19941_19_gram50_run0_eq

def box19941_19_gram50 : Tree 12 := .close 26 0x5362536161203210637561b460b421535362b6526052653264b163b140b1b671b25175315021213061203210b073215353b1b731
private theorem box19941_19_gram50_checked : box19941_19_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram49_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram50_run (by decide +kernel)

private def box19941_19_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram49_right.bind (run row19941Orientation.signs 11 0x6520903160b4918484b0817340b1b67187b3b07370b1))).map Grid.toRows)
private def box19941_19_gram51_run0 : Option (Grid 12) := box19941_19_gram51_run0Rows.map Grid.ofRows
private theorem box19941_19_gram51_run0_eq : (box19941_19_gram49_right.bind (run row19941Orientation.signs 11 0x6520903160b4918484b0817340b1b67187b3b07370b1)) = box19941_19_gram51_run0 := by decide +kernel

private theorem box19941_19_gram51_run : box19941_19_gram49_right.bind (run row19941Orientation.signs 11 0x6520903160b4918484b0817340b1b67187b3b07370b1) = box19941_19_gram51_run0 :=
  box19941_19_gram51_run0_eq

private def box19941_19_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram51_run0 0 0 1 11 (52552089449998) false).map Grid.toRows)
private def box19941_19_gram51_left : Option (Grid 12) := box19941_19_gram51_leftRows.map Grid.ofRows
private theorem box19941_19_gram51_left_eq : splitChild? row19941Orientation.signs box19941_19_gram51_run0 0 0 1 11 (52552089449998) false = box19941_19_gram51_left := by decide +kernel

private def box19941_19_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram51_run0 0 0 1 11 (52552089449998) true).map Grid.toRows)
private def box19941_19_gram51_right : Option (Grid 12) := box19941_19_gram51_rightRows.map Grid.ofRows
private theorem box19941_19_gram51_right_eq : splitChild? row19941Orientation.signs box19941_19_gram51_run0 0 0 1 11 (52552089449998) true = box19941_19_gram51_right := by decide +kernel

private def box19941_19_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram51_left.bind (run row19941Orientation.signs 32 0x8094906292312130321093b821b5b26560b4b964b652653263b1b25164b061b0b6802130321086949184b652b25184b064b02153b652605253b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_19_gram52_run0 : Option (Grid 12) := box19941_19_gram52_run0Rows.map Grid.ofRows
private theorem box19941_19_gram52_run0_eq : (box19941_19_gram51_left.bind (run row19941Orientation.signs 32 0x8094906292312130321093b821b5b26560b4b964b652653263b1b25164b061b0b6802130321086949184b652b25184b064b02153b652605253b150b140b1b671b251b731b031)) = box19941_19_gram52_run0 := by decide +kernel

private def box19941_19_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram52_run0.bind (run row19941Orientation.signs 3 0x809490629231))).map Grid.toRows)
private def box19941_19_gram52_run32 : Option (Grid 12) := box19941_19_gram52_run32Rows.map Grid.ofRows
private theorem box19941_19_gram52_run32_eq : (box19941_19_gram52_run0.bind (run row19941Orientation.signs 3 0x809490629231)) = box19941_19_gram52_run32 := by decide +kernel

private theorem box19941_19_gram52_run : box19941_19_gram51_left.bind (run row19941Orientation.signs 35 0x8094906292312130321093b821b5b26560b4b964b652653263b1b25164b061b0b6802130321086949184b652b25184b064b02153b652605253b150b140b1b671b251b731b031) = box19941_19_gram52_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x8094906292312130321093b821b5b26560b4b964b652653263b1b25164b061b0b6802130321086949184b652b25184b064b02153b652605253b150b140b1b671b251b731b031 box19941_19_gram52_run0_eq (box19941_19_gram52_run32_eq)

def box19941_19_gram52 : Tree 12 := .close 35 0x8094906292312130321093b821b5b26560b4b964b652653263b1b25164b061b0b6802130321086949184b652b25184b064b02153b652605253b150b140b1b671b251b731b031
private theorem box19941_19_gram52_checked : box19941_19_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram51_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram52_run (by decide +kernel)

private def box19941_19_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram51_right.bind (run row19941Orientation.signs 32 0x908480a3906292b1a0b18490b980b940b26560b491849084a8b39062b6526052653250b140b1b671b251a341923184b064b0213061203210a1b4a0b460b4918481b3b0732153605264b153b143b170b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_19_gram53_run0 : Option (Grid 12) := box19941_19_gram53_run0Rows.map Grid.ofRows
private theorem box19941_19_gram53_run0_eq : (box19941_19_gram51_right.bind (run row19941Orientation.signs 32 0x908480a3906292b1a0b18490b980b940b26560b491849084a8b39062b6526052653250b140b1b671b251a341923184b064b0213061203210a1b4a0b460b4918481b3b0732153605264b153b143b170b150b140b1b671b731b031)) = box19941_19_gram53_run0 := by decide +kernel

private def box19941_19_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram53_run0.bind (run row19941Orientation.signs 13 0x908480a3906292b1a0b18490b980b940b26560b491849084a8b3))).map Grid.toRows)
private def box19941_19_gram53_run32 : Option (Grid 12) := box19941_19_gram53_run32Rows.map Grid.ofRows
private theorem box19941_19_gram53_run32_eq : (box19941_19_gram53_run0.bind (run row19941Orientation.signs 13 0x908480a3906292b1a0b18490b980b940b26560b491849084a8b3)) = box19941_19_gram53_run32 := by decide +kernel

private theorem box19941_19_gram53_run : box19941_19_gram51_right.bind (run row19941Orientation.signs 45 0x908480a3906292b1a0b18490b980b940b26560b491849084a8b39062b6526052653250b140b1b671b251a341923184b064b0213061203210a1b4a0b460b4918481b3b0732153605264b153b143b170b150b140b1b671b731b031) = box19941_19_gram53_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x908480a3906292b1a0b18490b980b940b26560b491849084a8b39062b6526052653250b140b1b671b251a341923184b064b0213061203210a1b4a0b460b4918481b3b0732153605264b153b143b170b150b140b1b671b731b031 box19941_19_gram53_run0_eq (box19941_19_gram53_run32_eq)

def box19941_19_gram53 : Tree 12 := .close 45 0x908480a3906292b1a0b18490b980b940b26560b491849084a8b39062b6526052653250b140b1b671b251a341923184b064b0213061203210a1b4a0b460b4918481b3b0732153605264b153b143b170b150b140b1b671b731b031
private theorem box19941_19_gram53_checked : box19941_19_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram51_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram53_run (by decide +kernel)

def box19941_19_gram51 : Tree 12 := .split 11 0x6520903160b4918484b0817340b1b67187b3b07370b1 1 11 (52552089449998) box19941_19_gram52 box19941_19_gram53
private theorem box19941_19_gram51_checked : box19941_19_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram49_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram51_run box19941_19_gram51_left_eq box19941_19_gram51_right_eq box19941_19_gram52_checked box19941_19_gram53_checked

def box19941_19_gram49 : Tree 12 := .split 2 0x7183b073 3 11 (-148865793861055) box19941_19_gram50 box19941_19_gram51
private theorem box19941_19_gram49_checked : box19941_19_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram48_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram49_run box19941_19_gram49_left_eq box19941_19_gram49_right_eq box19941_19_gram50_checked box19941_19_gram51_checked

private def box19941_19_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram48_right.bind (run row19941Orientation.signs 16 0x40b1612061b470b460b4b073b34164b143b170b140b1b67174ba71baa1b4b073))).map Grid.toRows)
private def box19941_19_gram54_run0 : Option (Grid 12) := box19941_19_gram54_run0Rows.map Grid.ofRows
private theorem box19941_19_gram54_run0_eq : (box19941_19_gram48_right.bind (run row19941Orientation.signs 16 0x40b1612061b470b460b4b073b34164b143b170b140b1b67174ba71baa1b4b073)) = box19941_19_gram54_run0 := by decide +kernel

private theorem box19941_19_gram54_run : box19941_19_gram48_right.bind (run row19941Orientation.signs 16 0x40b1612061b470b460b4b073b34164b143b170b140b1b67174ba71baa1b4b073) = box19941_19_gram54_run0 :=
  box19941_19_gram54_run0_eq

private def box19941_19_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram54_run0 0 0 3 11 (-149041771281804) false).map Grid.toRows)
private def box19941_19_gram54_left : Option (Grid 12) := box19941_19_gram54_leftRows.map Grid.ofRows
private theorem box19941_19_gram54_left_eq : splitChild? row19941Orientation.signs box19941_19_gram54_run0 0 0 3 11 (-149041771281804) false = box19941_19_gram54_left := by decide +kernel

private def box19941_19_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram54_run0 0 0 3 11 (-149041771281804) true).map Grid.toRows)
private def box19941_19_gram54_right : Option (Grid 12) := box19941_19_gram54_rightRows.map Grid.ofRows
private theorem box19941_19_gram54_right_eq : splitChild? row19941Orientation.signs box19941_19_gram54_run0 0 0 3 11 (-149041771281804) true = box19941_19_gram54_right := by decide +kernel

private def box19941_19_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram54_left.bind (run row19941Orientation.signs 32 0xb640b6306320649886a76375869487b3b07360526532a6b164b140b1b671b3417531502184b021306120321071bab6a761b460b4a8b380b3b0732153a6b164b1a3b153b143b1b671b731b031))).map Grid.toRows)
private def box19941_19_gram55_run0 : Option (Grid 12) := box19941_19_gram55_run0Rows.map Grid.ofRows
private theorem box19941_19_gram55_run0_eq : (box19941_19_gram54_left.bind (run row19941Orientation.signs 32 0xb640b6306320649886a76375869487b3b07360526532a6b164b140b1b671b3417531502184b021306120321071bab6a761b460b4a8b380b3b0732153a6b164b1a3b153b143b1b671b731b031)) = box19941_19_gram55_run0 := by decide +kernel

private def box19941_19_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram55_run0.bind (run row19941Orientation.signs 6 0xb640b6306320649886a76375))).map Grid.toRows)
private def box19941_19_gram55_run32 : Option (Grid 12) := box19941_19_gram55_run32Rows.map Grid.ofRows
private theorem box19941_19_gram55_run32_eq : (box19941_19_gram55_run0.bind (run row19941Orientation.signs 6 0xb640b6306320649886a76375)) = box19941_19_gram55_run32 := by decide +kernel

private theorem box19941_19_gram55_run : box19941_19_gram54_left.bind (run row19941Orientation.signs 38 0xb640b6306320649886a76375869487b3b07360526532a6b164b140b1b671b3417531502184b021306120321071bab6a761b460b4a8b380b3b0732153a6b164b1a3b153b143b1b671b731b031) = box19941_19_gram55_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0xb640b6306320649886a76375869487b3b07360526532a6b164b140b1b671b3417531502184b021306120321071bab6a761b460b4a8b380b3b0732153a6b164b1a3b153b143b1b671b731b031 box19941_19_gram55_run0_eq (box19941_19_gram55_run32_eq)

def box19941_19_gram55 : Tree 12 := .close 38 0xb640b6306320649886a76375869487b3b07360526532a6b164b140b1b671b3417531502184b021306120321071bab6a761b460b4a8b380b3b0732153a6b164b1a3b153b143b1b671b731b031
private theorem box19941_19_gram55_checked : box19941_19_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram54_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram55_run (by decide +kernel)

private def box19941_19_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram54_right.bind (run row19941Orientation.signs 14 0x61b460b4b67184b0612071838173605250b140b160b487b381b3b073))).map Grid.toRows)
private def box19941_19_gram56_run0 : Option (Grid 12) := box19941_19_gram56_run0Rows.map Grid.ofRows
private theorem box19941_19_gram56_run0_eq : (box19941_19_gram54_right.bind (run row19941Orientation.signs 14 0x61b460b4b67184b0612071838173605250b140b160b487b381b3b073)) = box19941_19_gram56_run0 := by decide +kernel

private theorem box19941_19_gram56_run : box19941_19_gram54_right.bind (run row19941Orientation.signs 14 0x61b460b4b67184b0612071838173605250b140b160b487b381b3b073) = box19941_19_gram56_run0 :=
  box19941_19_gram56_run0_eq

private def box19941_19_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram56_run0 0 0 1 11 (52552089449998) false).map Grid.toRows)
private def box19941_19_gram56_left : Option (Grid 12) := box19941_19_gram56_leftRows.map Grid.ofRows
private theorem box19941_19_gram56_left_eq : splitChild? row19941Orientation.signs box19941_19_gram56_run0 0 0 1 11 (52552089449998) false = box19941_19_gram56_left := by decide +kernel

private def box19941_19_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram56_run0 0 0 1 11 (52552089449998) true).map Grid.toRows)
private def box19941_19_gram56_right : Option (Grid 12) := box19941_19_gram56_rightRows.map Grid.ofRows
private theorem box19941_19_gram56_right_eq : splitChild? row19941Orientation.signs box19941_19_gram56_run0 0 0 1 11 (52552089449998) true = box19941_19_gram56_right := by decide +kernel

private def box19941_19_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram56_left.bind (run row19941Orientation.signs 32 0x8094906292719761726161b0b68061b460b4869491849764b652b25184b064b0b6802130321074ba86942153b6526052653274b164b163b153b150b140b1b671b251b731b0316120))).map Grid.toRows)
private def box19941_19_gram57_run0 : Option (Grid 12) := box19941_19_gram57_run0Rows.map Grid.ofRows
private theorem box19941_19_gram57_run0_eq : (box19941_19_gram56_left.bind (run row19941Orientation.signs 32 0x8094906292719761726161b0b68061b460b4869491849764b652b25184b064b0b6802130321074ba86942153b6526052653274b164b163b153b150b140b1b671b251b731b0316120)) = box19941_19_gram57_run0 := by decide +kernel

private def box19941_19_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram57_run0.bind (run row19941Orientation.signs 4 0x8094906292719761))).map Grid.toRows)
private def box19941_19_gram57_run32 : Option (Grid 12) := box19941_19_gram57_run32Rows.map Grid.ofRows
private theorem box19941_19_gram57_run32_eq : (box19941_19_gram57_run0.bind (run row19941Orientation.signs 4 0x8094906292719761)) = box19941_19_gram57_run32 := by decide +kernel

private theorem box19941_19_gram57_run : box19941_19_gram56_left.bind (run row19941Orientation.signs 36 0x8094906292719761726161b0b68061b460b4869491849764b652b25184b064b0b6802130321074ba86942153b6526052653274b164b163b153b150b140b1b671b251b731b0316120) = box19941_19_gram57_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x8094906292719761726161b0b68061b460b4869491849764b652b25184b064b0b6802130321074ba86942153b6526052653274b164b163b153b150b140b1b671b251b731b0316120 box19941_19_gram57_run0_eq (box19941_19_gram57_run32_eq)

def box19941_19_gram57 : Tree 12 := .close 36 0x8094906292719761726161b0b68061b460b4869491849764b652b25184b064b0b6802130321074ba86942153b6526052653274b164b163b153b150b140b1b671b251b731b0316120
private theorem box19941_19_gram57_checked : box19941_19_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram56_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram57_run (by decide +kernel)

private def box19941_19_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram56_right.bind (run row19941Orientation.signs 26 0x8094906292719761726161b49184976484b064b0612074ba71ba2153b6526052653274b163b153b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_19_gram58_run0 : Option (Grid 12) := box19941_19_gram58_run0Rows.map Grid.ofRows
private theorem box19941_19_gram58_run0_eq : (box19941_19_gram56_right.bind (run row19941Orientation.signs 26 0x8094906292719761726161b49184976484b064b0612074ba71ba2153b6526052653274b163b153b150b140b1b671b251b731b031)) = box19941_19_gram58_run0 := by decide +kernel

private theorem box19941_19_gram58_run : box19941_19_gram56_right.bind (run row19941Orientation.signs 26 0x8094906292719761726161b49184976484b064b0612074ba71ba2153b6526052653274b163b153b150b140b1b671b251b731b031) = box19941_19_gram58_run0 :=
  box19941_19_gram58_run0_eq

def box19941_19_gram58 : Tree 12 := .close 26 0x8094906292719761726161b49184976484b064b0612074ba71ba2153b6526052653274b163b153b150b140b1b671b251b731b031
private theorem box19941_19_gram58_checked : box19941_19_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram56_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram58_run (by decide +kernel)

def box19941_19_gram56 : Tree 12 := .split 14 0x61b460b4b67184b0612071838173605250b140b160b487b381b3b073 1 11 (52552089449998) box19941_19_gram57 box19941_19_gram58
private theorem box19941_19_gram56_checked : box19941_19_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram54_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram56_run box19941_19_gram56_left_eq box19941_19_gram56_right_eq box19941_19_gram57_checked box19941_19_gram58_checked

def box19941_19_gram54 : Tree 12 := .split 16 0x40b1612061b470b460b4b073b34164b143b170b140b1b67174ba71baa1b4b073 3 11 (-149041771281804) box19941_19_gram55 box19941_19_gram56
private theorem box19941_19_gram54_checked : box19941_19_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram48_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram54_run box19941_19_gram54_left_eq box19941_19_gram54_right_eq box19941_19_gram55_checked box19941_19_gram56_checked

def box19941_19_gram48 : Tree 12 := .split 3 0xb652b251b031 4 11 (35337628032460) box19941_19_gram49 box19941_19_gram54
private theorem box19941_19_gram48_checked : box19941_19_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram47_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram48_run box19941_19_gram48_left_eq box19941_19_gram48_right_eq box19941_19_gram49_checked box19941_19_gram54_checked

private def box19941_19_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram47_right.bind (run row19941Orientation.signs 19 0x10535362502121303210215353622130321021535362653232102153213063203210215353b1))).map Grid.toRows)
private def box19941_19_gram59_run0 : Option (Grid 12) := box19941_19_gram59_run0Rows.map Grid.ofRows
private theorem box19941_19_gram59_run0_eq : (box19941_19_gram47_right.bind (run row19941Orientation.signs 19 0x10535362502121303210215353622130321021535362653232102153213063203210215353b1)) = box19941_19_gram59_run0 := by decide +kernel

private theorem box19941_19_gram59_run : box19941_19_gram47_right.bind (run row19941Orientation.signs 19 0x10535362502121303210215353622130321021535362653232102153213063203210215353b1) = box19941_19_gram59_run0 :=
  box19941_19_gram59_run0_eq

def box19941_19_gram59 : Tree 12 := .close 19 0x10535362502121303210215353622130321021535362653232102153213063203210215353b1
private theorem box19941_19_gram59_checked : box19941_19_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram47_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram59_run (by decide +kernel)

def box19941_19_gram47 : Tree 12 := .split 0 0x0 1 11 (58290243255844) box19941_19_gram48 box19941_19_gram59
private theorem box19941_19_gram47_checked : box19941_19_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram46_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram47_run box19941_19_gram47_left_eq box19941_19_gram47_right_eq box19941_19_gram48_checked box19941_19_gram59_checked

private def box19941_19_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram46_right.bind (run row19941Orientation.signs 4 0xb073703171baa1b4))).map Grid.toRows)
private def box19941_19_gram60_run0 : Option (Grid 12) := box19941_19_gram60_run0Rows.map Grid.ofRows
private theorem box19941_19_gram60_run0_eq : (box19941_19_gram46_right.bind (run row19941Orientation.signs 4 0xb073703171baa1b4)) = box19941_19_gram60_run0 := by decide +kernel

private theorem box19941_19_gram60_run : box19941_19_gram46_right.bind (run row19941Orientation.signs 4 0xb073703171baa1b4) = box19941_19_gram60_run0 :=
  box19941_19_gram60_run0_eq

private def box19941_19_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram60_run0 0 0 1 11 (58290243255844) false).map Grid.toRows)
private def box19941_19_gram60_left : Option (Grid 12) := box19941_19_gram60_leftRows.map Grid.ofRows
private theorem box19941_19_gram60_left_eq : splitChild? row19941Orientation.signs box19941_19_gram60_run0 0 0 1 11 (58290243255844) false = box19941_19_gram60_left := by decide +kernel

private def box19941_19_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram60_run0 0 0 1 11 (58290243255844) true).map Grid.toRows)
private def box19941_19_gram60_right : Option (Grid 12) := box19941_19_gram60_rightRows.map Grid.ofRows
private theorem box19941_19_gram60_right_eq : splitChild? row19941Orientation.signs box19941_19_gram60_run0 0 0 1 11 (58290243255844) true = box19941_19_gram60_right := by decide +kernel

private def box19941_19_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram60_left.bind (run row19941Orientation.signs 7 0x74ba65b2b652b671b251b731b031))).map Grid.toRows)
private def box19941_19_gram61_run0 : Option (Grid 12) := box19941_19_gram61_run0Rows.map Grid.ofRows
private theorem box19941_19_gram61_run0_eq : (box19941_19_gram60_left.bind (run row19941Orientation.signs 7 0x74ba65b2b652b671b251b731b031)) = box19941_19_gram61_run0 := by decide +kernel

private theorem box19941_19_gram61_run : box19941_19_gram60_left.bind (run row19941Orientation.signs 7 0x74ba65b2b652b671b251b731b031) = box19941_19_gram61_run0 :=
  box19941_19_gram61_run0_eq

private def box19941_19_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram61_run0 0 0 3 11 (-150100704149381) false).map Grid.toRows)
private def box19941_19_gram61_left : Option (Grid 12) := box19941_19_gram61_leftRows.map Grid.ofRows
private theorem box19941_19_gram61_left_eq : splitChild? row19941Orientation.signs box19941_19_gram61_run0 0 0 3 11 (-150100704149381) false = box19941_19_gram61_left := by decide +kernel

private def box19941_19_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram61_run0 0 0 3 11 (-150100704149381) true).map Grid.toRows)
private def box19941_19_gram61_right : Option (Grid 12) := box19941_19_gram61_rightRows.map Grid.ofRows
private theorem box19941_19_gram61_right_eq : splitChild? row19941Orientation.signs box19941_19_gram61_run0 0 0 3 11 (-150100704149381) true = box19941_19_gram61_right := by decide +kernel

private def box19941_19_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram61_left.bind (run row19941Orientation.signs 10 0xb1a7a1b471b4b7a4a17474b1b47174ba71bab731))).map Grid.toRows)
private def box19941_19_gram62_run0 : Option (Grid 12) := box19941_19_gram62_run0Rows.map Grid.ofRows
private theorem box19941_19_gram62_run0_eq : (box19941_19_gram61_left.bind (run row19941Orientation.signs 10 0xb1a7a1b471b4b7a4a17474b1b47174ba71bab731)) = box19941_19_gram62_run0 := by decide +kernel

private theorem box19941_19_gram62_run : box19941_19_gram61_left.bind (run row19941Orientation.signs 10 0xb1a7a1b471b4b7a4a17474b1b47174ba71bab731) = box19941_19_gram62_run0 :=
  box19941_19_gram62_run0_eq

def box19941_19_gram62 : Tree 12 := .close 10 0xb1a7a1b471b4b7a4a17474b1b47174ba71bab731
private theorem box19941_19_gram62_checked : box19941_19_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram61_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram62_run (by decide +kernel)

private def box19941_19_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram61_right.bind (run row19941Orientation.signs 9 0x612060b48173605250b140b187b381b3b073))).map Grid.toRows)
private def box19941_19_gram63_run0 : Option (Grid 12) := box19941_19_gram63_run0Rows.map Grid.ofRows
private theorem box19941_19_gram63_run0_eq : (box19941_19_gram61_right.bind (run row19941Orientation.signs 9 0x612060b48173605250b140b187b381b3b073)) = box19941_19_gram63_run0 := by decide +kernel

private theorem box19941_19_gram63_run : box19941_19_gram61_right.bind (run row19941Orientation.signs 9 0x612060b48173605250b140b187b381b3b073) = box19941_19_gram63_run0 :=
  box19941_19_gram63_run0_eq

private def box19941_19_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram63_run0 0 0 4 11 (58290243255844) false).map Grid.toRows)
private def box19941_19_gram63_left : Option (Grid 12) := box19941_19_gram63_leftRows.map Grid.ofRows
private theorem box19941_19_gram63_left_eq : splitChild? row19941Orientation.signs box19941_19_gram63_run0 0 0 4 11 (58290243255844) false = box19941_19_gram63_left := by decide +kernel

private def box19941_19_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram63_run0 0 0 4 11 (58290243255844) true).map Grid.toRows)
private def box19941_19_gram63_right : Option (Grid 12) := box19941_19_gram63_rightRows.map Grid.ofRows
private theorem box19941_19_gram63_right_eq : splitChild? row19941Orientation.signs box19941_19_gram63_run0 0 0 4 11 (58290243255844) true = box19941_19_gram63_right := by decide +kernel

private def box19941_19_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram63_left.bind (run row19941Orientation.signs 28 0x40988094906292719761726161b460b49174976464b1b6a1b67161526532637061b460b49184a6b174b164b1b671703184b071baa1b440b1))).map Grid.toRows)
private def box19941_19_gram64_run0 : Option (Grid 12) := box19941_19_gram64_run0Rows.map Grid.ofRows
private theorem box19941_19_gram64_run0_eq : (box19941_19_gram63_left.bind (run row19941Orientation.signs 28 0x40988094906292719761726161b460b49174976464b1b6a1b67161526532637061b460b49184a6b174b164b1b671703184b071baa1b440b1)) = box19941_19_gram64_run0 := by decide +kernel

private theorem box19941_19_gram64_run : box19941_19_gram63_left.bind (run row19941Orientation.signs 28 0x40988094906292719761726161b460b49174976464b1b6a1b67161526532637061b460b49184a6b174b164b1b671703184b071baa1b440b1) = box19941_19_gram64_run0 :=
  box19941_19_gram64_run0_eq

def box19941_19_gram64 : Tree 12 := .close 28 0x40988094906292719761726161b460b49174976464b1b6a1b67161526532637061b460b49184a6b174b164b1b671703184b071baa1b440b1
private theorem box19941_19_gram64_checked : box19941_19_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram63_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram64_run (by decide +kernel)

private def box19941_19_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram63_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4))).map Grid.toRows)
private def box19941_19_gram65_run0 : Option (Grid 12) := box19941_19_gram65_run0Rows.map Grid.ofRows
private theorem box19941_19_gram65_run0_eq : (box19941_19_gram63_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4)) = box19941_19_gram65_run0 := by decide +kernel

private theorem box19941_19_gram65_run : box19941_19_gram63_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4) = box19941_19_gram65_run0 :=
  box19941_19_gram65_run0_eq

def box19941_19_gram65 : Tree 12 := .close 2 0xb1a7a1b4
private theorem box19941_19_gram65_checked : box19941_19_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram63_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram65_run (by decide +kernel)

def box19941_19_gram63 : Tree 12 := .split 9 0x612060b48173605250b140b187b381b3b073 4 11 (58290243255844) box19941_19_gram64 box19941_19_gram65
private theorem box19941_19_gram63_checked : box19941_19_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram61_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram63_run box19941_19_gram63_left_eq box19941_19_gram63_right_eq box19941_19_gram64_checked box19941_19_gram65_checked

def box19941_19_gram61 : Tree 12 := .split 7 0x74ba65b2b652b671b251b731b031 3 11 (-150100704149381) box19941_19_gram62 box19941_19_gram63
private theorem box19941_19_gram61_checked : box19941_19_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram60_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram61_run box19941_19_gram61_left_eq box19941_19_gram61_right_eq box19941_19_gram62_checked box19941_19_gram63_checked

private def box19941_19_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram60_right.bind (run row19941Orientation.signs 32 0x809480739062605292719761726184b061b460b49174976487b3653264b150b140b1b67163206120b6a761b460b49184a67481b38173b07321536052b3417031502184b064b02130321074ba71bab0732153b652605274b153b143b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_19_gram66_run0 : Option (Grid 12) := box19941_19_gram66_run0Rows.map Grid.ofRows
private theorem box19941_19_gram66_run0_eq : (box19941_19_gram60_right.bind (run row19941Orientation.signs 32 0x809480739062605292719761726184b061b460b49174976487b3653264b150b140b1b67163206120b6a761b460b49184a67481b38173b07321536052b3417031502184b064b02130321074ba71bab0732153b652605274b153b143b150b140b1b671b251b731b031)) = box19941_19_gram66_run0 := by decide +kernel

private def box19941_19_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram66_run0.bind (run row19941Orientation.signs 20 0x809480739062605292719761726184b061b460b49174976487b3653264b150b140b1b67163206120))).map Grid.toRows)
private def box19941_19_gram66_run32 : Option (Grid 12) := box19941_19_gram66_run32Rows.map Grid.ofRows
private theorem box19941_19_gram66_run32_eq : (box19941_19_gram66_run0.bind (run row19941Orientation.signs 20 0x809480739062605292719761726184b061b460b49174976487b3653264b150b140b1b67163206120)) = box19941_19_gram66_run32 := by decide +kernel

private theorem box19941_19_gram66_run : box19941_19_gram60_right.bind (run row19941Orientation.signs 52 0x809480739062605292719761726184b061b460b49174976487b3653264b150b140b1b67163206120b6a761b460b49184a67481b38173b07321536052b3417031502184b064b02130321074ba71bab0732153b652605274b153b143b150b140b1b671b251b731b031) = box19941_19_gram66_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x809480739062605292719761726184b061b460b49174976487b3653264b150b140b1b67163206120b6a761b460b49184a67481b38173b07321536052b3417031502184b064b02130321074ba71bab0732153b652605274b153b143b150b140b1b671b251b731b031 box19941_19_gram66_run0_eq (box19941_19_gram66_run32_eq)

def box19941_19_gram66 : Tree 12 := .close 52 0x809480739062605292719761726184b061b460b49174976487b3653264b150b140b1b67163206120b6a761b460b49184a67481b38173b07321536052b3417031502184b064b02130321074ba71bab0732153b652605274b153b143b150b140b1b671b251b731b031
private theorem box19941_19_gram66_checked : box19941_19_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram60_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram66_run (by decide +kernel)

def box19941_19_gram60 : Tree 12 := .split 4 0xb073703171baa1b4 1 11 (58290243255844) box19941_19_gram61 box19941_19_gram66
private theorem box19941_19_gram60_checked : box19941_19_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram46_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram60_run box19941_19_gram60_left_eq box19941_19_gram60_right_eq box19941_19_gram61_checked box19941_19_gram66_checked

def box19941_19_gram46 : Tree 12 := .split 5 0x708193b887b381b3b731 4 11 (46813935644152) box19941_19_gram47 box19941_19_gram60
theorem box19941_19_gram46_checked : box19941_19_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram45_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram46_run box19941_19_gram46_left_eq box19941_19_gram46_right_eq box19941_19_gram47_checked box19941_19_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
