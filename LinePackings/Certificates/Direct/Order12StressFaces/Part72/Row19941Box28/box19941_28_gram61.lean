module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

/-! # Gram checks for row 19941 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_28_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram60_left.bind (run row19941Orientation.signs 5 0xb65254b1b251b051b731))).map Grid.toRows)
private def box19941_28_gram61_run0 : Option (Grid 12) := box19941_28_gram61_run0Rows.map Grid.ofRows
private theorem box19941_28_gram61_run0_eq : (box19941_28_gram60_left.bind (run row19941Orientation.signs 5 0xb65254b1b251b051b731)) = box19941_28_gram61_run0 := by decide +kernel

private theorem box19941_28_gram61_run : box19941_28_gram60_left.bind (run row19941Orientation.signs 5 0xb65254b1b251b051b731) = box19941_28_gram61_run0 :=
  box19941_28_gram61_run0_eq

private def box19941_28_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram61_run0 0 0 3 11 (-130234429369521) false).map Grid.toRows)
private def box19941_28_gram61_left : Option (Grid 12) := box19941_28_gram61_leftRows.map Grid.ofRows
private theorem box19941_28_gram61_left_eq : splitChild? row19941Orientation.signs box19941_28_gram61_run0 0 0 3 11 (-130234429369521) false = box19941_28_gram61_left := by decide +kernel

private def box19941_28_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram61_run0 0 0 3 11 (-130234429369521) true).map Grid.toRows)
private def box19941_28_gram61_right : Option (Grid 12) := box19941_28_gram61_rightRows.map Grid.ofRows
private theorem box19941_28_gram61_right_eq : splitChild? row19941Orientation.signs box19941_28_gram61_run0 0 0 3 11 (-130234429369521) true = box19941_28_gram61_right := by decide +kernel

private def box19941_28_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram61_left.bind (run row19941Orientation.signs 12 0x65b2605250b1b67171838173b073708187b381b3b731b031))).map Grid.toRows)
private def box19941_28_gram62_run0 : Option (Grid 12) := box19941_28_gram62_run0Rows.map Grid.ofRows
private theorem box19941_28_gram62_run0_eq : (box19941_28_gram61_left.bind (run row19941Orientation.signs 12 0x65b2605250b1b67171838173b073708187b381b3b731b031)) = box19941_28_gram62_run0 := by decide +kernel

private theorem box19941_28_gram62_run : box19941_28_gram61_left.bind (run row19941Orientation.signs 12 0x65b2605250b1b67171838173b073708187b381b3b731b031) = box19941_28_gram62_run0 :=
  box19941_28_gram62_run0_eq

private def box19941_28_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram62_run0 0 0 4 11 (40051258604355) false).map Grid.toRows)
private def box19941_28_gram62_left : Option (Grid 12) := box19941_28_gram62_leftRows.map Grid.ofRows
private theorem box19941_28_gram62_left_eq : splitChild? row19941Orientation.signs box19941_28_gram62_run0 0 0 4 11 (40051258604355) false = box19941_28_gram62_left := by decide +kernel

private def box19941_28_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram62_run0 0 0 4 11 (40051258604355) true).map Grid.toRows)
private def box19941_28_gram62_right : Option (Grid 12) := box19941_28_gram62_rightRows.map Grid.ofRows
private theorem box19941_28_gram62_right_eq : splitChild? row19941Orientation.signs box19941_28_gram62_run0 0 0 4 11 (40051258604355) true = box19941_28_gram62_right := by decide +kernel

private def box19941_28_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram62_left.bind (run row19941Orientation.signs 2 0xa051a1b4))).map Grid.toRows)
private def box19941_28_gram63_run0 : Option (Grid 12) := box19941_28_gram63_run0Rows.map Grid.ofRows
private theorem box19941_28_gram63_run0_eq : (box19941_28_gram62_left.bind (run row19941Orientation.signs 2 0xa051a1b4)) = box19941_28_gram63_run0 := by decide +kernel

private theorem box19941_28_gram63_run : box19941_28_gram62_left.bind (run row19941Orientation.signs 2 0xa051a1b4) = box19941_28_gram63_run0 :=
  box19941_28_gram63_run0_eq

private def box19941_28_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram63_run0 0 0 1 11 (56960603122823) false).map Grid.toRows)
private def box19941_28_gram63_left : Option (Grid 12) := box19941_28_gram63_leftRows.map Grid.ofRows
private theorem box19941_28_gram63_left_eq : splitChild? row19941Orientation.signs box19941_28_gram63_run0 0 0 1 11 (56960603122823) false = box19941_28_gram63_left := by decide +kernel

private def box19941_28_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram63_run0 0 0 1 11 (56960603122823) true).map Grid.toRows)
private def box19941_28_gram63_right : Option (Grid 12) := box19941_28_gram63_rightRows.map Grid.ofRows
private theorem box19941_28_gram63_right_eq : splitChild? row19941Orientation.signs box19941_28_gram63_run0 0 0 1 11 (56960603122823) true = box19941_28_gram63_right := by decide +kernel

private def box19941_28_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram63_left.bind (run row19941Orientation.signs 11 0x43ba60b4b073b652605270b150b140b1b671b251b731))).map Grid.toRows)
private def box19941_28_gram64_run0 : Option (Grid 12) := box19941_28_gram64_run0Rows.map Grid.ofRows
private theorem box19941_28_gram64_run0_eq : (box19941_28_gram63_left.bind (run row19941Orientation.signs 11 0x43ba60b4b073b652605270b150b140b1b671b251b731)) = box19941_28_gram64_run0 := by decide +kernel

private theorem box19941_28_gram64_run : box19941_28_gram63_left.bind (run row19941Orientation.signs 11 0x43ba60b4b073b652605270b150b140b1b671b251b731) = box19941_28_gram64_run0 :=
  box19941_28_gram64_run0_eq

private def box19941_28_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram64_run0 0 0 3 11 (-135870877542344) false).map Grid.toRows)
private def box19941_28_gram64_left : Option (Grid 12) := box19941_28_gram64_leftRows.map Grid.ofRows
private theorem box19941_28_gram64_left_eq : splitChild? row19941Orientation.signs box19941_28_gram64_run0 0 0 3 11 (-135870877542344) false = box19941_28_gram64_left := by decide +kernel

private def box19941_28_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram64_run0 0 0 3 11 (-135870877542344) true).map Grid.toRows)
private def box19941_28_gram64_right : Option (Grid 12) := box19941_28_gram64_rightRows.map Grid.ofRows
private theorem box19941_28_gram64_right_eq : splitChild? row19941Orientation.signs box19941_28_gram64_run0 0 0 3 11 (-135870877542344) true = box19941_28_gram64_right := by decide +kernel

private def box19941_28_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram64_left.bind (run row19941Orientation.signs 32 0x8496869486b084b064b0b680869480a3b6526052653263b1a0b150b140b1b251b03184b064b021303210a8b3a0b3b0732153a3b153b1a0b170b1b671b731b031))).map Grid.toRows)
private def box19941_28_gram65_run0 : Option (Grid 12) := box19941_28_gram65_run0Rows.map Grid.ofRows
private theorem box19941_28_gram65_run0_eq : (box19941_28_gram64_left.bind (run row19941Orientation.signs 32 0x8496869486b084b064b0b680869480a3b6526052653263b1a0b150b140b1b251b03184b064b021303210a8b3a0b3b0732153a3b153b1a0b170b1b671b731b031)) = box19941_28_gram65_run0 := by decide +kernel

private theorem box19941_28_gram65_run : box19941_28_gram64_left.bind (run row19941Orientation.signs 32 0x8496869486b084b064b0b680869480a3b6526052653263b1a0b150b140b1b251b03184b064b021303210a8b3a0b3b0732153a3b153b1a0b170b1b671b731b031) = box19941_28_gram65_run0 :=
  box19941_28_gram65_run0_eq

def box19941_28_gram65 : Tree 12 := .close 32 0x8496869486b084b064b0b680869480a3b6526052653263b1a0b150b140b1b251b03184b064b021303210a8b3a0b3b0732153a3b153b1a0b170b1b671b731b031
private theorem box19941_28_gram65_checked : box19941_28_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram64_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram65_run (by decide +kernel)

private def box19941_28_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram64_right.bind (run row19941Orientation.signs 29 0x609490649062605265329081635190419231803164b061b0b68060b486949384918484b381b380b36052653263b143b150b140b1b03164b06120))).map Grid.toRows)
private def box19941_28_gram66_run0 : Option (Grid 12) := box19941_28_gram66_run0Rows.map Grid.ofRows
private theorem box19941_28_gram66_run0_eq : (box19941_28_gram64_right.bind (run row19941Orientation.signs 29 0x609490649062605265329081635190419231803164b061b0b68060b486949384918484b381b380b36052653263b143b150b140b1b03164b06120)) = box19941_28_gram66_run0 := by decide +kernel

private theorem box19941_28_gram66_run : box19941_28_gram64_right.bind (run row19941Orientation.signs 29 0x609490649062605265329081635190419231803164b061b0b68060b486949384918484b381b380b36052653263b143b150b140b1b03164b06120) = box19941_28_gram66_run0 :=
  box19941_28_gram66_run0_eq

def box19941_28_gram66 : Tree 12 := .close 29 0x609490649062605265329081635190419231803164b061b0b68060b486949384918484b381b380b36052653263b143b150b140b1b03164b06120
private theorem box19941_28_gram66_checked : box19941_28_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram64_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram66_run (by decide +kernel)

def box19941_28_gram64 : Tree 12 := .split 11 0x43ba60b4b073b652605270b150b140b1b671b251b731 3 11 (-135870877542344) box19941_28_gram65 box19941_28_gram66
private theorem box19941_28_gram64_checked : box19941_28_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram63_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram64_run box19941_28_gram64_left_eq box19941_28_gram64_right_eq box19941_28_gram65_checked box19941_28_gram66_checked

private def box19941_28_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram63_right.bind (run row19941Orientation.signs 32 0x61b460b42153b65264b1b671b25121306120321021532130321061b460b421532130321021303210215353412130321043ba718321536052653250b140b1b671a341534164b0213063206120321043baa5b4a1b4a8b381b3b073215354b1a3b153b143b170b1b731b031))).map Grid.toRows)
private def box19941_28_gram67_run0 : Option (Grid 12) := box19941_28_gram67_run0Rows.map Grid.ofRows
private theorem box19941_28_gram67_run0_eq : (box19941_28_gram63_right.bind (run row19941Orientation.signs 32 0x61b460b42153b65264b1b671b25121306120321021532130321061b460b421532130321021303210215353412130321043ba718321536052653250b140b1b671a341534164b0213063206120321043baa5b4a1b4a8b381b3b073215354b1a3b153b143b170b1b731b031)) = box19941_28_gram67_run0 := by decide +kernel

private def box19941_28_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram67_run0.bind (run row19941Orientation.signs 21 0x61b460b42153b65264b1b671b25121306120321021532130321061b460b4215321303210213032102153))).map Grid.toRows)
private def box19941_28_gram67_run32 : Option (Grid 12) := box19941_28_gram67_run32Rows.map Grid.ofRows
private theorem box19941_28_gram67_run32_eq : (box19941_28_gram67_run0.bind (run row19941Orientation.signs 21 0x61b460b42153b65264b1b671b25121306120321021532130321061b460b4215321303210213032102153)) = box19941_28_gram67_run32 := by decide +kernel

private theorem box19941_28_gram67_run : box19941_28_gram63_right.bind (run row19941Orientation.signs 53 0x61b460b42153b65264b1b671b25121306120321021532130321061b460b421532130321021303210215353412130321043ba718321536052653250b140b1b671a341534164b0213063206120321043baa5b4a1b4a8b381b3b073215354b1a3b153b143b170b1b731b031) = box19941_28_gram67_run32 :=
  run_from_eq row19941Orientation.signs 32 21 0x61b460b42153b65264b1b671b25121306120321021532130321061b460b421532130321021303210215353412130321043ba718321536052653250b140b1b671a341534164b0213063206120321043baa5b4a1b4a8b381b3b073215354b1a3b153b143b170b1b731b031 box19941_28_gram67_run0_eq (box19941_28_gram67_run32_eq)

private def box19941_28_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram67_run32 0 0 3 11 (-135870877542344) false).map Grid.toRows)
private def box19941_28_gram67_left : Option (Grid 12) := box19941_28_gram67_leftRows.map Grid.ofRows
private theorem box19941_28_gram67_left_eq : splitChild? row19941Orientation.signs box19941_28_gram67_run32 0 0 3 11 (-135870877542344) false = box19941_28_gram67_left := by decide +kernel

private def box19941_28_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram67_run32 0 0 3 11 (-135870877542344) true).map Grid.toRows)
private def box19941_28_gram67_right : Option (Grid 12) := box19941_28_gram67_rightRows.map Grid.ofRows
private theorem box19941_28_gram67_right_eq : splitChild? row19941Orientation.signs box19941_28_gram67_run32 0 0 3 11 (-135870877542344) true = box19941_28_gram67_right := by decide +kernel

private def box19941_28_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram67_left.bind (run row19941Orientation.signs 32 0x5362536161203210637561b460b421535362b6526052653264b163b150b1b671b2515341403121306120321075ba43ba61b460b4b0732153b65264b1a3b153b143b1b671b251b731213061203210))).map Grid.toRows)
private def box19941_28_gram68_run0 : Option (Grid 12) := box19941_28_gram68_run0Rows.map Grid.ofRows
private theorem box19941_28_gram68_run0_eq : (box19941_28_gram67_left.bind (run row19941Orientation.signs 32 0x5362536161203210637561b460b421535362b6526052653264b163b150b1b671b2515341403121306120321075ba43ba61b460b4b0732153b65264b1a3b153b143b1b671b251b731213061203210)) = box19941_28_gram68_run0 := by decide +kernel

private def box19941_28_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram68_run0.bind (run row19941Orientation.signs 7 0x5362536161203210637561b460b4))).map Grid.toRows)
private def box19941_28_gram68_run32 : Option (Grid 12) := box19941_28_gram68_run32Rows.map Grid.ofRows
private theorem box19941_28_gram68_run32_eq : (box19941_28_gram68_run0.bind (run row19941Orientation.signs 7 0x5362536161203210637561b460b4)) = box19941_28_gram68_run32 := by decide +kernel

private theorem box19941_28_gram68_run : box19941_28_gram67_left.bind (run row19941Orientation.signs 39 0x5362536161203210637561b460b421535362b6526052653264b163b150b1b671b2515341403121306120321075ba43ba61b460b4b0732153b65264b1a3b153b143b1b671b251b731213061203210) = box19941_28_gram68_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x5362536161203210637561b460b421535362b6526052653264b163b150b1b671b2515341403121306120321075ba43ba61b460b4b0732153b65264b1a3b153b143b1b671b251b731213061203210 box19941_28_gram68_run0_eq (box19941_28_gram68_run32_eq)

def box19941_28_gram68 : Tree 12 := .close 39 0x5362536161203210637561b460b421535362b6526052653264b163b150b1b671b2515341403121306120321075ba43ba61b460b4b0732153b65264b1a3b153b143b1b671b251b731213061203210
private theorem box19941_28_gram68_checked : box19941_28_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram67_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram68_run (by decide +kernel)

private def box19941_28_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram67_right.bind (run row19941Orientation.signs 32 0x90649062605265b1923164b061b0b640b630938491849084b05480a35062605265326351904184b064b061b060b49184a8b384b380a3a043605243b1a0b150b140b1b031))).map Grid.toRows)
private def box19941_28_gram69_run0 : Option (Grid 12) := box19941_28_gram69_run0Rows.map Grid.ofRows
private theorem box19941_28_gram69_run0_eq : (box19941_28_gram67_right.bind (run row19941Orientation.signs 32 0x90649062605265b1923164b061b0b640b630938491849084b05480a35062605265326351904184b064b061b060b49184a8b384b380a3a043605243b1a0b150b140b1b031)) = box19941_28_gram69_run0 := by decide +kernel

private def box19941_28_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram69_run0.bind (run row19941Orientation.signs 2 0x90649062))).map Grid.toRows)
private def box19941_28_gram69_run32 : Option (Grid 12) := box19941_28_gram69_run32Rows.map Grid.ofRows
private theorem box19941_28_gram69_run32_eq : (box19941_28_gram69_run0.bind (run row19941Orientation.signs 2 0x90649062)) = box19941_28_gram69_run32 := by decide +kernel

private theorem box19941_28_gram69_run : box19941_28_gram67_right.bind (run row19941Orientation.signs 34 0x90649062605265b1923164b061b0b640b630938491849084b05480a35062605265326351904184b064b061b060b49184a8b384b380a3a043605243b1a0b150b140b1b031) = box19941_28_gram69_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x90649062605265b1923164b061b0b640b630938491849084b05480a35062605265326351904184b064b061b060b49184a8b384b380a3a043605243b1a0b150b140b1b031 box19941_28_gram69_run0_eq (box19941_28_gram69_run32_eq)

def box19941_28_gram69 : Tree 12 := .close 34 0x90649062605265b1923164b061b0b640b630938491849084b05480a35062605265326351904184b064b061b060b49184a8b384b380a3a043605243b1a0b150b140b1b031
private theorem box19941_28_gram69_checked : box19941_28_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram67_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram69_run (by decide +kernel)

def box19941_28_gram67 : Tree 12 := .split 53 0x61b460b42153b65264b1b671b25121306120321021532130321061b460b421532130321021303210215353412130321043ba718321536052653250b140b1b671a341534164b0213063206120321043baa5b4a1b4a8b381b3b073215354b1a3b153b143b170b1b731b031 3 11 (-135870877542344) box19941_28_gram68 box19941_28_gram69
private theorem box19941_28_gram67_checked : box19941_28_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram63_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram67_run box19941_28_gram67_left_eq box19941_28_gram67_right_eq box19941_28_gram68_checked box19941_28_gram69_checked

def box19941_28_gram63 : Tree 12 := .split 2 0xa051a1b4 1 11 (56960603122823) box19941_28_gram64 box19941_28_gram67
private theorem box19941_28_gram63_checked : box19941_28_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram62_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram63_run box19941_28_gram63_left_eq box19941_28_gram63_right_eq box19941_28_gram64_checked box19941_28_gram67_checked

private def box19941_28_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram62_right.bind (run row19941Orientation.signs 2 0xa051a1b4))).map Grid.toRows)
private def box19941_28_gram70_run0 : Option (Grid 12) := box19941_28_gram70_run0Rows.map Grid.ofRows
private theorem box19941_28_gram70_run0_eq : (box19941_28_gram62_right.bind (run row19941Orientation.signs 2 0xa051a1b4)) = box19941_28_gram70_run0 := by decide +kernel

private theorem box19941_28_gram70_run : box19941_28_gram62_right.bind (run row19941Orientation.signs 2 0xa051a1b4) = box19941_28_gram70_run0 :=
  box19941_28_gram70_run0_eq

private def box19941_28_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram70_run0 0 0 4 11 (45687706777178) false).map Grid.toRows)
private def box19941_28_gram70_left : Option (Grid 12) := box19941_28_gram70_leftRows.map Grid.ofRows
private theorem box19941_28_gram70_left_eq : splitChild? row19941Orientation.signs box19941_28_gram70_run0 0 0 4 11 (45687706777178) false = box19941_28_gram70_left := by decide +kernel

private def box19941_28_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram70_run0 0 0 4 11 (45687706777178) true).map Grid.toRows)
private def box19941_28_gram70_right : Option (Grid 12) := box19941_28_gram70_rightRows.map Grid.ofRows
private theorem box19941_28_gram70_right_eq : splitChild? row19941Orientation.signs box19941_28_gram70_run0 0 0 4 11 (45687706777178) true = box19941_28_gram70_right := by decide +kernel

private def box19941_28_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram70_left.bind (run row19941Orientation.signs 5 0x6120a9b4a1b460b440b1))).map Grid.toRows)
private def box19941_28_gram71_run0 : Option (Grid 12) := box19941_28_gram71_run0Rows.map Grid.ofRows
private theorem box19941_28_gram71_run0_eq : (box19941_28_gram70_left.bind (run row19941Orientation.signs 5 0x6120a9b4a1b460b440b1)) = box19941_28_gram71_run0 := by decide +kernel

private theorem box19941_28_gram71_run : box19941_28_gram70_left.bind (run row19941Orientation.signs 5 0x6120a9b4a1b460b440b1) = box19941_28_gram71_run0 :=
  box19941_28_gram71_run0_eq

private def box19941_28_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram71_run0 0 0 1 11 (56960603122823) false).map Grid.toRows)
private def box19941_28_gram71_left : Option (Grid 12) := box19941_28_gram71_leftRows.map Grid.ofRows
private theorem box19941_28_gram71_left_eq : splitChild? row19941Orientation.signs box19941_28_gram71_run0 0 0 1 11 (56960603122823) false = box19941_28_gram71_left := by decide +kernel

private def box19941_28_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram71_run0 0 0 1 11 (56960603122823) true).map Grid.toRows)
private def box19941_28_gram71_right : Option (Grid 12) := box19941_28_gram71_rightRows.map Grid.ofRows
private theorem box19941_28_gram71_right_eq : splitChild? row19941Orientation.signs box19941_28_gram71_run0 0 0 1 11 (56960603122823) true = box19941_28_gram71_right := by decide +kernel

private def box19941_28_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram71_left.bind (run row19941Orientation.signs 30 0x61b4b671612060b46052653264b163b150b140b1b67184b06120a2b5a5b4a1b460b4a8b3b073b652605254b1a3b170b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_28_gram72_run0 : Option (Grid 12) := box19941_28_gram72_run0Rows.map Grid.ofRows
private theorem box19941_28_gram72_run0_eq : (box19941_28_gram71_left.bind (run row19941Orientation.signs 30 0x61b4b671612060b46052653264b163b150b140b1b67184b06120a2b5a5b4a1b460b4a8b3b073b652605254b1a3b170b150b140b1b671b251b731b031)) = box19941_28_gram72_run0 := by decide +kernel

private theorem box19941_28_gram72_run : box19941_28_gram71_left.bind (run row19941Orientation.signs 30 0x61b4b671612060b46052653264b163b150b140b1b67184b06120a2b5a5b4a1b460b4a8b3b073b652605254b1a3b170b150b140b1b671b251b731b031) = box19941_28_gram72_run0 :=
  box19941_28_gram72_run0_eq

private def box19941_28_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram72_run0 0 0 3 11 (-135870877542344) false).map Grid.toRows)
private def box19941_28_gram72_left : Option (Grid 12) := box19941_28_gram72_leftRows.map Grid.ofRows
private theorem box19941_28_gram72_left_eq : splitChild? row19941Orientation.signs box19941_28_gram72_run0 0 0 3 11 (-135870877542344) false = box19941_28_gram72_left := by decide +kernel

private def box19941_28_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram72_run0 0 0 3 11 (-135870877542344) true).map Grid.toRows)
private def box19941_28_gram72_right : Option (Grid 12) := box19941_28_gram72_rightRows.map Grid.ofRows
private theorem box19941_28_gram72_right_eq : splitChild? row19941Orientation.signs box19941_28_gram72_run0 0 0 3 11 (-135870877542344) true = box19941_28_gram72_right := by decide +kernel

private def box19941_28_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram72_left.bind (run row19941Orientation.signs 32 0x908480a3906292b1b25184b0b980b94021303210b265a0b460b4918480a381732153536290626052653263b1a0b150b140b192a1b6719041b03184b021306120321060b49184a8b387b381b380a3b073a2532153a3b153b1a0b1b671b731b031))).map Grid.toRows)
private def box19941_28_gram73_run0 : Option (Grid 12) := box19941_28_gram73_run0Rows.map Grid.ofRows
private theorem box19941_28_gram73_run0_eq : (box19941_28_gram72_left.bind (run row19941Orientation.signs 32 0x908480a3906292b1b25184b0b980b94021303210b265a0b460b4918480a381732153536290626052653263b1a0b150b140b192a1b6719041b03184b021306120321060b49184a8b387b381b380a3b073a2532153a3b153b1a0b1b671b731b031)) = box19941_28_gram73_run0 := by decide +kernel

private def box19941_28_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram73_run0.bind (run row19941Orientation.signs 16 0x908480a3906292b1b25184b0b980b94021303210b265a0b460b4918480a38173))).map Grid.toRows)
private def box19941_28_gram73_run32 : Option (Grid 12) := box19941_28_gram73_run32Rows.map Grid.ofRows
private theorem box19941_28_gram73_run32_eq : (box19941_28_gram73_run0.bind (run row19941Orientation.signs 16 0x908480a3906292b1b25184b0b980b94021303210b265a0b460b4918480a38173)) = box19941_28_gram73_run32 := by decide +kernel

private theorem box19941_28_gram73_run : box19941_28_gram72_left.bind (run row19941Orientation.signs 48 0x908480a3906292b1b25184b0b980b94021303210b265a0b460b4918480a381732153536290626052653263b1a0b150b140b192a1b6719041b03184b021306120321060b49184a8b387b381b380a3b073a2532153a3b153b1a0b1b671b731b031) = box19941_28_gram73_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x908480a3906292b1b25184b0b980b94021303210b265a0b460b4918480a381732153536290626052653263b1a0b150b140b192a1b6719041b03184b021306120321060b49184a8b387b381b380a3b073a2532153a3b153b1a0b1b671b731b031 box19941_28_gram73_run0_eq (box19941_28_gram73_run32_eq)

def box19941_28_gram73 : Tree 12 := .close 48 0x908480a3906292b1b25184b0b980b94021303210b265a0b460b4918480a381732153536290626052653263b1a0b150b140b192a1b6719041b03184b021306120321060b49184a8b387b381b380a3b073a2532153a3b153b1a0b1b671b731b031
private theorem box19941_28_gram73_checked : box19941_28_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram72_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram73_run (by decide +kernel)

private def box19941_28_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram72_right.bind (run row19941Orientation.signs 15 0x605265406520642042b5b26560b450626052653263b160b150b140b1b031))).map Grid.toRows)
private def box19941_28_gram74_run0 : Option (Grid 12) := box19941_28_gram74_run0Rows.map Grid.ofRows
private theorem box19941_28_gram74_run0_eq : (box19941_28_gram72_right.bind (run row19941Orientation.signs 15 0x605265406520642042b5b26560b450626052653263b160b150b140b1b031)) = box19941_28_gram74_run0 := by decide +kernel

private theorem box19941_28_gram74_run : box19941_28_gram72_right.bind (run row19941Orientation.signs 15 0x605265406520642042b5b26560b450626052653263b160b150b140b1b031) = box19941_28_gram74_run0 :=
  box19941_28_gram74_run0_eq

def box19941_28_gram74 : Tree 12 := .close 15 0x605265406520642042b5b26560b450626052653263b160b150b140b1b031
private theorem box19941_28_gram74_checked : box19941_28_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram72_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram74_run (by decide +kernel)

def box19941_28_gram72 : Tree 12 := .split 30 0x61b4b671612060b46052653264b163b150b140b1b67184b06120a2b5a5b4a1b460b4a8b3b073b652605254b1a3b170b150b140b1b671b251b731b031 3 11 (-135870877542344) box19941_28_gram73 box19941_28_gram74
private theorem box19941_28_gram72_checked : box19941_28_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram71_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram72_run box19941_28_gram72_left_eq box19941_28_gram72_right_eq box19941_28_gram73_checked box19941_28_gram74_checked

private def box19941_28_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram71_right.bind (run row19941Orientation.signs 32 0x8094906292b1b251b980b94021303210b26560b49062653263b192b1b251b980b680b940b26560b48694918421539062b652653264b163b192a184b0b680213061203210a2b5b26561b460b486949184908480a364b1b671b251a0515341904184b021306120321061b4a0b460b49184a8b380a371832153b6526052653264b1a3b163b150b140b143a1b671b251a051534184b021306120321043baa5b4a1b4a0b460b4a8b381b3b073215354b1a3b153b1a0b170b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_28_gram75_run0 : Option (Grid 12) := box19941_28_gram75_run0Rows.map Grid.ofRows
private theorem box19941_28_gram75_run0_eq : (box19941_28_gram71_right.bind (run row19941Orientation.signs 32 0x8094906292b1b251b980b94021303210b26560b49062653263b192b1b251b980b680b940b26560b48694918421539062b652653264b163b192a184b0b680213061203210a2b5b26561b460b486949184908480a364b1b671b251a0515341904184b021306120321061b4a0b460b49184a8b380a371832153b6526052653264b1a3b163b150b140b143a1b671b251a051534184b021306120321043baa5b4a1b4a0b460b4a8b381b3b073215354b1a3b153b1a0b170b150b140b1b671b731b031)) = box19941_28_gram75_run0 := by decide +kernel

private def box19941_28_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram75_run0.bind (run row19941Orientation.signs 32 0x8094906292b1b251b980b94021303210b26560b49062653263b192b1b251b980b680b940b26560b48694918421539062b652653264b163b192a184b0b680213061203210a2b5b26561b460b486949184908480a364b1b671b251a0515341904184b021306120321061b4a0b460b49184a8b380a371832153b6526052653264b1))).map Grid.toRows)
private def box19941_28_gram75_run32 : Option (Grid 12) := box19941_28_gram75_run32Rows.map Grid.ofRows
private theorem box19941_28_gram75_run32_eq : (box19941_28_gram75_run0.bind (run row19941Orientation.signs 32 0x8094906292b1b251b980b94021303210b26560b49062653263b192b1b251b980b680b940b26560b48694918421539062b652653264b163b192a184b0b680213061203210a2b5b26561b460b486949184908480a364b1b671b251a0515341904184b021306120321061b4a0b460b49184a8b380a371832153b6526052653264b1)) = box19941_28_gram75_run32 := by decide +kernel

private def box19941_28_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram75_run32.bind (run row19941Orientation.signs 32 0x8094906292b1b251b980b94021303210b26560b49062653263b192b1b251b980b680b940b26560b48694918421539062b652653264b163b192a184b0b6802130))).map Grid.toRows)
private def box19941_28_gram75_run64 : Option (Grid 12) := box19941_28_gram75_run64Rows.map Grid.ofRows
private theorem box19941_28_gram75_run64_eq : (box19941_28_gram75_run32.bind (run row19941Orientation.signs 32 0x8094906292b1b251b980b94021303210b26560b49062653263b192b1b251b980b680b940b26560b48694918421539062b652653264b163b192a184b0b6802130)) = box19941_28_gram75_run64 := by decide +kernel

private theorem box19941_28_gram75_run : box19941_28_gram71_right.bind (run row19941Orientation.signs 96 0x8094906292b1b251b980b94021303210b26560b49062653263b192b1b251b980b680b940b26560b48694918421539062b652653264b163b192a184b0b680213061203210a2b5b26561b460b486949184908480a364b1b671b251a0515341904184b021306120321061b4a0b460b49184a8b380a371832153b6526052653264b1a3b163b150b140b143a1b671b251a051534184b021306120321043baa5b4a1b4a0b460b4a8b381b3b073215354b1a3b153b1a0b170b150b140b1b671b731b031) = box19941_28_gram75_run64 :=
  run_from_eq row19941Orientation.signs 32 64 0x8094906292b1b251b980b94021303210b26560b49062653263b192b1b251b980b680b940b26560b48694918421539062b652653264b163b192a184b0b680213061203210a2b5b26561b460b486949184908480a364b1b671b251a0515341904184b021306120321061b4a0b460b49184a8b380a371832153b6526052653264b1a3b163b150b140b143a1b671b251a051534184b021306120321043baa5b4a1b4a0b460b4a8b381b3b073215354b1a3b153b1a0b170b150b140b1b671b731b031 box19941_28_gram75_run0_eq (run_from_eq row19941Orientation.signs 32 32 0x8094906292b1b251b980b94021303210b26560b49062653263b192b1b251b980b680b940b26560b48694918421539062b652653264b163b192a184b0b680213061203210a2b5b26561b460b486949184908480a364b1b671b251a0515341904184b021306120321061b4a0b460b49184a8b380a371832153b6526052653264b1 box19941_28_gram75_run32_eq (box19941_28_gram75_run64_eq))

def box19941_28_gram75 : Tree 12 := .close 96 0x8094906292b1b251b980b94021303210b26560b49062653263b192b1b251b980b680b940b26560b48694918421539062b652653264b163b192a184b0b680213061203210a2b5b26561b460b486949184908480a364b1b671b251a0515341904184b021306120321061b4a0b460b49184a8b380a371832153b6526052653264b1a3b163b150b140b143a1b671b251a051534184b021306120321043baa5b4a1b4a0b460b4a8b381b3b073215354b1a3b153b1a0b170b150b140b1b671b731b031
private theorem box19941_28_gram75_checked : box19941_28_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram71_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram75_run (by decide +kernel)

def box19941_28_gram71 : Tree 12 := .split 5 0x6120a9b4a1b460b440b1 1 11 (56960603122823) box19941_28_gram72 box19941_28_gram75
private theorem box19941_28_gram71_checked : box19941_28_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram70_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram71_run box19941_28_gram71_left_eq box19941_28_gram71_right_eq box19941_28_gram72_checked box19941_28_gram75_checked

private def box19941_28_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram70_right.bind (run row19941Orientation.signs 5 0xb073708171baa9b4a1b4))).map Grid.toRows)
private def box19941_28_gram76_run0 : Option (Grid 12) := box19941_28_gram76_run0Rows.map Grid.ofRows
private theorem box19941_28_gram76_run0_eq : (box19941_28_gram70_right.bind (run row19941Orientation.signs 5 0xb073708171baa9b4a1b4)) = box19941_28_gram76_run0 := by decide +kernel

private theorem box19941_28_gram76_run : box19941_28_gram70_right.bind (run row19941Orientation.signs 5 0xb073708171baa9b4a1b4) = box19941_28_gram76_run0 :=
  box19941_28_gram76_run0_eq

private def box19941_28_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram76_run0 0 0 1 11 (56960603122823) false).map Grid.toRows)
private def box19941_28_gram76_left : Option (Grid 12) := box19941_28_gram76_leftRows.map Grid.ofRows
private theorem box19941_28_gram76_left_eq : splitChild? row19941Orientation.signs box19941_28_gram76_run0 0 0 1 11 (56960603122823) false = box19941_28_gram76_left := by decide +kernel

private def box19941_28_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram76_run0 0 0 1 11 (56960603122823) true).map Grid.toRows)
private def box19941_28_gram76_right : Option (Grid 12) := box19941_28_gram76_rightRows.map Grid.ofRows
private theorem box19941_28_gram76_right_eq : splitChild? row19941Orientation.signs box19941_28_gram76_run0 0 0 1 11 (56960603122823) true = box19941_28_gram76_right := by decide +kernel

private def box19941_28_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram76_left.bind (run row19941Orientation.signs 31 0x61b4b67164b0612060b4b671612060b4b671612060b46052653250b140b1b6716320612043ba71baa5b4a1b4b073b652605254b170b150b1b251b731b031))).map Grid.toRows)
private def box19941_28_gram77_run0 : Option (Grid 12) := box19941_28_gram77_run0Rows.map Grid.ofRows
private theorem box19941_28_gram77_run0_eq : (box19941_28_gram76_left.bind (run row19941Orientation.signs 31 0x61b4b67164b0612060b4b671612060b4b671612060b46052653250b140b1b6716320612043ba71baa5b4a1b4b073b652605254b170b150b1b251b731b031)) = box19941_28_gram77_run0 := by decide +kernel

private theorem box19941_28_gram77_run : box19941_28_gram76_left.bind (run row19941Orientation.signs 31 0x61b4b67164b0612060b4b671612060b4b671612060b46052653250b140b1b6716320612043ba71baa5b4a1b4b073b652605254b170b150b1b251b731b031) = box19941_28_gram77_run0 :=
  box19941_28_gram77_run0_eq

private def box19941_28_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram77_run0 0 0 3 11 (-135870877542344) false).map Grid.toRows)
private def box19941_28_gram77_left : Option (Grid 12) := box19941_28_gram77_leftRows.map Grid.ofRows
private theorem box19941_28_gram77_left_eq : splitChild? row19941Orientation.signs box19941_28_gram77_run0 0 0 3 11 (-135870877542344) false = box19941_28_gram77_left := by decide +kernel

private def box19941_28_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram77_run0 0 0 3 11 (-135870877542344) true).map Grid.toRows)
private def box19941_28_gram77_right : Option (Grid 12) := box19941_28_gram77_rightRows.map Grid.ofRows
private theorem box19941_28_gram77_right_eq : splitChild? row19941Orientation.signs box19941_28_gram77_run0 0 0 3 11 (-135870877542344) true = box19941_28_gram77_right := by decide +kernel

private def box19941_28_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram77_left.bind (run row19941Orientation.signs 32 0x809480a3906292a184b021303210a2b5b265a0b460b4918480a381732153605250b140b1b671b03184b0612071baa0b460b4a8b387b381b380b3b073a3b153b1a0b140b1b671b731b031))).map Grid.toRows)
private def box19941_28_gram78_run0 : Option (Grid 12) := box19941_28_gram78_run0Rows.map Grid.ofRows
private theorem box19941_28_gram78_run0_eq : (box19941_28_gram77_left.bind (run row19941Orientation.signs 32 0x809480a3906292a184b021303210a2b5b265a0b460b4918480a381732153605250b140b1b671b03184b0612071baa0b460b4a8b387b381b380b3b073a3b153b1a0b140b1b671b731b031)) = box19941_28_gram78_run0 := by decide +kernel

private def box19941_28_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram78_run0.bind (run row19941Orientation.signs 5 0x809480a3906292a184b0))).map Grid.toRows)
private def box19941_28_gram78_run32 : Option (Grid 12) := box19941_28_gram78_run32Rows.map Grid.ofRows
private theorem box19941_28_gram78_run32_eq : (box19941_28_gram78_run0.bind (run row19941Orientation.signs 5 0x809480a3906292a184b0)) = box19941_28_gram78_run32 := by decide +kernel

private theorem box19941_28_gram78_run : box19941_28_gram77_left.bind (run row19941Orientation.signs 37 0x809480a3906292a184b021303210a2b5b265a0b460b4918480a381732153605250b140b1b671b03184b0612071baa0b460b4a8b387b381b380b3b073a3b153b1a0b140b1b671b731b031) = box19941_28_gram78_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x809480a3906292a184b021303210a2b5b265a0b460b4918480a381732153605250b140b1b671b03184b0612071baa0b460b4a8b387b381b380b3b073a3b153b1a0b140b1b671b731b031 box19941_28_gram78_run0_eq (box19941_28_gram78_run32_eq)

def box19941_28_gram78 : Tree 12 := .close 37 0x809480a3906292a184b021303210a2b5b265a0b460b4918480a381732153605250b140b1b671b03184b0612071baa0b460b4a8b387b381b380b3b073a3b153b1a0b140b1b671b731b031
private theorem box19941_28_gram78_checked : box19941_28_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram77_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram78_run (by decide +kernel)

private def box19941_28_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram77_right.bind (run row19941Orientation.signs 30 0x10535362506253b160b1b651534161b063a0b68065403240632042b5b265a0b460b4869484b380b3506260526532a3b163b143b160b150b140b1b031))).map Grid.toRows)
private def box19941_28_gram79_run0 : Option (Grid 12) := box19941_28_gram79_run0Rows.map Grid.ofRows
private theorem box19941_28_gram79_run0_eq : (box19941_28_gram77_right.bind (run row19941Orientation.signs 30 0x10535362506253b160b1b651534161b063a0b68065403240632042b5b265a0b460b4869484b380b3506260526532a3b163b143b160b150b140b1b031)) = box19941_28_gram79_run0 := by decide +kernel

private theorem box19941_28_gram79_run : box19941_28_gram77_right.bind (run row19941Orientation.signs 30 0x10535362506253b160b1b651534161b063a0b68065403240632042b5b265a0b460b4869484b380b3506260526532a3b163b143b160b150b140b1b031) = box19941_28_gram79_run0 :=
  box19941_28_gram79_run0_eq

def box19941_28_gram79 : Tree 12 := .close 30 0x10535362506253b160b1b651534161b063a0b68065403240632042b5b265a0b460b4869484b380b3506260526532a3b163b143b160b150b140b1b031
private theorem box19941_28_gram79_checked : box19941_28_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram77_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram79_run (by decide +kernel)

def box19941_28_gram77 : Tree 12 := .split 31 0x61b4b67164b0612060b4b671612060b4b671612060b46052653250b140b1b6716320612043ba71baa5b4a1b4b073b652605254b170b150b1b251b731b031 3 11 (-135870877542344) box19941_28_gram78 box19941_28_gram79
private theorem box19941_28_gram77_checked : box19941_28_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram76_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram77_run box19941_28_gram77_left_eq box19941_28_gram77_right_eq box19941_28_gram78_checked box19941_28_gram79_checked

private def box19941_28_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram76_right.bind (run row19941Orientation.signs 32 0x31909130931093b891b491a49084906292318490b980b940a9402130321093b860b491a49062b6719231b980b94021306120321093b8a9b42153906292a0b940213032102153906292a060b491849084a253906292a1b67184b0a940213061203210a2b5b26560b49184908480a32153b671b251a051904184b0213061203210a0b460b49184a8b380a3215360526532a3b150b140b1b671a05184b0213063206120321071baa5b4a1b460b4a8b381b3b0732153605254b1a3b153b170b150b140b1b731b031))).map Grid.toRows)
private def box19941_28_gram80_run0 : Option (Grid 12) := box19941_28_gram80_run0Rows.map Grid.ofRows
private theorem box19941_28_gram80_run0_eq : (box19941_28_gram76_right.bind (run row19941Orientation.signs 32 0x31909130931093b891b491a49084906292318490b980b940a9402130321093b860b491a49062b6719231b980b94021306120321093b8a9b42153906292a0b940213032102153906292a060b491849084a253906292a1b67184b0a940213061203210a2b5b26560b49184908480a32153b671b251a051904184b0213061203210a0b460b49184a8b380a3215360526532a3b150b140b1b671a05184b0213063206120321071baa5b4a1b460b4a8b381b3b0732153605254b1a3b153b170b150b140b1b731b031)) = box19941_28_gram80_run0 := by decide +kernel

private def box19941_28_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram80_run0.bind (run row19941Orientation.signs 32 0x31909130931093b891b491a49084906292318490b980b940a9402130321093b860b491a49062b6719231b980b94021306120321093b8a9b42153906292a0b940213032102153906292a060b491849084a253906292a1b67184b0a940213061203210a2b5b26560b49184908480a32153b671b251a051904184b0213061203210a0b460b49184))).map Grid.toRows)
private def box19941_28_gram80_run32 : Option (Grid 12) := box19941_28_gram80_run32Rows.map Grid.ofRows
private theorem box19941_28_gram80_run32_eq : (box19941_28_gram80_run0.bind (run row19941Orientation.signs 32 0x31909130931093b891b491a49084906292318490b980b940a9402130321093b860b491a49062b6719231b980b94021306120321093b8a9b42153906292a0b940213032102153906292a060b491849084a253906292a1b67184b0a940213061203210a2b5b26560b49184908480a32153b671b251a051904184b0213061203210a0b460b49184)) = box19941_28_gram80_run32 := by decide +kernel

private def box19941_28_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram80_run32.bind (run row19941Orientation.signs 32 0x31909130931093b891b491a49084906292318490b980b940a9402130321093b860b491a49062b6719231b980b94021306120321093b8a9b42153906292a0b940213032102153))).map Grid.toRows)
private def box19941_28_gram80_run64 : Option (Grid 12) := box19941_28_gram80_run64Rows.map Grid.ofRows
private theorem box19941_28_gram80_run64_eq : (box19941_28_gram80_run32.bind (run row19941Orientation.signs 32 0x31909130931093b891b491a49084906292318490b980b940a9402130321093b860b491a49062b6719231b980b94021306120321093b8a9b42153906292a0b940213032102153)) = box19941_28_gram80_run64 := by decide +kernel

private def box19941_28_gram80_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram80_run64.bind (run row19941Orientation.signs 3 0x319091309310))).map Grid.toRows)
private def box19941_28_gram80_run96 : Option (Grid 12) := box19941_28_gram80_run96Rows.map Grid.ofRows
private theorem box19941_28_gram80_run96_eq : (box19941_28_gram80_run64.bind (run row19941Orientation.signs 3 0x319091309310)) = box19941_28_gram80_run96 := by decide +kernel

private theorem box19941_28_gram80_run : box19941_28_gram76_right.bind (run row19941Orientation.signs 99 0x31909130931093b891b491a49084906292318490b980b940a9402130321093b860b491a49062b6719231b980b94021306120321093b8a9b42153906292a0b940213032102153906292a060b491849084a253906292a1b67184b0a940213061203210a2b5b26560b49184908480a32153b671b251a051904184b0213061203210a0b460b49184a8b380a3215360526532a3b150b140b1b671a05184b0213063206120321071baa5b4a1b460b4a8b381b3b0732153605254b1a3b153b170b150b140b1b731b031) = box19941_28_gram80_run96 :=
  run_from_eq row19941Orientation.signs 32 67 0x31909130931093b891b491a49084906292318490b980b940a9402130321093b860b491a49062b6719231b980b94021306120321093b8a9b42153906292a0b940213032102153906292a060b491849084a253906292a1b67184b0a940213061203210a2b5b26560b49184908480a32153b671b251a051904184b0213061203210a0b460b49184a8b380a3215360526532a3b150b140b1b671a05184b0213063206120321071baa5b4a1b460b4a8b381b3b0732153605254b1a3b153b170b150b140b1b731b031 box19941_28_gram80_run0_eq (run_from_eq row19941Orientation.signs 32 35 0x31909130931093b891b491a49084906292318490b980b940a9402130321093b860b491a49062b6719231b980b94021306120321093b8a9b42153906292a0b940213032102153906292a060b491849084a253906292a1b67184b0a940213061203210a2b5b26560b49184908480a32153b671b251a051904184b0213061203210a0b460b49184 box19941_28_gram80_run32_eq (run_from_eq row19941Orientation.signs 32 3 0x31909130931093b891b491a49084906292318490b980b940a9402130321093b860b491a49062b6719231b980b94021306120321093b8a9b42153906292a0b940213032102153 box19941_28_gram80_run64_eq (box19941_28_gram80_run96_eq)))

def box19941_28_gram80 : Tree 12 := .close 99 0x31909130931093b891b491a49084906292318490b980b940a9402130321093b860b491a49062b6719231b980b94021306120321093b8a9b42153906292a0b940213032102153906292a060b491849084a253906292a1b67184b0a940213061203210a2b5b26560b49184908480a32153b671b251a051904184b0213061203210a0b460b49184a8b380a3215360526532a3b150b140b1b671a05184b0213063206120321071baa5b4a1b460b4a8b381b3b0732153605254b1a3b153b170b150b140b1b731b031
private theorem box19941_28_gram80_checked : box19941_28_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram76_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram80_run (by decide +kernel)

def box19941_28_gram76 : Tree 12 := .split 5 0xb073708171baa9b4a1b4 1 11 (56960603122823) box19941_28_gram77 box19941_28_gram80
private theorem box19941_28_gram76_checked : box19941_28_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram70_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram76_run box19941_28_gram76_left_eq box19941_28_gram76_right_eq box19941_28_gram77_checked box19941_28_gram80_checked

def box19941_28_gram70 : Tree 12 := .split 2 0xa051a1b4 4 11 (45687706777178) box19941_28_gram71 box19941_28_gram76
private theorem box19941_28_gram70_checked : box19941_28_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram62_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram70_run box19941_28_gram70_left_eq box19941_28_gram70_right_eq box19941_28_gram71_checked box19941_28_gram76_checked

def box19941_28_gram62 : Tree 12 := .split 12 0x65b2605250b1b67171838173b073708187b381b3b731b031 4 11 (40051258604355) box19941_28_gram63 box19941_28_gram70
private theorem box19941_28_gram62_checked : box19941_28_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram61_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram62_run box19941_28_gram62_left_eq box19941_28_gram62_right_eq box19941_28_gram63_checked box19941_28_gram70_checked

private def box19941_28_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram61_right.bind (run row19941Orientation.signs 32 0x5062654060b45062b6526052653264b16351b25161b0b680213060b4869421536052653264b1635161b0b680321061b460b48694b652605265326351b25184b064b061b0b6802130321086942153b65260526532b6716351b2515341803164b061b02130321081b321536052653243b1b67184b081b06520632053104310605250b140b1b031b073708187b381b3))).map Grid.toRows)
private def box19941_28_gram81_run0 : Option (Grid 12) := box19941_28_gram81_run0Rows.map Grid.ofRows
private theorem box19941_28_gram81_run0_eq : (box19941_28_gram61_right.bind (run row19941Orientation.signs 32 0x5062654060b45062b6526052653264b16351b25161b0b680213060b4869421536052653264b1635161b0b680321061b460b48694b652605265326351b25184b064b061b0b6802130321086942153b65260526532b6716351b2515341803164b061b02130321081b321536052653243b1b67184b081b06520632053104310605250b140b1b031b073708187b381b3)) = box19941_28_gram81_run0 := by decide +kernel

private def box19941_28_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram81_run0.bind (run row19941Orientation.signs 32 0x5062654060b45062b6526052653264b16351b25161b0b680213060b4869421536052653264b1635161b0b680321061b460b48694b652605265326351b25184b064b061b0b6802130321086942153))).map Grid.toRows)
private def box19941_28_gram81_run32 : Option (Grid 12) := box19941_28_gram81_run32Rows.map Grid.ofRows
private theorem box19941_28_gram81_run32_eq : (box19941_28_gram81_run0.bind (run row19941Orientation.signs 32 0x5062654060b45062b6526052653264b16351b25161b0b680213060b4869421536052653264b1635161b0b680321061b460b48694b652605265326351b25184b064b061b0b6802130321086942153)) = box19941_28_gram81_run32 := by decide +kernel

private def box19941_28_gram81_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram81_run32.bind (run row19941Orientation.signs 7 0x5062654060b45062b65260526532))).map Grid.toRows)
private def box19941_28_gram81_run64 : Option (Grid 12) := box19941_28_gram81_run64Rows.map Grid.ofRows
private theorem box19941_28_gram81_run64_eq : (box19941_28_gram81_run32.bind (run row19941Orientation.signs 7 0x5062654060b45062b65260526532)) = box19941_28_gram81_run64 := by decide +kernel

private theorem box19941_28_gram81_run : box19941_28_gram61_right.bind (run row19941Orientation.signs 71 0x5062654060b45062b6526052653264b16351b25161b0b680213060b4869421536052653264b1635161b0b680321061b460b48694b652605265326351b25184b064b061b0b6802130321086942153b65260526532b6716351b2515341803164b061b02130321081b321536052653243b1b67184b081b06520632053104310605250b140b1b031b073708187b381b3) = box19941_28_gram81_run64 :=
  run_from_eq row19941Orientation.signs 32 39 0x5062654060b45062b6526052653264b16351b25161b0b680213060b4869421536052653264b1635161b0b680321061b460b48694b652605265326351b25184b064b061b0b6802130321086942153b65260526532b6716351b2515341803164b061b02130321081b321536052653243b1b67184b081b06520632053104310605250b140b1b031b073708187b381b3 box19941_28_gram81_run0_eq (run_from_eq row19941Orientation.signs 32 7 0x5062654060b45062b6526052653264b16351b25161b0b680213060b4869421536052653264b1635161b0b680321061b460b48694b652605265326351b25184b064b061b0b6802130321086942153 box19941_28_gram81_run32_eq (box19941_28_gram81_run64_eq))

def box19941_28_gram81 : Tree 12 := .close 71 0x5062654060b45062b6526052653264b16351b25161b0b680213060b4869421536052653264b1635161b0b680321061b460b48694b652605265326351b25184b064b061b0b6802130321086942153b65260526532b6716351b2515341803164b061b02130321081b321536052653243b1b67184b081b06520632053104310605250b140b1b031b073708187b381b3
private theorem box19941_28_gram81_checked : box19941_28_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram61_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram81_run (by decide +kernel)

def box19941_28_gram61 : Tree 12 := .split 5 0xb65254b1b251b051b731 3 11 (-130234429369521) box19941_28_gram62 box19941_28_gram81
theorem box19941_28_gram61_checked : box19941_28_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram60_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram61_run box19941_28_gram61_left_eq box19941_28_gram61_right_eq box19941_28_gram62_checked box19941_28_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
