module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

/-! # Gram checks for row 19941 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_20_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram55_left.bind (run row19941Orientation.signs 7 0x8173708193b887b381b343b1b731))).map Grid.toRows)
private def box19941_20_gram56_run0 : Option (Grid 12) := box19941_20_gram56_run0Rows.map Grid.ofRows
private theorem box19941_20_gram56_run0_eq : (box19941_20_gram55_left.bind (run row19941Orientation.signs 7 0x8173708193b887b381b343b1b731)) = box19941_20_gram56_run0 := by decide +kernel

private theorem box19941_20_gram56_run : box19941_20_gram55_left.bind (run row19941Orientation.signs 7 0x8173708193b887b381b343b1b731) = box19941_20_gram56_run0 :=
  box19941_20_gram56_run0_eq

private def box19941_20_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram56_run0 0 0 4 11 (47313374026382) false).map Grid.toRows)
private def box19941_20_gram56_left : Option (Grid 12) := box19941_20_gram56_leftRows.map Grid.ofRows
private theorem box19941_20_gram56_left_eq : splitChild? row19941Orientation.signs box19941_20_gram56_run0 0 0 4 11 (47313374026382) false = box19941_20_gram56_left := by decide +kernel

private def box19941_20_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram56_run0 0 0 4 11 (47313374026382) true).map Grid.toRows)
private def box19941_20_gram56_right : Option (Grid 12) := box19941_20_gram56_rightRows.map Grid.ofRows
private theorem box19941_20_gram56_right_eq : splitChild? row19941Orientation.signs box19941_20_gram56_run0 0 0 4 11 (47313374026382) true = box19941_20_gram56_right := by decide +kernel

private theorem box19941_20_gram57_run : box19941_20_gram56_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram56_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram56_left

private def box19941_20_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram56_left 0 0 1 11 (58767201607448) false).map Grid.toRows)
private def box19941_20_gram57_left : Option (Grid 12) := box19941_20_gram57_leftRows.map Grid.ofRows
private theorem box19941_20_gram57_left_eq : splitChild? row19941Orientation.signs box19941_20_gram56_left 0 0 1 11 (58767201607448) false = box19941_20_gram57_left := by decide +kernel

private def box19941_20_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram56_left 0 0 1 11 (58767201607448) true).map Grid.toRows)
private def box19941_20_gram57_right : Option (Grid 12) := box19941_20_gram57_rightRows.map Grid.ofRows
private theorem box19941_20_gram57_right_eq : splitChild? row19941Orientation.signs box19941_20_gram56_left 0 0 1 11 (58767201607448) true = box19941_20_gram57_right := by decide +kernel

private def box19941_20_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram57_left.bind (run row19941Orientation.signs 5 0x65b2b652b671b251b031))).map Grid.toRows)
private def box19941_20_gram58_run0 : Option (Grid 12) := box19941_20_gram58_run0Rows.map Grid.ofRows
private theorem box19941_20_gram58_run0_eq : (box19941_20_gram57_left.bind (run row19941Orientation.signs 5 0x65b2b652b671b251b031)) = box19941_20_gram58_run0 := by decide +kernel

private theorem box19941_20_gram58_run : box19941_20_gram57_left.bind (run row19941Orientation.signs 5 0x65b2b652b671b251b031) = box19941_20_gram58_run0 :=
  box19941_20_gram58_run0_eq

private def box19941_20_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram58_run0 0 0 4 11 (35859546445316) false).map Grid.toRows)
private def box19941_20_gram58_left : Option (Grid 12) := box19941_20_gram58_leftRows.map Grid.ofRows
private theorem box19941_20_gram58_left_eq : splitChild? row19941Orientation.signs box19941_20_gram58_run0 0 0 4 11 (35859546445316) false = box19941_20_gram58_left := by decide +kernel

private def box19941_20_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram58_run0 0 0 4 11 (35859546445316) true).map Grid.toRows)
private def box19941_20_gram58_right : Option (Grid 12) := box19941_20_gram58_rightRows.map Grid.ofRows
private theorem box19941_20_gram58_right_eq : splitChild? row19941Orientation.signs box19941_20_gram58_run0 0 0 4 11 (35859546445316) true = box19941_20_gram58_right := by decide +kernel

private def box19941_20_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram58_left.bind (run row19941Orientation.signs 4 0xa051a1b4b073b341))).map Grid.toRows)
private def box19941_20_gram59_run0 : Option (Grid 12) := box19941_20_gram59_run0Rows.map Grid.ofRows
private theorem box19941_20_gram59_run0_eq : (box19941_20_gram58_left.bind (run row19941Orientation.signs 4 0xa051a1b4b073b341)) = box19941_20_gram59_run0 := by decide +kernel

private theorem box19941_20_gram59_run : box19941_20_gram58_left.bind (run row19941Orientation.signs 4 0xa051a1b4b073b341) = box19941_20_gram59_run0 :=
  box19941_20_gram59_run0_eq

private def box19941_20_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram59_run0 0 0 3 11 (-148593393675428) false).map Grid.toRows)
private def box19941_20_gram59_left : Option (Grid 12) := box19941_20_gram59_leftRows.map Grid.ofRows
private theorem box19941_20_gram59_left_eq : splitChild? row19941Orientation.signs box19941_20_gram59_run0 0 0 3 11 (-148593393675428) false = box19941_20_gram59_left := by decide +kernel

private def box19941_20_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram59_run0 0 0 3 11 (-148593393675428) true).map Grid.toRows)
private def box19941_20_gram59_right : Option (Grid 12) := box19941_20_gram59_rightRows.map Grid.ofRows
private theorem box19941_20_gram59_right_eq : splitChild? row19941Orientation.signs box19941_20_gram59_run0 0 0 3 11 (-148593393675428) true = box19941_20_gram59_right := by decide +kernel

private def box19941_20_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram59_left.bind (run row19941Orientation.signs 14 0x53625321213032106375215353627531213032102153653263b153b1))).map Grid.toRows)
private def box19941_20_gram60_run0 : Option (Grid 12) := box19941_20_gram60_run0Rows.map Grid.ofRows
private theorem box19941_20_gram60_run0_eq : (box19941_20_gram59_left.bind (run row19941Orientation.signs 14 0x53625321213032106375215353627531213032102153653263b153b1)) = box19941_20_gram60_run0 := by decide +kernel

private theorem box19941_20_gram60_run : box19941_20_gram59_left.bind (run row19941Orientation.signs 14 0x53625321213032106375215353627531213032102153653263b153b1) = box19941_20_gram60_run0 :=
  box19941_20_gram60_run0_eq

def box19941_20_gram60 : Tree 12 := .close 14 0x53625321213032106375215353627531213032102153653263b153b1
private theorem box19941_20_gram60_checked : box19941_20_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram59_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram60_run (by decide +kernel)

private def box19941_20_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram59_right.bind (run row19941Orientation.signs 22 0x918484b064b06120a0b460b4a8b371838173605250b140b1b671a341612060b487b381b3b07343b170b140b1))).map Grid.toRows)
private def box19941_20_gram61_run0 : Option (Grid 12) := box19941_20_gram61_run0Rows.map Grid.ofRows
private theorem box19941_20_gram61_run0_eq : (box19941_20_gram59_right.bind (run row19941Orientation.signs 22 0x918484b064b06120a0b460b4a8b371838173605250b140b1b671a341612060b487b381b3b07343b170b140b1)) = box19941_20_gram61_run0 := by decide +kernel

private theorem box19941_20_gram61_run : box19941_20_gram59_right.bind (run row19941Orientation.signs 22 0x918484b064b06120a0b460b4a8b371838173605250b140b1b671a341612060b487b381b3b07343b170b140b1) = box19941_20_gram61_run0 :=
  box19941_20_gram61_run0_eq

private def box19941_20_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram61_run0 0 0 1 11 (53040287816915) false).map Grid.toRows)
private def box19941_20_gram61_left : Option (Grid 12) := box19941_20_gram61_leftRows.map Grid.ofRows
private theorem box19941_20_gram61_left_eq : splitChild? row19941Orientation.signs box19941_20_gram61_run0 0 0 1 11 (53040287816915) false = box19941_20_gram61_left := by decide +kernel

private def box19941_20_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram61_run0 0 0 1 11 (53040287816915) true).map Grid.toRows)
private def box19941_20_gram61_right : Option (Grid 12) := box19941_20_gram61_rightRows.map Grid.ofRows
private theorem box19941_20_gram61_right_eq : splitChild? row19941Orientation.signs box19941_20_gram61_run0 0 0 1 11 (53040287816915) true = box19941_20_gram61_right := by decide +kernel

private def box19941_20_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram61_left.bind (run row19941Orientation.signs 22 0x809490629231903184b093b860b4b940906292312130321021536052653263b153b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_20_gram62_run0 : Option (Grid 12) := box19941_20_gram62_run0Rows.map Grid.ofRows
private theorem box19941_20_gram62_run0_eq : (box19941_20_gram61_left.bind (run row19941Orientation.signs 22 0x809490629231903184b093b860b4b940906292312130321021536052653263b153b150b140b1b671b731b031)) = box19941_20_gram62_run0 := by decide +kernel

private theorem box19941_20_gram62_run : box19941_20_gram61_left.bind (run row19941Orientation.signs 22 0x809490629231903184b093b860b4b940906292312130321021536052653263b153b150b140b1b671b731b031) = box19941_20_gram62_run0 :=
  box19941_20_gram62_run0_eq

def box19941_20_gram62 : Tree 12 := .close 22 0x809490629231903184b093b860b4b940906292312130321021536052653263b153b150b140b1b671b731b031
private theorem box19941_20_gram62_checked : box19941_20_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram61_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram62_run (by decide +kernel)

private def box19941_20_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram61_right.bind (run row19941Orientation.signs 32 0x80318130809480a390626052653250b140b1a051a341923184b021303210a5b4a1b460b49184a8b381b3a0b380a3b0732153b65254b1a3b153b143b1a0b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_20_gram63_run0 : Option (Grid 12) := box19941_20_gram63_run0Rows.map Grid.ofRows
private theorem box19941_20_gram63_run0_eq : (box19941_20_gram61_right.bind (run row19941Orientation.signs 32 0x80318130809480a390626052653250b140b1a051a341923184b021303210a5b4a1b460b49184a8b381b3a0b380a3b0732153b65254b1a3b153b143b1a0b150b140b1b671b251b731b031)) = box19941_20_gram63_run0 := by decide +kernel

private def box19941_20_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram63_run0.bind (run row19941Orientation.signs 5 0x80318130809480a39062))).map Grid.toRows)
private def box19941_20_gram63_run32 : Option (Grid 12) := box19941_20_gram63_run32Rows.map Grid.ofRows
private theorem box19941_20_gram63_run32_eq : (box19941_20_gram63_run0.bind (run row19941Orientation.signs 5 0x80318130809480a39062)) = box19941_20_gram63_run32 := by decide +kernel

private theorem box19941_20_gram63_run : box19941_20_gram61_right.bind (run row19941Orientation.signs 37 0x80318130809480a390626052653250b140b1a051a341923184b021303210a5b4a1b460b49184a8b381b3a0b380a3b0732153b65254b1a3b153b143b1a0b150b140b1b671b251b731b031) = box19941_20_gram63_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x80318130809480a390626052653250b140b1a051a341923184b021303210a5b4a1b460b49184a8b381b3a0b380a3b0732153b65254b1a3b153b143b1a0b150b140b1b671b251b731b031 box19941_20_gram63_run0_eq (box19941_20_gram63_run32_eq)

def box19941_20_gram63 : Tree 12 := .close 37 0x80318130809480a390626052653250b140b1a051a341923184b021303210a5b4a1b460b49184a8b381b3a0b380a3b0732153b65254b1a3b153b143b1a0b150b140b1b671b251b731b031
private theorem box19941_20_gram63_checked : box19941_20_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram61_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram63_run (by decide +kernel)

def box19941_20_gram61 : Tree 12 := .split 22 0x918484b064b06120a0b460b4a8b371838173605250b140b1b671a341612060b487b381b3b07343b170b140b1 1 11 (53040287816915) box19941_20_gram62 box19941_20_gram63
private theorem box19941_20_gram61_checked : box19941_20_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram59_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram61_run box19941_20_gram61_left_eq box19941_20_gram61_right_eq box19941_20_gram62_checked box19941_20_gram63_checked

def box19941_20_gram59 : Tree 12 := .split 4 0xa051a1b4b073b341 3 11 (-148593393675428) box19941_20_gram60 box19941_20_gram61
private theorem box19941_20_gram59_checked : box19941_20_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram58_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram59_run box19941_20_gram59_left_eq box19941_20_gram59_right_eq box19941_20_gram60_checked box19941_20_gram61_checked

private def box19941_20_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram58_right.bind (run row19941Orientation.signs 15 0x40b1b341612061b460b4b07343b170b140b175baa5b4a1b4b07364b154b1))).map Grid.toRows)
private def box19941_20_gram64_run0 : Option (Grid 12) := box19941_20_gram64_run0Rows.map Grid.ofRows
private theorem box19941_20_gram64_run0_eq : (box19941_20_gram58_right.bind (run row19941Orientation.signs 15 0x40b1b341612061b460b4b07343b170b140b175baa5b4a1b4b07364b154b1)) = box19941_20_gram64_run0 := by decide +kernel

private theorem box19941_20_gram64_run : box19941_20_gram58_right.bind (run row19941Orientation.signs 15 0x40b1b341612061b460b4b07343b170b140b175baa5b4a1b4b07364b154b1) = box19941_20_gram64_run0 :=
  box19941_20_gram64_run0_eq

private def box19941_20_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram64_run0 0 0 3 11 (-148824501482422) false).map Grid.toRows)
private def box19941_20_gram64_left : Option (Grid 12) := box19941_20_gram64_leftRows.map Grid.ofRows
private theorem box19941_20_gram64_left_eq : splitChild? row19941Orientation.signs box19941_20_gram64_run0 0 0 3 11 (-148824501482422) false = box19941_20_gram64_left := by decide +kernel

private def box19941_20_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram64_run0 0 0 3 11 (-148824501482422) true).map Grid.toRows)
private def box19941_20_gram64_right : Option (Grid 12) := box19941_20_gram64_rightRows.map Grid.ofRows
private theorem box19941_20_gram64_right_eq : splitChild? row19941Orientation.signs box19941_20_gram64_run0 0 0 3 11 (-148824501482422) true = box19941_20_gram64_right := by decide +kernel

private def box19941_20_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram64_left.bind (run row19941Orientation.signs 32 0xb640b6306320649886a76375869487b3b073b65260526532a6b164b140b1b671b251b3417531502184b021306120321071bab6a761b460b4a8b380b3b0732153a6b164b1a3b153b143b1b671b731b031))).map Grid.toRows)
private def box19941_20_gram65_run0 : Option (Grid 12) := box19941_20_gram65_run0Rows.map Grid.ofRows
private theorem box19941_20_gram65_run0_eq : (box19941_20_gram64_left.bind (run row19941Orientation.signs 32 0xb640b6306320649886a76375869487b3b073b65260526532a6b164b140b1b671b251b3417531502184b021306120321071bab6a761b460b4a8b380b3b0732153a6b164b1a3b153b143b1b671b731b031)) = box19941_20_gram65_run0 := by decide +kernel

private def box19941_20_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram65_run0.bind (run row19941Orientation.signs 8 0xb640b6306320649886a76375869487b3))).map Grid.toRows)
private def box19941_20_gram65_run32 : Option (Grid 12) := box19941_20_gram65_run32Rows.map Grid.ofRows
private theorem box19941_20_gram65_run32_eq : (box19941_20_gram65_run0.bind (run row19941Orientation.signs 8 0xb640b6306320649886a76375869487b3)) = box19941_20_gram65_run32 := by decide +kernel

private theorem box19941_20_gram65_run : box19941_20_gram64_left.bind (run row19941Orientation.signs 40 0xb640b6306320649886a76375869487b3b073b65260526532a6b164b140b1b671b251b3417531502184b021306120321071bab6a761b460b4a8b380b3b0732153a6b164b1a3b153b143b1b671b731b031) = box19941_20_gram65_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0xb640b6306320649886a76375869487b3b073b65260526532a6b164b140b1b671b251b3417531502184b021306120321071bab6a761b460b4a8b380b3b0732153a6b164b1a3b153b143b1b671b731b031 box19941_20_gram65_run0_eq (box19941_20_gram65_run32_eq)

def box19941_20_gram65 : Tree 12 := .close 40 0xb640b6306320649886a76375869487b3b073b65260526532a6b164b140b1b671b251b3417531502184b021306120321071bab6a761b460b4a8b380b3b0732153a6b164b1a3b153b143b1b671b731b031
private theorem box19941_20_gram65_checked : box19941_20_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram64_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram65_run (by decide +kernel)

private def box19941_20_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram64_right.bind (run row19941Orientation.signs 26 0x9031612061b460b4918464b1b6719541703184b06120431060b4918471838173605250b140b1b67184b0612060b487b381b3b073))).map Grid.toRows)
private def box19941_20_gram66_run0 : Option (Grid 12) := box19941_20_gram66_run0Rows.map Grid.ofRows
private theorem box19941_20_gram66_run0_eq : (box19941_20_gram64_right.bind (run row19941Orientation.signs 26 0x9031612061b460b4918464b1b6719541703184b06120431060b4918471838173605250b140b1b67184b0612060b487b381b3b073)) = box19941_20_gram66_run0 := by decide +kernel

private theorem box19941_20_gram66_run : box19941_20_gram64_right.bind (run row19941Orientation.signs 26 0x9031612061b460b4918464b1b6719541703184b06120431060b4918471838173605250b140b1b67184b0612060b487b381b3b073) = box19941_20_gram66_run0 :=
  box19941_20_gram66_run0_eq

private def box19941_20_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram66_run0 0 0 1 11 (53040287816915) false).map Grid.toRows)
private def box19941_20_gram66_left : Option (Grid 12) := box19941_20_gram66_leftRows.map Grid.ofRows
private theorem box19941_20_gram66_left_eq : splitChild? row19941Orientation.signs box19941_20_gram66_run0 0 0 1 11 (53040287816915) false = box19941_20_gram66_left := by decide +kernel

private def box19941_20_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram66_run0 0 0 1 11 (53040287816915) true).map Grid.toRows)
private def box19941_20_gram66_right : Option (Grid 12) := box19941_20_gram66_rightRows.map Grid.ofRows
private theorem box19941_20_gram66_right_eq : splitChild? row19941Orientation.signs box19941_20_gram66_run0 0 0 1 11 (53040287816915) true = box19941_20_gram66_right := by decide +kernel

private def box19941_20_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram66_left.bind (run row19941Orientation.signs 32 0x8094906292719761726161b0b68061b4869491849764b65264b1b25184b0b68021306120321074ba61b460b486942153b6526052653274b164b163b153b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_20_gram67_run0 : Option (Grid 12) := box19941_20_gram67_run0Rows.map Grid.ofRows
private theorem box19941_20_gram67_run0_eq : (box19941_20_gram66_left.bind (run row19941Orientation.signs 32 0x8094906292719761726161b0b68061b4869491849764b65264b1b25184b0b68021306120321074ba61b460b486942153b6526052653274b164b163b153b150b140b1b671b251b731b031)) = box19941_20_gram67_run0 := by decide +kernel

private def box19941_20_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram67_run0.bind (run row19941Orientation.signs 5 0x80949062927197617261))).map Grid.toRows)
private def box19941_20_gram67_run32 : Option (Grid 12) := box19941_20_gram67_run32Rows.map Grid.ofRows
private theorem box19941_20_gram67_run32_eq : (box19941_20_gram67_run0.bind (run row19941Orientation.signs 5 0x80949062927197617261)) = box19941_20_gram67_run32 := by decide +kernel

private theorem box19941_20_gram67_run : box19941_20_gram66_left.bind (run row19941Orientation.signs 37 0x8094906292719761726161b0b68061b4869491849764b65264b1b25184b0b68021306120321074ba61b460b486942153b6526052653274b164b163b153b150b140b1b671b251b731b031) = box19941_20_gram67_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x8094906292719761726161b0b68061b4869491849764b65264b1b25184b0b68021306120321074ba61b460b486942153b6526052653274b164b163b153b150b140b1b671b251b731b031 box19941_20_gram67_run0_eq (box19941_20_gram67_run32_eq)

def box19941_20_gram67 : Tree 12 := .close 37 0x8094906292719761726161b0b68061b4869491849764b65264b1b25184b0b68021306120321074ba61b460b486942153b6526052653274b164b163b153b150b140b1b671b251b731b031
private theorem box19941_20_gram67_checked : box19941_20_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram66_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram67_run (by decide +kernel)

private def box19941_20_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram66_right.bind (run row19941Orientation.signs 32 0x8031813080949062605292b150b140b1b251803184b0b940213032109076b26560b49184908481b380b3b0739753215395436052653254b163b153b143b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_20_gram68_run0 : Option (Grid 12) := box19941_20_gram68_run0Rows.map Grid.ofRows
private theorem box19941_20_gram68_run0_eq : (box19941_20_gram66_right.bind (run row19941Orientation.signs 32 0x8031813080949062605292b150b140b1b251803184b0b940213032109076b26560b49184908481b380b3b0739753215395436052653254b163b153b143b150b140b1b671b731b031)) = box19941_20_gram68_run0 := by decide +kernel

private def box19941_20_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram68_run0.bind (run row19941Orientation.signs 4 0x8031813080949062))).map Grid.toRows)
private def box19941_20_gram68_run32 : Option (Grid 12) := box19941_20_gram68_run32Rows.map Grid.ofRows
private theorem box19941_20_gram68_run32_eq : (box19941_20_gram68_run0.bind (run row19941Orientation.signs 4 0x8031813080949062)) = box19941_20_gram68_run32 := by decide +kernel

private theorem box19941_20_gram68_run : box19941_20_gram66_right.bind (run row19941Orientation.signs 36 0x8031813080949062605292b150b140b1b251803184b0b940213032109076b26560b49184908481b380b3b0739753215395436052653254b163b153b143b150b140b1b671b731b031) = box19941_20_gram68_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x8031813080949062605292b150b140b1b251803184b0b940213032109076b26560b49184908481b380b3b0739753215395436052653254b163b153b143b150b140b1b671b731b031 box19941_20_gram68_run0_eq (box19941_20_gram68_run32_eq)

def box19941_20_gram68 : Tree 12 := .close 36 0x8031813080949062605292b150b140b1b251803184b0b940213032109076b26560b49184908481b380b3b0739753215395436052653254b163b153b143b150b140b1b671b731b031
private theorem box19941_20_gram68_checked : box19941_20_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram66_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram68_run (by decide +kernel)

def box19941_20_gram66 : Tree 12 := .split 26 0x9031612061b460b4918464b1b6719541703184b06120431060b4918471838173605250b140b1b67184b0612060b487b381b3b073 1 11 (53040287816915) box19941_20_gram67 box19941_20_gram68
private theorem box19941_20_gram66_checked : box19941_20_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram64_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram66_run box19941_20_gram66_left_eq box19941_20_gram66_right_eq box19941_20_gram67_checked box19941_20_gram68_checked

def box19941_20_gram64 : Tree 12 := .split 15 0x40b1b341612061b460b4b07343b170b140b175baa5b4a1b4b07364b154b1 3 11 (-148824501482422) box19941_20_gram65 box19941_20_gram66
private theorem box19941_20_gram64_checked : box19941_20_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram58_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram64_run box19941_20_gram64_left_eq box19941_20_gram64_right_eq box19941_20_gram65_checked box19941_20_gram66_checked

def box19941_20_gram58 : Tree 12 := .split 5 0x65b2b652b671b251b031 4 11 (35859546445316) box19941_20_gram59 box19941_20_gram64
private theorem box19941_20_gram58_checked : box19941_20_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram57_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram58_run box19941_20_gram58_left_eq box19941_20_gram58_right_eq box19941_20_gram59_checked box19941_20_gram64_checked

private def box19941_20_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram57_right.bind (run row19941Orientation.signs 16 0x10535362502121303210215353623210215353626532213063203210215353b1))).map Grid.toRows)
private def box19941_20_gram69_run0 : Option (Grid 12) := box19941_20_gram69_run0Rows.map Grid.ofRows
private theorem box19941_20_gram69_run0_eq : (box19941_20_gram57_right.bind (run row19941Orientation.signs 16 0x10535362502121303210215353623210215353626532213063203210215353b1)) = box19941_20_gram69_run0 := by decide +kernel

private theorem box19941_20_gram69_run : box19941_20_gram57_right.bind (run row19941Orientation.signs 16 0x10535362502121303210215353623210215353626532213063203210215353b1) = box19941_20_gram69_run0 :=
  box19941_20_gram69_run0_eq

def box19941_20_gram69 : Tree 12 := .close 16 0x10535362502121303210215353623210215353626532213063203210215353b1
private theorem box19941_20_gram69_checked : box19941_20_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram57_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram69_run (by decide +kernel)

def box19941_20_gram57 : Tree 12 := .split 0 0x0 1 11 (58767201607448) box19941_20_gram58 box19941_20_gram69
private theorem box19941_20_gram57_checked : box19941_20_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram56_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram57_run box19941_20_gram57_left_eq box19941_20_gram57_right_eq box19941_20_gram58_checked box19941_20_gram69_checked

private def box19941_20_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram56_right.bind (run row19941Orientation.signs 7 0x61b4b07364b1b671703171baa1b4))).map Grid.toRows)
private def box19941_20_gram70_run0 : Option (Grid 12) := box19941_20_gram70_run0Rows.map Grid.ofRows
private theorem box19941_20_gram70_run0_eq : (box19941_20_gram56_right.bind (run row19941Orientation.signs 7 0x61b4b07364b1b671703171baa1b4)) = box19941_20_gram70_run0 := by decide +kernel

private theorem box19941_20_gram70_run : box19941_20_gram56_right.bind (run row19941Orientation.signs 7 0x61b4b07364b1b671703171baa1b4) = box19941_20_gram70_run0 :=
  box19941_20_gram70_run0_eq

private def box19941_20_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram70_run0 0 0 1 11 (58767201607448) false).map Grid.toRows)
private def box19941_20_gram70_left : Option (Grid 12) := box19941_20_gram70_leftRows.map Grid.ofRows
private theorem box19941_20_gram70_left_eq : splitChild? row19941Orientation.signs box19941_20_gram70_run0 0 0 1 11 (58767201607448) false = box19941_20_gram70_left := by decide +kernel

private def box19941_20_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram70_run0 0 0 1 11 (58767201607448) true).map Grid.toRows)
private def box19941_20_gram70_right : Option (Grid 12) := box19941_20_gram70_rightRows.map Grid.ofRows
private theorem box19941_20_gram70_right_eq : splitChild? row19941Orientation.signs box19941_20_gram70_run0 0 0 1 11 (58767201607448) true = box19941_20_gram70_right := by decide +kernel

private def box19941_20_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram70_left.bind (run row19941Orientation.signs 9 0x703174ba71baa1b465b2b652b251b731b031))).map Grid.toRows)
private def box19941_20_gram71_run0 : Option (Grid 12) := box19941_20_gram71_run0Rows.map Grid.ofRows
private theorem box19941_20_gram71_run0_eq : (box19941_20_gram70_left.bind (run row19941Orientation.signs 9 0x703174ba71baa1b465b2b652b251b731b031)) = box19941_20_gram71_run0 := by decide +kernel

private theorem box19941_20_gram71_run : box19941_20_gram70_left.bind (run row19941Orientation.signs 9 0x703174ba71baa1b465b2b652b251b731b031) = box19941_20_gram71_run0 :=
  box19941_20_gram71_run0_eq

private def box19941_20_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram71_run0 0 0 3 11 (-150397822255977) false).map Grid.toRows)
private def box19941_20_gram71_left : Option (Grid 12) := box19941_20_gram71_leftRows.map Grid.ofRows
private theorem box19941_20_gram71_left_eq : splitChild? row19941Orientation.signs box19941_20_gram71_run0 0 0 3 11 (-150397822255977) false = box19941_20_gram71_left := by decide +kernel

private def box19941_20_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram71_run0 0 0 3 11 (-150397822255977) true).map Grid.toRows)
private def box19941_20_gram71_right : Option (Grid 12) := box19941_20_gram71_rightRows.map Grid.ofRows
private theorem box19941_20_gram71_right_eq : splitChild? row19941Orientation.signs box19941_20_gram71_run0 0 0 3 11 (-150397822255977) true = box19941_20_gram71_right := by decide +kernel

private def box19941_20_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram71_left.bind (run row19941Orientation.signs 10 0x215353626532213032106375215375b153b1b731))).map Grid.toRows)
private def box19941_20_gram72_run0 : Option (Grid 12) := box19941_20_gram72_run0Rows.map Grid.ofRows
private theorem box19941_20_gram72_run0_eq : (box19941_20_gram71_left.bind (run row19941Orientation.signs 10 0x215353626532213032106375215375b153b1b731)) = box19941_20_gram72_run0 := by decide +kernel

private theorem box19941_20_gram72_run : box19941_20_gram71_left.bind (run row19941Orientation.signs 10 0x215353626532213032106375215375b153b1b731) = box19941_20_gram72_run0 :=
  box19941_20_gram72_run0_eq

def box19941_20_gram72 : Tree 12 := .close 10 0x215353626532213032106375215375b153b1b731
private theorem box19941_20_gram72_checked : box19941_20_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram71_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram72_run (by decide +kernel)

private def box19941_20_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram71_right.bind (run row19941Orientation.signs 13 0x61526532637060b4b671612060b4605250b140b1b67181b3b073))).map Grid.toRows)
private def box19941_20_gram73_run0 : Option (Grid 12) := box19941_20_gram73_run0Rows.map Grid.ofRows
private theorem box19941_20_gram73_run0_eq : (box19941_20_gram71_right.bind (run row19941Orientation.signs 13 0x61526532637060b4b671612060b4605250b140b1b67181b3b073)) = box19941_20_gram73_run0 := by decide +kernel

private theorem box19941_20_gram73_run : box19941_20_gram71_right.bind (run row19941Orientation.signs 13 0x61526532637060b4b671612060b4605250b140b1b67181b3b073) = box19941_20_gram73_run0 :=
  box19941_20_gram73_run0_eq

private def box19941_20_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram73_run0 0 0 4 11 (58767201607448) false).map Grid.toRows)
private def box19941_20_gram73_left : Option (Grid 12) := box19941_20_gram73_leftRows.map Grid.ofRows
private theorem box19941_20_gram73_left_eq : splitChild? row19941Orientation.signs box19941_20_gram73_run0 0 0 4 11 (58767201607448) false = box19941_20_gram73_left := by decide +kernel

private def box19941_20_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram73_run0 0 0 4 11 (58767201607448) true).map Grid.toRows)
private def box19941_20_gram73_right : Option (Grid 12) := box19941_20_gram73_rightRows.map Grid.ofRows
private theorem box19941_20_gram73_right_eq : splitChild? row19941Orientation.signs box19941_20_gram73_run0 0 0 4 11 (58767201607448) true = box19941_20_gram73_right := by decide +kernel

private def box19941_20_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram73_left.bind (run row19941Orientation.signs 32 0x30b88094906292719761726161b460b491a49174a96497646152653264b1b6a1b671637161b461526532b67163716370723061b4918461526532a6b174b164b1b671703184b0637071baa1b460b440b1b671))).map Grid.toRows)
private def box19941_20_gram74_run0 : Option (Grid 12) := box19941_20_gram74_run0Rows.map Grid.ofRows
private theorem box19941_20_gram74_run0_eq : (box19941_20_gram73_left.bind (run row19941Orientation.signs 32 0x30b88094906292719761726161b460b491a49174a96497646152653264b1b6a1b671637161b461526532b67163716370723061b4918461526532a6b174b164b1b671703184b0637071baa1b460b440b1b671)) = box19941_20_gram74_run0 := by decide +kernel

private def box19941_20_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram74_run0.bind (run row19941Orientation.signs 9 0x30b88094906292719761726161b460b491a4))).map Grid.toRows)
private def box19941_20_gram74_run32 : Option (Grid 12) := box19941_20_gram74_run32Rows.map Grid.ofRows
private theorem box19941_20_gram74_run32_eq : (box19941_20_gram74_run0.bind (run row19941Orientation.signs 9 0x30b88094906292719761726161b460b491a4)) = box19941_20_gram74_run32 := by decide +kernel

private theorem box19941_20_gram74_run : box19941_20_gram73_left.bind (run row19941Orientation.signs 41 0x30b88094906292719761726161b460b491a49174a96497646152653264b1b6a1b671637161b461526532b67163716370723061b4918461526532a6b174b164b1b671703184b0637071baa1b460b440b1b671) = box19941_20_gram74_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x30b88094906292719761726161b460b491a49174a96497646152653264b1b6a1b671637161b461526532b67163716370723061b4918461526532a6b174b164b1b671703184b0637071baa1b460b440b1b671 box19941_20_gram74_run0_eq (box19941_20_gram74_run32_eq)

def box19941_20_gram74 : Tree 12 := .close 41 0x30b88094906292719761726161b460b491a49174a96497646152653264b1b6a1b671637161b461526532b67163716370723061b4918461526532a6b174b164b1b671703184b0637071baa1b460b440b1b671
private theorem box19941_20_gram74_checked : box19941_20_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram73_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram74_run (by decide +kernel)

private def box19941_20_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram73_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4))).map Grid.toRows)
private def box19941_20_gram75_run0 : Option (Grid 12) := box19941_20_gram75_run0Rows.map Grid.ofRows
private theorem box19941_20_gram75_run0_eq : (box19941_20_gram73_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4)) = box19941_20_gram75_run0 := by decide +kernel

private theorem box19941_20_gram75_run : box19941_20_gram73_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4) = box19941_20_gram75_run0 :=
  box19941_20_gram75_run0_eq

def box19941_20_gram75 : Tree 12 := .close 2 0xb1a7a1b4
private theorem box19941_20_gram75_checked : box19941_20_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram73_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram75_run (by decide +kernel)

def box19941_20_gram73 : Tree 12 := .split 13 0x61526532637060b4b671612060b4605250b140b1b67181b3b073 4 11 (58767201607448) box19941_20_gram74 box19941_20_gram75
private theorem box19941_20_gram73_checked : box19941_20_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram71_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram73_run box19941_20_gram73_left_eq box19941_20_gram73_right_eq box19941_20_gram74_checked box19941_20_gram75_checked

def box19941_20_gram71 : Tree 12 := .split 9 0x703174ba71baa1b465b2b652b251b731b031 3 11 (-150397822255977) box19941_20_gram72 box19941_20_gram73
private theorem box19941_20_gram71_checked : box19941_20_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram70_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram71_run box19941_20_gram71_left_eq box19941_20_gram71_right_eq box19941_20_gram72_checked box19941_20_gram73_checked

private def box19941_20_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram70_right.bind (run row19941Orientation.signs 32 0x803181308094817380739062605292b140b1b2519031502184b021303210b26560b49184b97487b381b3b073807321535362653264b163b140b1b671b3418731703184b021306120321074ba71bab6a7a1b461b460b481b3b0732153b6526052a6b174b164b153b143b150b140b1b671b251b341b731b031))).map Grid.toRows)
private def box19941_20_gram76_run0 : Option (Grid 12) := box19941_20_gram76_run0Rows.map Grid.ofRows
private theorem box19941_20_gram76_run0_eq : (box19941_20_gram70_right.bind (run row19941Orientation.signs 32 0x803181308094817380739062605292b140b1b2519031502184b021303210b26560b49184b97487b381b3b073807321535362653264b163b140b1b671b3418731703184b021306120321074ba71bab6a7a1b461b460b481b3b0732153b6526052a6b174b164b153b143b150b140b1b671b251b341b731b031)) = box19941_20_gram76_run0 := by decide +kernel

private def box19941_20_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram76_run0.bind (run row19941Orientation.signs 28 0x803181308094817380739062605292b140b1b2519031502184b021303210b26560b49184b97487b381b3b073807321535362653264b163b1))).map Grid.toRows)
private def box19941_20_gram76_run32 : Option (Grid 12) := box19941_20_gram76_run32Rows.map Grid.ofRows
private theorem box19941_20_gram76_run32_eq : (box19941_20_gram76_run0.bind (run row19941Orientation.signs 28 0x803181308094817380739062605292b140b1b2519031502184b021303210b26560b49184b97487b381b3b073807321535362653264b163b1)) = box19941_20_gram76_run32 := by decide +kernel

private theorem box19941_20_gram76_run : box19941_20_gram70_right.bind (run row19941Orientation.signs 60 0x803181308094817380739062605292b140b1b2519031502184b021303210b26560b49184b97487b381b3b073807321535362653264b163b140b1b671b3418731703184b021306120321074ba71bab6a7a1b461b460b481b3b0732153b6526052a6b174b164b153b143b150b140b1b671b251b341b731b031) = box19941_20_gram76_run32 :=
  run_from_eq row19941Orientation.signs 32 28 0x803181308094817380739062605292b140b1b2519031502184b021303210b26560b49184b97487b381b3b073807321535362653264b163b140b1b671b3418731703184b021306120321074ba71bab6a7a1b461b460b481b3b0732153b6526052a6b174b164b153b143b150b140b1b671b251b341b731b031 box19941_20_gram76_run0_eq (box19941_20_gram76_run32_eq)

def box19941_20_gram76 : Tree 12 := .close 60 0x803181308094817380739062605292b140b1b2519031502184b021303210b26560b49184b97487b381b3b073807321535362653264b163b140b1b671b3418731703184b021306120321074ba71bab6a7a1b461b460b481b3b0732153b6526052a6b174b164b153b143b150b140b1b671b251b341b731b031
private theorem box19941_20_gram76_checked : box19941_20_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram70_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram76_run (by decide +kernel)

def box19941_20_gram70 : Tree 12 := .split 7 0x61b4b07364b1b671703171baa1b4 1 11 (58767201607448) box19941_20_gram71 box19941_20_gram76
private theorem box19941_20_gram70_checked : box19941_20_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram56_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram70_run box19941_20_gram70_left_eq box19941_20_gram70_right_eq box19941_20_gram71_checked box19941_20_gram76_checked

def box19941_20_gram56 : Tree 12 := .split 7 0x8173708193b887b381b343b1b731 4 11 (47313374026382) box19941_20_gram57 box19941_20_gram70
theorem box19941_20_gram56_checked : box19941_20_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram55_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram56_run box19941_20_gram56_left_eq box19941_20_gram56_right_eq box19941_20_gram57_checked box19941_20_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
