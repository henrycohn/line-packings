module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

/-! # Gram checks for row 19941 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_18_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram51_left.bind (run row19941Orientation.signs 7 0xb0737081817393b887b381b3b731))).map Grid.toRows)
private def box19941_18_gram52_run0 : Option (Grid 12) := box19941_18_gram52_run0Rows.map Grid.ofRows
private theorem box19941_18_gram52_run0_eq : (box19941_18_gram51_left.bind (run row19941Orientation.signs 7 0xb0737081817393b887b381b3b731)) = box19941_18_gram52_run0 := by decide +kernel

private theorem box19941_18_gram52_run : box19941_18_gram51_left.bind (run row19941Orientation.signs 7 0xb0737081817393b887b381b3b731) = box19941_18_gram52_run0 :=
  box19941_18_gram52_run0_eq

private def box19941_18_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram52_run0 0 0 4 11 (46314921535971) false).map Grid.toRows)
private def box19941_18_gram52_left : Option (Grid 12) := box19941_18_gram52_leftRows.map Grid.ofRows
private theorem box19941_18_gram52_left_eq : splitChild? row19941Orientation.signs box19941_18_gram52_run0 0 0 4 11 (46314921535971) false = box19941_18_gram52_left := by decide +kernel

private def box19941_18_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram52_run0 0 0 4 11 (46314921535971) true).map Grid.toRows)
private def box19941_18_gram52_right : Option (Grid 12) := box19941_18_gram52_rightRows.map Grid.ofRows
private theorem box19941_18_gram52_right_eq : splitChild? row19941Orientation.signs box19941_18_gram52_run0 0 0 4 11 (46314921535971) true = box19941_18_gram52_right := by decide +kernel

private def box19941_18_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram52_left.bind (run row19941Orientation.signs 1 0x4371))).map Grid.toRows)
private def box19941_18_gram53_run0 : Option (Grid 12) := box19941_18_gram53_run0Rows.map Grid.ofRows
private theorem box19941_18_gram53_run0_eq : (box19941_18_gram52_left.bind (run row19941Orientation.signs 1 0x4371)) = box19941_18_gram53_run0 := by decide +kernel

private theorem box19941_18_gram53_run : box19941_18_gram52_left.bind (run row19941Orientation.signs 1 0x4371) = box19941_18_gram53_run0 :=
  box19941_18_gram53_run0_eq

private def box19941_18_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram53_run0 0 0 1 11 (57813678873000) false).map Grid.toRows)
private def box19941_18_gram53_left : Option (Grid 12) := box19941_18_gram53_leftRows.map Grid.ofRows
private theorem box19941_18_gram53_left_eq : splitChild? row19941Orientation.signs box19941_18_gram53_run0 0 0 1 11 (57813678873000) false = box19941_18_gram53_left := by decide +kernel

private def box19941_18_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram53_run0 0 0 1 11 (57813678873000) true).map Grid.toRows)
private def box19941_18_gram53_right : Option (Grid 12) := box19941_18_gram53_rightRows.map Grid.ofRows
private theorem box19941_18_gram53_right_eq : splitChild? row19941Orientation.signs box19941_18_gram53_run0 0 0 1 11 (57813678873000) true = box19941_18_gram53_right := by decide +kernel

private def box19941_18_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram53_left.bind (run row19941Orientation.signs 6 0x65b2b652b671b251b731b031))).map Grid.toRows)
private def box19941_18_gram54_run0 : Option (Grid 12) := box19941_18_gram54_run0Rows.map Grid.ofRows
private theorem box19941_18_gram54_run0_eq : (box19941_18_gram53_left.bind (run row19941Orientation.signs 6 0x65b2b652b671b251b731b031)) = box19941_18_gram54_run0 := by decide +kernel

private theorem box19941_18_gram54_run : box19941_18_gram53_left.bind (run row19941Orientation.signs 6 0x65b2b652b671b251b731b031) = box19941_18_gram54_run0 :=
  box19941_18_gram54_run0_eq

private def box19941_18_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram54_run0 0 0 4 11 (34816164198942) false).map Grid.toRows)
private def box19941_18_gram54_left : Option (Grid 12) := box19941_18_gram54_leftRows.map Grid.ofRows
private theorem box19941_18_gram54_left_eq : splitChild? row19941Orientation.signs box19941_18_gram54_run0 0 0 4 11 (34816164198942) false = box19941_18_gram54_left := by decide +kernel

private def box19941_18_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram54_run0 0 0 4 11 (34816164198942) true).map Grid.toRows)
private def box19941_18_gram54_right : Option (Grid 12) := box19941_18_gram54_rightRows.map Grid.ofRows
private theorem box19941_18_gram54_right_eq : splitChild? row19941Orientation.signs box19941_18_gram54_run0 0 0 4 11 (34816164198942) true = box19941_18_gram54_right := by decide +kernel

private def box19941_18_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram54_left.bind (run row19941Orientation.signs 3 0xa1b4b07370b1))).map Grid.toRows)
private def box19941_18_gram55_run0 : Option (Grid 12) := box19941_18_gram55_run0Rows.map Grid.ofRows
private theorem box19941_18_gram55_run0_eq : (box19941_18_gram54_left.bind (run row19941Orientation.signs 3 0xa1b4b07370b1)) = box19941_18_gram55_run0 := by decide +kernel

private theorem box19941_18_gram55_run : box19941_18_gram54_left.bind (run row19941Orientation.signs 3 0xa1b4b07370b1) = box19941_18_gram55_run0 :=
  box19941_18_gram55_run0_eq

private def box19941_18_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram55_run0 0 0 3 11 (-149132508036867) false).map Grid.toRows)
private def box19941_18_gram55_left : Option (Grid 12) := box19941_18_gram55_leftRows.map Grid.ofRows
private theorem box19941_18_gram55_left_eq : splitChild? row19941Orientation.signs box19941_18_gram55_run0 0 0 3 11 (-149132508036867) false = box19941_18_gram55_left := by decide +kernel

private def box19941_18_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram55_run0 0 0 3 11 (-149132508036867) true).map Grid.toRows)
private def box19941_18_gram55_right : Option (Grid 12) := box19941_18_gram55_rightRows.map Grid.ofRows
private theorem box19941_18_gram55_right_eq : splitChild? row19941Orientation.signs box19941_18_gram55_run0 0 0 3 11 (-149132508036867) true = box19941_18_gram55_right := by decide +kernel

private def box19941_18_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram55_left.bind (run row19941Orientation.signs 15 0x105353625021213032106375215353627531213032102153653263b153b1))).map Grid.toRows)
private def box19941_18_gram56_run0 : Option (Grid 12) := box19941_18_gram56_run0Rows.map Grid.ofRows
private theorem box19941_18_gram56_run0_eq : (box19941_18_gram55_left.bind (run row19941Orientation.signs 15 0x105353625021213032106375215353627531213032102153653263b153b1)) = box19941_18_gram56_run0 := by decide +kernel

private theorem box19941_18_gram56_run : box19941_18_gram55_left.bind (run row19941Orientation.signs 15 0x105353625021213032106375215353627531213032102153653263b153b1) = box19941_18_gram56_run0 :=
  box19941_18_gram56_run0_eq

def box19941_18_gram56 : Tree 12 := .close 15 0x105353625021213032106375215353627531213032102153653263b153b1
private theorem box19941_18_gram56_checked : box19941_18_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram55_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram56_run (by decide +kernel)

private def box19941_18_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram55_right.bind (run row19941Orientation.signs 19 0x612061b460b4b671903164b0612060b4918484b063208173605250b140b187b381b3b07370b1))).map Grid.toRows)
private def box19941_18_gram57_run0 : Option (Grid 12) := box19941_18_gram57_run0Rows.map Grid.ofRows
private theorem box19941_18_gram57_run0_eq : (box19941_18_gram55_right.bind (run row19941Orientation.signs 19 0x612061b460b4b671903164b0612060b4918484b063208173605250b140b187b381b3b07370b1)) = box19941_18_gram57_run0 := by decide +kernel

private theorem box19941_18_gram57_run : box19941_18_gram55_right.bind (run row19941Orientation.signs 19 0x612061b460b4b671903164b0612060b4918484b063208173605250b140b187b381b3b07370b1) = box19941_18_gram57_run0 :=
  box19941_18_gram57_run0_eq

private def box19941_18_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram57_run0 0 0 1 11 (52064300204485) false).map Grid.toRows)
private def box19941_18_gram57_left : Option (Grid 12) := box19941_18_gram57_leftRows.map Grid.ofRows
private theorem box19941_18_gram57_left_eq : splitChild? row19941Orientation.signs box19941_18_gram57_run0 0 0 1 11 (52064300204485) false = box19941_18_gram57_left := by decide +kernel

private def box19941_18_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram57_run0 0 0 1 11 (52064300204485) true).map Grid.toRows)
private def box19941_18_gram57_right : Option (Grid 12) := box19941_18_gram57_rightRows.map Grid.ofRows
private theorem box19941_18_gram57_right_eq : splitChild? row19941Orientation.signs box19941_18_gram57_run0 0 0 1 11 (52064300204485) true = box19941_18_gram57_right := by decide +kernel

private def box19941_18_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram57_left.bind (run row19941Orientation.signs 29 0x803181308094906292312130321093b860b49184b964b652b25184b064b0b6802130321086942153b6526052653264b153b150b140b1b251b031))).map Grid.toRows)
private def box19941_18_gram58_run0 : Option (Grid 12) := box19941_18_gram58_run0Rows.map Grid.ofRows
private theorem box19941_18_gram58_run0_eq : (box19941_18_gram57_left.bind (run row19941Orientation.signs 29 0x803181308094906292312130321093b860b49184b964b652b25184b064b0b6802130321086942153b6526052653264b153b150b140b1b251b031)) = box19941_18_gram58_run0 := by decide +kernel

private theorem box19941_18_gram58_run : box19941_18_gram57_left.bind (run row19941Orientation.signs 29 0x803181308094906292312130321093b860b49184b964b652b25184b064b0b6802130321086942153b6526052653264b153b150b140b1b251b031) = box19941_18_gram58_run0 :=
  box19941_18_gram58_run0_eq

def box19941_18_gram58 : Tree 12 := .close 29 0x803181308094906292312130321093b860b49184b964b652b25184b064b0b6802130321086942153b6526052653264b153b150b140b1b251b031
private theorem box19941_18_gram58_checked : box19941_18_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram57_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram58_run (by decide +kernel)

private def box19941_18_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram57_right.bind (run row19941Orientation.signs 32 0x908480a3906292b1a0b140b1b251b051a05184b08490b980b94021303210b26560b491849084b054a8b380a390625062b65260526532a0b150b140b1b671b251a051a341923184b0213061203210a5b4a1b460b49184a8b381b3b0732153b65264b154b1a3b153b143b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_18_gram59_run0 : Option (Grid 12) := box19941_18_gram59_run0Rows.map Grid.ofRows
private theorem box19941_18_gram59_run0_eq : (box19941_18_gram57_right.bind (run row19941Orientation.signs 32 0x908480a3906292b1a0b140b1b251b051a05184b08490b980b94021303210b26560b491849084b054a8b380a390625062b65260526532a0b150b140b1b671b251a051a341923184b0213061203210a5b4a1b460b49184a8b381b3b0732153b65264b154b1a3b153b143b150b140b1b671b251b731b031)) = box19941_18_gram59_run0 := by decide +kernel

private def box19941_18_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram59_run0.bind (run row19941Orientation.signs 27 0x908480a3906292b1a0b140b1b251b051a05184b08490b980b94021303210b26560b491849084b054a8b380a390625062b65260526532))).map Grid.toRows)
private def box19941_18_gram59_run32 : Option (Grid 12) := box19941_18_gram59_run32Rows.map Grid.ofRows
private theorem box19941_18_gram59_run32_eq : (box19941_18_gram59_run0.bind (run row19941Orientation.signs 27 0x908480a3906292b1a0b140b1b251b051a05184b08490b980b94021303210b26560b491849084b054a8b380a390625062b65260526532)) = box19941_18_gram59_run32 := by decide +kernel

private theorem box19941_18_gram59_run : box19941_18_gram57_right.bind (run row19941Orientation.signs 59 0x908480a3906292b1a0b140b1b251b051a05184b08490b980b94021303210b26560b491849084b054a8b380a390625062b65260526532a0b150b140b1b671b251a051a341923184b0213061203210a5b4a1b460b49184a8b381b3b0732153b65264b154b1a3b153b143b150b140b1b671b251b731b031) = box19941_18_gram59_run32 :=
  run_from_eq row19941Orientation.signs 32 27 0x908480a3906292b1a0b140b1b251b051a05184b08490b980b94021303210b26560b491849084b054a8b380a390625062b65260526532a0b150b140b1b671b251a051a341923184b0213061203210a5b4a1b460b49184a8b381b3b0732153b65264b154b1a3b153b143b150b140b1b671b251b731b031 box19941_18_gram59_run0_eq (box19941_18_gram59_run32_eq)

def box19941_18_gram59 : Tree 12 := .close 59 0x908480a3906292b1a0b140b1b251b051a05184b08490b980b94021303210b26560b491849084b054a8b380a390625062b65260526532a0b150b140b1b671b251a051a341923184b0213061203210a5b4a1b460b49184a8b381b3b0732153b65264b154b1a3b153b143b150b140b1b671b251b731b031
private theorem box19941_18_gram59_checked : box19941_18_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram57_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram59_run (by decide +kernel)

def box19941_18_gram57 : Tree 12 := .split 19 0x612061b460b4b671903164b0612060b4918484b063208173605250b140b187b381b3b07370b1 1 11 (52064300204485) box19941_18_gram58 box19941_18_gram59
private theorem box19941_18_gram57_checked : box19941_18_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram55_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram57_run box19941_18_gram57_left_eq box19941_18_gram57_right_eq box19941_18_gram58_checked box19941_18_gram59_checked

def box19941_18_gram55 : Tree 12 := .split 3 0xa1b4b07370b1 3 11 (-149132508036867) box19941_18_gram56 box19941_18_gram57
private theorem box19941_18_gram55_checked : box19941_18_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram54_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram55_run box19941_18_gram55_left_eq box19941_18_gram55_right_eq box19941_18_gram56_checked box19941_18_gram57_checked

private def box19941_18_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram54_right.bind (run row19941Orientation.signs 21 0xb341612061b460b4b073605264b143b170b150b140b1b671b341612071baa1b460b4b07343b170b140b1))).map Grid.toRows)
private def box19941_18_gram60_run0 : Option (Grid 12) := box19941_18_gram60_run0Rows.map Grid.ofRows
private theorem box19941_18_gram60_run0_eq : (box19941_18_gram54_right.bind (run row19941Orientation.signs 21 0xb341612061b460b4b073605264b143b170b150b140b1b671b341612071baa1b460b4b07343b170b140b1)) = box19941_18_gram60_run0 := by decide +kernel

private theorem box19941_18_gram60_run : box19941_18_gram54_right.bind (run row19941Orientation.signs 21 0xb341612061b460b4b073605264b143b170b150b140b1b671b341612071baa1b460b4b07343b170b140b1) = box19941_18_gram60_run0 :=
  box19941_18_gram60_run0_eq

private def box19941_18_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram60_run0 0 0 3 11 (-149253678198418) false).map Grid.toRows)
private def box19941_18_gram60_left : Option (Grid 12) := box19941_18_gram60_leftRows.map Grid.ofRows
private theorem box19941_18_gram60_left_eq : splitChild? row19941Orientation.signs box19941_18_gram60_run0 0 0 3 11 (-149253678198418) false = box19941_18_gram60_left := by decide +kernel

private def box19941_18_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram60_run0 0 0 3 11 (-149253678198418) true).map Grid.toRows)
private def box19941_18_gram60_right : Option (Grid 12) := box19941_18_gram60_rightRows.map Grid.ofRows
private theorem box19941_18_gram60_right_eq : splitChild? row19941Orientation.signs box19941_18_gram60_run0 0 0 3 11 (-149253678198418) true = box19941_18_gram60_right := by decide +kernel

private def box19941_18_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram60_left.bind (run row19941Orientation.signs 32 0xb640649886a7869487b3b07360526532a6b164b140b1b671b341502184b021306120321071bab6a761b460b4a8b380b3b0732153a6b164b1a3b153b143b1b671b731b031))).map Grid.toRows)
private def box19941_18_gram61_run0 : Option (Grid 12) := box19941_18_gram61_run0Rows.map Grid.ofRows
private theorem box19941_18_gram61_run0_eq : (box19941_18_gram60_left.bind (run row19941Orientation.signs 32 0xb640649886a7869487b3b07360526532a6b164b140b1b671b341502184b021306120321071bab6a761b460b4a8b380b3b0732153a6b164b1a3b153b143b1b671b731b031)) = box19941_18_gram61_run0 := by decide +kernel

private def box19941_18_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram61_run0.bind (run row19941Orientation.signs 2 0xb6406498))).map Grid.toRows)
private def box19941_18_gram61_run32 : Option (Grid 12) := box19941_18_gram61_run32Rows.map Grid.ofRows
private theorem box19941_18_gram61_run32_eq : (box19941_18_gram61_run0.bind (run row19941Orientation.signs 2 0xb6406498)) = box19941_18_gram61_run32 := by decide +kernel

private theorem box19941_18_gram61_run : box19941_18_gram60_left.bind (run row19941Orientation.signs 34 0xb640649886a7869487b3b07360526532a6b164b140b1b671b341502184b021306120321071bab6a761b460b4a8b380b3b0732153a6b164b1a3b153b143b1b671b731b031) = box19941_18_gram61_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0xb640649886a7869487b3b07360526532a6b164b140b1b671b341502184b021306120321071bab6a761b460b4a8b380b3b0732153a6b164b1a3b153b143b1b671b731b031 box19941_18_gram61_run0_eq (box19941_18_gram61_run32_eq)

def box19941_18_gram61 : Tree 12 := .close 34 0xb640649886a7869487b3b07360526532a6b164b140b1b671b341502184b021306120321071bab6a761b460b4a8b380b3b0732153a6b164b1a3b153b143b1b671b731b031
private theorem box19941_18_gram61_checked : box19941_18_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram60_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram61_run (by decide +kernel)

private def box19941_18_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram60_right.bind (run row19941Orientation.signs 11 0x61b48173605250b1b67184b063b860b487b381b3b073))).map Grid.toRows)
private def box19941_18_gram62_run0 : Option (Grid 12) := box19941_18_gram62_run0Rows.map Grid.ofRows
private theorem box19941_18_gram62_run0_eq : (box19941_18_gram60_right.bind (run row19941Orientation.signs 11 0x61b48173605250b1b67184b063b860b487b381b3b073)) = box19941_18_gram62_run0 := by decide +kernel

private theorem box19941_18_gram62_run : box19941_18_gram60_right.bind (run row19941Orientation.signs 11 0x61b48173605250b1b67184b063b860b487b381b3b073) = box19941_18_gram62_run0 :=
  box19941_18_gram62_run0_eq

private def box19941_18_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram62_run0 0 0 1 11 (52064300204485) false).map Grid.toRows)
private def box19941_18_gram62_left : Option (Grid 12) := box19941_18_gram62_leftRows.map Grid.ofRows
private theorem box19941_18_gram62_left_eq : splitChild? row19941Orientation.signs box19941_18_gram62_run0 0 0 1 11 (52064300204485) false = box19941_18_gram62_left := by decide +kernel

private def box19941_18_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram62_run0 0 0 1 11 (52064300204485) true).map Grid.toRows)
private def box19941_18_gram62_right : Option (Grid 12) := box19941_18_gram62_rightRows.map Grid.ofRows
private theorem box19941_18_gram62_right_eq : splitChild? row19941Orientation.signs box19941_18_gram62_run0 0 0 1 11 (52064300204485) true = box19941_18_gram62_right := by decide +kernel

private def box19941_18_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram62_left.bind (run row19941Orientation.signs 32 0x8094906292719761726161b0b68061b460b4869491849764b652b25184b064b0b6802130321074ba86942153b6526052653274b164b153b150b140b1b251b731b0316120))).map Grid.toRows)
private def box19941_18_gram63_run0 : Option (Grid 12) := box19941_18_gram63_run0Rows.map Grid.ofRows
private theorem box19941_18_gram63_run0_eq : (box19941_18_gram62_left.bind (run row19941Orientation.signs 32 0x8094906292719761726161b0b68061b460b4869491849764b652b25184b064b0b6802130321074ba86942153b6526052653274b164b153b150b140b1b251b731b0316120)) = box19941_18_gram63_run0 := by decide +kernel

private def box19941_18_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram63_run0.bind (run row19941Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box19941_18_gram63_run32 : Option (Grid 12) := box19941_18_gram63_run32Rows.map Grid.ofRows
private theorem box19941_18_gram63_run32_eq : (box19941_18_gram63_run0.bind (run row19941Orientation.signs 2 0x80949062)) = box19941_18_gram63_run32 := by decide +kernel

private theorem box19941_18_gram63_run : box19941_18_gram62_left.bind (run row19941Orientation.signs 34 0x8094906292719761726161b0b68061b460b4869491849764b652b25184b064b0b6802130321074ba86942153b6526052653274b164b153b150b140b1b251b731b0316120) = box19941_18_gram63_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x8094906292719761726161b0b68061b460b4869491849764b652b25184b064b0b6802130321074ba86942153b6526052653274b164b153b150b140b1b251b731b0316120 box19941_18_gram63_run0_eq (box19941_18_gram63_run32_eq)

def box19941_18_gram63 : Tree 12 := .close 34 0x8094906292719761726161b0b68061b460b4869491849764b652b25184b064b0b6802130321074ba86942153b6526052653274b164b153b150b140b1b251b731b0316120
private theorem box19941_18_gram63_checked : box19941_18_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram62_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram63_run (by decide +kernel)

private def box19941_18_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram62_right.bind (run row19941Orientation.signs 24 0x8094906292719761726161b0b68061b460b486949184976484b064b074ba6052653274b150b140b1b671b731b0316120))).map Grid.toRows)
private def box19941_18_gram64_run0 : Option (Grid 12) := box19941_18_gram64_run0Rows.map Grid.ofRows
private theorem box19941_18_gram64_run0_eq : (box19941_18_gram62_right.bind (run row19941Orientation.signs 24 0x8094906292719761726161b0b68061b460b486949184976484b064b074ba6052653274b150b140b1b671b731b0316120)) = box19941_18_gram64_run0 := by decide +kernel

private theorem box19941_18_gram64_run : box19941_18_gram62_right.bind (run row19941Orientation.signs 24 0x8094906292719761726161b0b68061b460b486949184976484b064b074ba6052653274b150b140b1b671b731b0316120) = box19941_18_gram64_run0 :=
  box19941_18_gram64_run0_eq

def box19941_18_gram64 : Tree 12 := .close 24 0x8094906292719761726161b0b68061b460b486949184976484b064b074ba6052653274b150b140b1b671b731b0316120
private theorem box19941_18_gram64_checked : box19941_18_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram62_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram64_run (by decide +kernel)

def box19941_18_gram62 : Tree 12 := .split 11 0x61b48173605250b1b67184b063b860b487b381b3b073 1 11 (52064300204485) box19941_18_gram63 box19941_18_gram64
private theorem box19941_18_gram62_checked : box19941_18_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram60_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram62_run box19941_18_gram62_left_eq box19941_18_gram62_right_eq box19941_18_gram63_checked box19941_18_gram64_checked

def box19941_18_gram60 : Tree 12 := .split 21 0xb341612061b460b4b073605264b143b170b150b140b1b671b341612071baa1b460b4b07343b170b140b1 3 11 (-149253678198418) box19941_18_gram61 box19941_18_gram62
private theorem box19941_18_gram60_checked : box19941_18_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram54_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram60_run box19941_18_gram60_left_eq box19941_18_gram60_right_eq box19941_18_gram61_checked box19941_18_gram62_checked

def box19941_18_gram54 : Tree 12 := .split 6 0x65b2b652b671b251b731b031 4 11 (34816164198942) box19941_18_gram55 box19941_18_gram60
private theorem box19941_18_gram54_checked : box19941_18_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram53_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram54_run box19941_18_gram54_left_eq box19941_18_gram54_right_eq box19941_18_gram55_checked box19941_18_gram60_checked

private def box19941_18_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram53_right.bind (run row19941Orientation.signs 32 0x80949062605240b192318031502184b02130321093b860b4918481b38173b07321535362b652b671b251b341803184b064b043b0b94021306120321087b381b38173b073215353629062605250b140b1b34192319031803143b02130321060b4918487b381b3b07321535362b652b671b251b34184b064b043b021306120321060b4718381732153605264b150b140b12130321087b381b3b073215365b2b65253b170b1b671b251b341b731b031))).map Grid.toRows)
private def box19941_18_gram65_run0 : Option (Grid 12) := box19941_18_gram65_run0Rows.map Grid.ofRows
private theorem box19941_18_gram65_run0_eq : (box19941_18_gram53_right.bind (run row19941Orientation.signs 32 0x80949062605240b192318031502184b02130321093b860b4918481b38173b07321535362b652b671b251b341803184b064b043b0b94021306120321087b381b38173b073215353629062605250b140b1b34192319031803143b02130321060b4918487b381b3b07321535362b652b671b251b34184b064b043b021306120321060b4718381732153605264b150b140b12130321087b381b3b073215365b2b65253b170b1b671b251b341b731b031)) = box19941_18_gram65_run0 := by decide +kernel

private def box19941_18_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram65_run0.bind (run row19941Orientation.signs 32 0x80949062605240b192318031502184b02130321093b860b4918481b38173b07321535362b652b671b251b341803184b064b043b0b94021306120321087b381b38173b073215353629062605250b140b1b34192319031803143b02130321060b4918487b381b3b07321535362b652))).map Grid.toRows)
private def box19941_18_gram65_run32 : Option (Grid 12) := box19941_18_gram65_run32Rows.map Grid.ofRows
private theorem box19941_18_gram65_run32_eq : (box19941_18_gram65_run0.bind (run row19941Orientation.signs 32 0x80949062605240b192318031502184b02130321093b860b4918481b38173b07321535362b652b671b251b341803184b064b043b0b94021306120321087b381b38173b073215353629062605250b140b1b34192319031803143b02130321060b4918487b381b3b07321535362b652)) = box19941_18_gram65_run32 := by decide +kernel

private def box19941_18_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram65_run32.bind (run row19941Orientation.signs 23 0x80949062605240b192318031502184b02130321093b860b4918481b38173b07321535362b652b671b251b3418031))).map Grid.toRows)
private def box19941_18_gram65_run64 : Option (Grid 12) := box19941_18_gram65_run64Rows.map Grid.ofRows
private theorem box19941_18_gram65_run64_eq : (box19941_18_gram65_run32.bind (run row19941Orientation.signs 23 0x80949062605240b192318031502184b02130321093b860b4918481b38173b07321535362b652b671b251b3418031)) = box19941_18_gram65_run64 := by decide +kernel

private theorem box19941_18_gram65_run : box19941_18_gram53_right.bind (run row19941Orientation.signs 87 0x80949062605240b192318031502184b02130321093b860b4918481b38173b07321535362b652b671b251b341803184b064b043b0b94021306120321087b381b38173b073215353629062605250b140b1b34192319031803143b02130321060b4918487b381b3b07321535362b652b671b251b34184b064b043b021306120321060b4718381732153605264b150b140b12130321087b381b3b073215365b2b65253b170b1b671b251b341b731b031) = box19941_18_gram65_run64 :=
  run_from_eq row19941Orientation.signs 32 55 0x80949062605240b192318031502184b02130321093b860b4918481b38173b07321535362b652b671b251b341803184b064b043b0b94021306120321087b381b38173b073215353629062605250b140b1b34192319031803143b02130321060b4918487b381b3b07321535362b652b671b251b34184b064b043b021306120321060b4718381732153605264b150b140b12130321087b381b3b073215365b2b65253b170b1b671b251b341b731b031 box19941_18_gram65_run0_eq (run_from_eq row19941Orientation.signs 32 23 0x80949062605240b192318031502184b02130321093b860b4918481b38173b07321535362b652b671b251b341803184b064b043b0b94021306120321087b381b38173b073215353629062605250b140b1b34192319031803143b02130321060b4918487b381b3b07321535362b652 box19941_18_gram65_run32_eq (box19941_18_gram65_run64_eq))

def box19941_18_gram65 : Tree 12 := .close 87 0x80949062605240b192318031502184b02130321093b860b4918481b38173b07321535362b652b671b251b341803184b064b043b0b94021306120321087b381b38173b073215353629062605250b140b1b34192319031803143b02130321060b4918487b381b3b07321535362b652b671b251b34184b064b043b021306120321060b4718381732153605264b150b140b12130321087b381b3b073215365b2b65253b170b1b671b251b341b731b031
private theorem box19941_18_gram65_checked : box19941_18_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram53_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram65_run (by decide +kernel)

def box19941_18_gram53 : Tree 12 := .split 1 0x4371 1 11 (57813678873000) box19941_18_gram54 box19941_18_gram65
private theorem box19941_18_gram53_checked : box19941_18_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram52_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram53_run box19941_18_gram53_left_eq box19941_18_gram53_right_eq box19941_18_gram54_checked box19941_18_gram65_checked

private def box19941_18_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram52_right.bind (run row19941Orientation.signs 4 0xb073703171baa1b4))).map Grid.toRows)
private def box19941_18_gram66_run0 : Option (Grid 12) := box19941_18_gram66_run0Rows.map Grid.ofRows
private theorem box19941_18_gram66_run0_eq : (box19941_18_gram52_right.bind (run row19941Orientation.signs 4 0xb073703171baa1b4)) = box19941_18_gram66_run0 := by decide +kernel

private theorem box19941_18_gram66_run : box19941_18_gram52_right.bind (run row19941Orientation.signs 4 0xb073703171baa1b4) = box19941_18_gram66_run0 :=
  box19941_18_gram66_run0_eq

private def box19941_18_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram66_run0 0 0 1 11 (57813678873000) false).map Grid.toRows)
private def box19941_18_gram66_left : Option (Grid 12) := box19941_18_gram66_leftRows.map Grid.ofRows
private theorem box19941_18_gram66_left_eq : splitChild? row19941Orientation.signs box19941_18_gram66_run0 0 0 1 11 (57813678873000) false = box19941_18_gram66_left := by decide +kernel

private def box19941_18_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram66_run0 0 0 1 11 (57813678873000) true).map Grid.toRows)
private def box19941_18_gram66_right : Option (Grid 12) := box19941_18_gram66_rightRows.map Grid.ofRows
private theorem box19941_18_gram66_right_eq : splitChild? row19941Orientation.signs box19941_18_gram66_run0 0 0 1 11 (57813678873000) true = box19941_18_gram66_right := by decide +kernel

private def box19941_18_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram66_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_18_gram67_run0 : Option (Grid 12) := box19941_18_gram67_run0Rows.map Grid.ofRows
private theorem box19941_18_gram67_run0_eq : (box19941_18_gram66_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_18_gram67_run0 := by decide +kernel

private theorem box19941_18_gram67_run : box19941_18_gram66_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_18_gram67_run0 :=
  box19941_18_gram67_run0_eq

private def box19941_18_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram67_run0 0 0 4 11 (57813678873000) false).map Grid.toRows)
private def box19941_18_gram67_left : Option (Grid 12) := box19941_18_gram67_leftRows.map Grid.ofRows
private theorem box19941_18_gram67_left_eq : splitChild? row19941Orientation.signs box19941_18_gram67_run0 0 0 4 11 (57813678873000) false = box19941_18_gram67_left := by decide +kernel

private def box19941_18_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram67_run0 0 0 4 11 (57813678873000) true).map Grid.toRows)
private def box19941_18_gram67_right : Option (Grid 12) := box19941_18_gram67_rightRows.map Grid.ofRows
private theorem box19941_18_gram67_right_eq : splitChild? row19941Orientation.signs box19941_18_gram67_run0 0 0 4 11 (57813678873000) true = box19941_18_gram67_right := by decide +kernel

private def box19941_18_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram67_left.bind (run row19941Orientation.signs 17 0xa7b1b7a1b74171bab1a7b7a474b1b74174bab7a474b1b74174ba71baa1b4b7a474b1))).map Grid.toRows)
private def box19941_18_gram68_run0 : Option (Grid 12) := box19941_18_gram68_run0Rows.map Grid.ofRows
private theorem box19941_18_gram68_run0_eq : (box19941_18_gram67_left.bind (run row19941Orientation.signs 17 0xa7b1b7a1b74171bab1a7b7a474b1b74174bab7a474b1b74174ba71baa1b4b7a474b1)) = box19941_18_gram68_run0 := by decide +kernel

private theorem box19941_18_gram68_run : box19941_18_gram67_left.bind (run row19941Orientation.signs 17 0xa7b1b7a1b74171bab1a7b7a474b1b74174bab7a474b1b74174ba71baa1b4b7a474b1) = box19941_18_gram68_run0 :=
  box19941_18_gram68_run0_eq

def box19941_18_gram68 : Tree 12 := .close 17 0xa7b1b7a1b74171bab1a7b7a474b1b74174bab7a474b1b74174ba71baa1b4b7a474b1
private theorem box19941_18_gram68_checked : box19941_18_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram67_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram68_run (by decide +kernel)

private def box19941_18_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram67_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4))).map Grid.toRows)
private def box19941_18_gram69_run0 : Option (Grid 12) := box19941_18_gram69_run0Rows.map Grid.ofRows
private theorem box19941_18_gram69_run0_eq : (box19941_18_gram67_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4)) = box19941_18_gram69_run0 := by decide +kernel

private theorem box19941_18_gram69_run : box19941_18_gram67_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4) = box19941_18_gram69_run0 :=
  box19941_18_gram69_run0_eq

def box19941_18_gram69 : Tree 12 := .close 2 0xb1a7a1b4
private theorem box19941_18_gram69_checked : box19941_18_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram67_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram69_run (by decide +kernel)

def box19941_18_gram67 : Tree 12 := .split 2 0x74bab731 4 11 (57813678873000) box19941_18_gram68 box19941_18_gram69
private theorem box19941_18_gram67_checked : box19941_18_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram66_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram67_run box19941_18_gram67_left_eq box19941_18_gram67_right_eq box19941_18_gram68_checked box19941_18_gram69_checked

private def box19941_18_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram66_right.bind (run row19941Orientation.signs 32 0x80949062605292719761726184b0213061b460b491749764807364b150b140b1b67161203210b6a761b460b49184a67487b381b3b07321536052653264b150b140b1b341703184b0213063206120321074ba71baa1b461b460b4b0732153b652605274b164b153b143b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_18_gram70_run0 : Option (Grid 12) := box19941_18_gram70_run0Rows.map Grid.ofRows
private theorem box19941_18_gram70_run0_eq : (box19941_18_gram66_right.bind (run row19941Orientation.signs 32 0x80949062605292719761726184b0213061b460b491749764807364b150b140b1b67161203210b6a761b460b49184a67487b381b3b07321536052653264b150b140b1b341703184b0213063206120321074ba71baa1b461b460b4b0732153b652605274b164b153b143b150b140b1b671b251b731b031)) = box19941_18_gram70_run0 := by decide +kernel

private def box19941_18_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram70_run0.bind (run row19941Orientation.signs 27 0x80949062605292719761726184b0213061b460b491749764807364b150b140b1b67161203210b6a761b460b49184a67487b381b3b073))).map Grid.toRows)
private def box19941_18_gram70_run32 : Option (Grid 12) := box19941_18_gram70_run32Rows.map Grid.ofRows
private theorem box19941_18_gram70_run32_eq : (box19941_18_gram70_run0.bind (run row19941Orientation.signs 27 0x80949062605292719761726184b0213061b460b491749764807364b150b140b1b67161203210b6a761b460b49184a67487b381b3b073)) = box19941_18_gram70_run32 := by decide +kernel

private theorem box19941_18_gram70_run : box19941_18_gram66_right.bind (run row19941Orientation.signs 59 0x80949062605292719761726184b0213061b460b491749764807364b150b140b1b67161203210b6a761b460b49184a67487b381b3b07321536052653264b150b140b1b341703184b0213063206120321074ba71baa1b461b460b4b0732153b652605274b164b153b143b150b140b1b671b251b731b031) = box19941_18_gram70_run32 :=
  run_from_eq row19941Orientation.signs 32 27 0x80949062605292719761726184b0213061b460b491749764807364b150b140b1b67161203210b6a761b460b49184a67487b381b3b07321536052653264b150b140b1b341703184b0213063206120321074ba71baa1b461b460b4b0732153b652605274b164b153b143b150b140b1b671b251b731b031 box19941_18_gram70_run0_eq (box19941_18_gram70_run32_eq)

def box19941_18_gram70 : Tree 12 := .close 59 0x80949062605292719761726184b0213061b460b491749764807364b150b140b1b67161203210b6a761b460b49184a67487b381b3b07321536052653264b150b140b1b341703184b0213063206120321074ba71baa1b461b460b4b0732153b652605274b164b153b143b150b140b1b671b251b731b031
private theorem box19941_18_gram70_checked : box19941_18_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram66_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram70_run (by decide +kernel)

def box19941_18_gram66 : Tree 12 := .split 4 0xb073703171baa1b4 1 11 (57813678873000) box19941_18_gram67 box19941_18_gram70
private theorem box19941_18_gram66_checked : box19941_18_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram52_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram66_run box19941_18_gram66_left_eq box19941_18_gram66_right_eq box19941_18_gram67_checked box19941_18_gram70_checked

def box19941_18_gram52 : Tree 12 := .split 7 0xb0737081817393b887b381b3b731 4 11 (46314921535971) box19941_18_gram53 box19941_18_gram66
theorem box19941_18_gram52_checked : box19941_18_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram51_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram52_run box19941_18_gram52_left_eq box19941_18_gram52_right_eq box19941_18_gram53_checked box19941_18_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
