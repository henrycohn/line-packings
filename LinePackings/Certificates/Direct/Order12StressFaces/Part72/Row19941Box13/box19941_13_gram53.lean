module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.Bounds

/-! # Gram checks for row 19941 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram17_right.bind (run row19941Orientation.signs 1 0xb652))).map Grid.toRows)
private def box19941_13_gram53_run0 : Option (Grid 12) := box19941_13_gram53_run0Rows.map Grid.ofRows
private theorem box19941_13_gram53_run0_eq : (box19941_13_gram17_right.bind (run row19941Orientation.signs 1 0xb652)) = box19941_13_gram53_run0 := by decide +kernel

private theorem box19941_13_gram53_run : box19941_13_gram17_right.bind (run row19941Orientation.signs 1 0xb652) = box19941_13_gram53_run0 :=
  box19941_13_gram53_run0_eq

private def box19941_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram53_run0 0 0 3 11 (-136710626180801) false).map Grid.toRows)
private def box19941_13_gram53_left : Option (Grid 12) := box19941_13_gram53_leftRows.map Grid.ofRows
private theorem box19941_13_gram53_left_eq : splitChild? row19941Orientation.signs box19941_13_gram53_run0 0 0 3 11 (-136710626180801) false = box19941_13_gram53_left := by decide +kernel

private def box19941_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram53_run0 0 0 3 11 (-136710626180801) true).map Grid.toRows)
private def box19941_13_gram53_right : Option (Grid 12) := box19941_13_gram53_rightRows.map Grid.ofRows
private theorem box19941_13_gram53_right_eq : splitChild? row19941Orientation.signs box19941_13_gram53_run0 0 0 3 11 (-136710626180801) true = box19941_13_gram53_right := by decide +kernel

private def box19941_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram53_left.bind (run row19941Orientation.signs 6 0x7081817393b887b381b3b731))).map Grid.toRows)
private def box19941_13_gram54_run0 : Option (Grid 12) := box19941_13_gram54_run0Rows.map Grid.ofRows
private theorem box19941_13_gram54_run0_eq : (box19941_13_gram53_left.bind (run row19941Orientation.signs 6 0x7081817393b887b381b3b731)) = box19941_13_gram54_run0 := by decide +kernel

private theorem box19941_13_gram54_run : box19941_13_gram53_left.bind (run row19941Orientation.signs 6 0x7081817393b887b381b3b731) = box19941_13_gram54_run0 :=
  box19941_13_gram54_run0_eq

private def box19941_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram54_run0 0 0 4 11 (43826215105809) false).map Grid.toRows)
private def box19941_13_gram54_left : Option (Grid 12) := box19941_13_gram54_leftRows.map Grid.ofRows
private theorem box19941_13_gram54_left_eq : splitChild? row19941Orientation.signs box19941_13_gram54_run0 0 0 4 11 (43826215105809) false = box19941_13_gram54_left := by decide +kernel

private def box19941_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram54_run0 0 0 4 11 (43826215105809) true).map Grid.toRows)
private def box19941_13_gram54_right : Option (Grid 12) := box19941_13_gram54_rightRows.map Grid.ofRows
private theorem box19941_13_gram54_right_eq : splitChild? row19941Orientation.signs box19941_13_gram54_run0 0 0 4 11 (43826215105809) true = box19941_13_gram54_right := by decide +kernel

private theorem box19941_13_gram55_run : box19941_13_gram54_left.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram54_left :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram54_left

private def box19941_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram54_left 0 0 1 11 (55436766490183) false).map Grid.toRows)
private def box19941_13_gram55_left : Option (Grid 12) := box19941_13_gram55_leftRows.map Grid.ofRows
private theorem box19941_13_gram55_left_eq : splitChild? row19941Orientation.signs box19941_13_gram54_left 0 0 1 11 (55436766490183) false = box19941_13_gram55_left := by decide +kernel

private def box19941_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram54_left 0 0 1 11 (55436766490183) true).map Grid.toRows)
private def box19941_13_gram55_right : Option (Grid 12) := box19941_13_gram55_rightRows.map Grid.ofRows
private theorem box19941_13_gram55_right_eq : splitChild? row19941Orientation.signs box19941_13_gram54_left 0 0 1 11 (55436766490183) true = box19941_13_gram55_right := by decide +kernel

private def box19941_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram55_left.bind (run row19941Orientation.signs 10 0x40b1b07370b1b07370b1b073b652b251b731b031))).map Grid.toRows)
private def box19941_13_gram56_run0 : Option (Grid 12) := box19941_13_gram56_run0Rows.map Grid.ofRows
private theorem box19941_13_gram56_run0_eq : (box19941_13_gram55_left.bind (run row19941Orientation.signs 10 0x40b1b07370b1b07370b1b073b652b251b731b031)) = box19941_13_gram56_run0 := by decide +kernel

private theorem box19941_13_gram56_run : box19941_13_gram55_left.bind (run row19941Orientation.signs 10 0x40b1b07370b1b07370b1b073b652b251b731b031) = box19941_13_gram56_run0 :=
  box19941_13_gram56_run0_eq

private def box19941_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram56_run0 0 0 3 11 (-148321177565175) false).map Grid.toRows)
private def box19941_13_gram56_left : Option (Grid 12) := box19941_13_gram56_leftRows.map Grid.ofRows
private theorem box19941_13_gram56_left_eq : splitChild? row19941Orientation.signs box19941_13_gram56_run0 0 0 3 11 (-148321177565175) false = box19941_13_gram56_left := by decide +kernel

private def box19941_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram56_run0 0 0 3 11 (-148321177565175) true).map Grid.toRows)
private def box19941_13_gram56_right : Option (Grid 12) := box19941_13_gram56_rightRows.map Grid.ofRows
private theorem box19941_13_gram56_right_eq : splitChild? row19941Orientation.signs box19941_13_gram56_run0 0 0 3 11 (-148321177565175) true = box19941_13_gram56_right := by decide +kernel

private def box19941_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram56_left.bind (run row19941Orientation.signs 32 0x30b8809490629231803184b02130321060b4918481732153b6526052653264b150b140b1b671b25184b021306120321093b860b487b381b3b073215353b170b1b671b731b031))).map Grid.toRows)
private def box19941_13_gram57_run0 : Option (Grid 12) := box19941_13_gram57_run0Rows.map Grid.ofRows
private theorem box19941_13_gram57_run0_eq : (box19941_13_gram56_left.bind (run row19941Orientation.signs 32 0x30b8809490629231803184b02130321060b4918481732153b6526052653264b150b140b1b671b25184b021306120321093b860b487b381b3b073215353b170b1b671b731b031)) = box19941_13_gram57_run0 := by decide +kernel

private def box19941_13_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram57_run0.bind (run row19941Orientation.signs 3 0x30b880949062))).map Grid.toRows)
private def box19941_13_gram57_run32 : Option (Grid 12) := box19941_13_gram57_run32Rows.map Grid.ofRows
private theorem box19941_13_gram57_run32_eq : (box19941_13_gram57_run0.bind (run row19941Orientation.signs 3 0x30b880949062)) = box19941_13_gram57_run32 := by decide +kernel

private theorem box19941_13_gram57_run : box19941_13_gram56_left.bind (run row19941Orientation.signs 35 0x30b8809490629231803184b02130321060b4918481732153b6526052653264b150b140b1b671b25184b021306120321093b860b487b381b3b073215353b170b1b671b731b031) = box19941_13_gram57_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x30b8809490629231803184b02130321060b4918481732153b6526052653264b150b140b1b671b25184b021306120321093b860b487b381b3b073215353b170b1b671b731b031 box19941_13_gram57_run0_eq (box19941_13_gram57_run32_eq)

def box19941_13_gram57 : Tree 12 := .close 35 0x30b8809490629231803184b02130321060b4918481732153b6526052653264b150b140b1b671b25184b021306120321093b860b487b381b3b073215353b170b1b671b731b031
private theorem box19941_13_gram57_checked : box19941_13_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram56_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram57_run (by decide +kernel)

private def box19941_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram56_right.bind (run row19941Orientation.signs 21 0xb671612060b4b67161206052653250b140b1632060b471838173b073605270b150b1b67187b381b3b073))).map Grid.toRows)
private def box19941_13_gram58_run0 : Option (Grid 12) := box19941_13_gram58_run0Rows.map Grid.ofRows
private theorem box19941_13_gram58_run0_eq : (box19941_13_gram56_right.bind (run row19941Orientation.signs 21 0xb671612060b4b67161206052653250b140b1632060b471838173b073605270b150b1b67187b381b3b073)) = box19941_13_gram58_run0 := by decide +kernel

private theorem box19941_13_gram58_run : box19941_13_gram56_right.bind (run row19941Orientation.signs 21 0xb671612060b4b67161206052653250b140b1632060b471838173b073605270b150b1b67187b381b3b073) = box19941_13_gram58_run0 :=
  box19941_13_gram58_run0_eq

private def box19941_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram58_run0 0 0 4 11 (32215663721435) false).map Grid.toRows)
private def box19941_13_gram58_left : Option (Grid 12) := box19941_13_gram58_leftRows.map Grid.ofRows
private theorem box19941_13_gram58_left_eq : splitChild? row19941Orientation.signs box19941_13_gram58_run0 0 0 4 11 (32215663721435) false = box19941_13_gram58_left := by decide +kernel

private def box19941_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram58_run0 0 0 4 11 (32215663721435) true).map Grid.toRows)
private def box19941_13_gram58_right : Option (Grid 12) := box19941_13_gram58_rightRows.map Grid.ofRows
private theorem box19941_13_gram58_right_eq : splitChild? row19941Orientation.signs box19941_13_gram58_run0 0 0 4 11 (32215663721435) true = box19941_13_gram58_right := by decide +kernel

private def box19941_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram58_left.bind (run row19941Orientation.signs 20 0x80949062923193b860b4b680b94090629231903160b48694918484b064b0b671b0515062612060b4))).map Grid.toRows)
private def box19941_13_gram59_run0 : Option (Grid 12) := box19941_13_gram59_run0Rows.map Grid.ofRows
private theorem box19941_13_gram59_run0_eq : (box19941_13_gram58_left.bind (run row19941Orientation.signs 20 0x80949062923193b860b4b680b94090629231903160b48694918484b064b0b671b0515062612060b4)) = box19941_13_gram59_run0 := by decide +kernel

private theorem box19941_13_gram59_run : box19941_13_gram58_left.bind (run row19941Orientation.signs 20 0x80949062923193b860b4b680b94090629231903160b48694918484b064b0b671b0515062612060b4) = box19941_13_gram59_run0 :=
  box19941_13_gram59_run0_eq

def box19941_13_gram59 : Tree 12 := .close 20 0x80949062923193b860b4b680b94090629231903160b48694918484b064b0b671b0515062612060b4
private theorem box19941_13_gram59_checked : box19941_13_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram58_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram59_run (by decide +kernel)

private def box19941_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram58_right.bind (run row19941Orientation.signs 3 0x61b464b184b0))).map Grid.toRows)
private def box19941_13_gram60_run0 : Option (Grid 12) := box19941_13_gram60_run0Rows.map Grid.ofRows
private theorem box19941_13_gram60_run0_eq : (box19941_13_gram58_right.bind (run row19941Orientation.signs 3 0x61b464b184b0)) = box19941_13_gram60_run0 := by decide +kernel

private theorem box19941_13_gram60_run : box19941_13_gram58_right.bind (run row19941Orientation.signs 3 0x61b464b184b0) = box19941_13_gram60_run0 :=
  box19941_13_gram60_run0_eq

private def box19941_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram60_run0 0 0 1 11 (49631490797996) false).map Grid.toRows)
private def box19941_13_gram60_left : Option (Grid 12) := box19941_13_gram60_leftRows.map Grid.ofRows
private theorem box19941_13_gram60_left_eq : splitChild? row19941Orientation.signs box19941_13_gram60_run0 0 0 1 11 (49631490797996) false = box19941_13_gram60_left := by decide +kernel

private def box19941_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram60_run0 0 0 1 11 (49631490797996) true).map Grid.toRows)
private def box19941_13_gram60_right : Option (Grid 12) := box19941_13_gram60_rightRows.map Grid.ofRows
private theorem box19941_13_gram60_right_eq : splitChild? row19941Orientation.signs box19941_13_gram60_run0 0 0 1 11 (49631490797996) true = box19941_13_gram60_right := by decide +kernel

private def box19941_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram60_left.bind (run row19941Orientation.signs 10 0xb680b6408694b652605264b150b140b1b251b031))).map Grid.toRows)
private def box19941_13_gram61_run0 : Option (Grid 12) := box19941_13_gram61_run0Rows.map Grid.ofRows
private theorem box19941_13_gram61_run0_eq : (box19941_13_gram60_left.bind (run row19941Orientation.signs 10 0xb680b6408694b652605264b150b140b1b251b031)) = box19941_13_gram61_run0 := by decide +kernel

private theorem box19941_13_gram61_run : box19941_13_gram60_left.bind (run row19941Orientation.signs 10 0xb680b6408694b652605264b150b140b1b251b031) = box19941_13_gram61_run0 :=
  box19941_13_gram61_run0_eq

def box19941_13_gram61 : Tree 12 := .close 10 0xb680b6408694b652605264b150b140b1b251b031
private theorem box19941_13_gram61_checked : box19941_13_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram60_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram61_run (by decide +kernel)

private def box19941_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram60_right.bind (run row19941Orientation.signs 21 0x809490629271976172619184976484b064b061b0b68074ba61b460b4869474b164b140b1b671b731b031))).map Grid.toRows)
private def box19941_13_gram62_run0 : Option (Grid 12) := box19941_13_gram62_run0Rows.map Grid.ofRows
private theorem box19941_13_gram62_run0_eq : (box19941_13_gram60_right.bind (run row19941Orientation.signs 21 0x809490629271976172619184976484b064b061b0b68074ba61b460b4869474b164b140b1b671b731b031)) = box19941_13_gram62_run0 := by decide +kernel

private theorem box19941_13_gram62_run : box19941_13_gram60_right.bind (run row19941Orientation.signs 21 0x809490629271976172619184976484b064b061b0b68074ba61b460b4869474b164b140b1b671b731b031) = box19941_13_gram62_run0 :=
  box19941_13_gram62_run0_eq

def box19941_13_gram62 : Tree 12 := .close 21 0x809490629271976172619184976484b064b061b0b68074ba61b460b4869474b164b140b1b671b731b031
private theorem box19941_13_gram62_checked : box19941_13_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram60_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram62_run (by decide +kernel)

def box19941_13_gram60 : Tree 12 := .split 3 0x61b464b184b0 1 11 (49631490797996) box19941_13_gram61 box19941_13_gram62
private theorem box19941_13_gram60_checked : box19941_13_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram58_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram60_run box19941_13_gram60_left_eq box19941_13_gram60_right_eq box19941_13_gram61_checked box19941_13_gram62_checked

def box19941_13_gram58 : Tree 12 := .split 21 0xb671612060b4b67161206052653250b140b1632060b471838173b073605270b150b1b67187b381b3b073 4 11 (32215663721435) box19941_13_gram59 box19941_13_gram60
private theorem box19941_13_gram58_checked : box19941_13_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram58_run box19941_13_gram58_left_eq box19941_13_gram58_right_eq box19941_13_gram59_checked box19941_13_gram60_checked

def box19941_13_gram56 : Tree 12 := .split 10 0x40b1b07370b1b07370b1b073b652b251b731b031 3 11 (-148321177565175) box19941_13_gram57 box19941_13_gram58
private theorem box19941_13_gram56_checked : box19941_13_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram55_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram56_run box19941_13_gram56_left_eq box19941_13_gram56_right_eq box19941_13_gram57_checked box19941_13_gram58_checked

private def box19941_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram55_right.bind (run row19941Orientation.signs 16 0x87b381b3b073b3414371718370b181b3b07365b2b65274b1b671b251b731b031))).map Grid.toRows)
private def box19941_13_gram63_run0 : Option (Grid 12) := box19941_13_gram63_run0Rows.map Grid.ofRows
private theorem box19941_13_gram63_run0_eq : (box19941_13_gram55_right.bind (run row19941Orientation.signs 16 0x87b381b3b073b3414371718370b181b3b07365b2b65274b1b671b251b731b031)) = box19941_13_gram63_run0 := by decide +kernel

private theorem box19941_13_gram63_run : box19941_13_gram55_right.bind (run row19941Orientation.signs 16 0x87b381b3b073b3414371718370b181b3b07365b2b65274b1b671b251b731b031) = box19941_13_gram63_run0 :=
  box19941_13_gram63_run0_eq

private def box19941_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram63_run0 0 0 4 11 (32215663721435) false).map Grid.toRows)
private def box19941_13_gram63_left : Option (Grid 12) := box19941_13_gram63_leftRows.map Grid.ofRows
private theorem box19941_13_gram63_left_eq : splitChild? row19941Orientation.signs box19941_13_gram63_run0 0 0 4 11 (32215663721435) false = box19941_13_gram63_left := by decide +kernel

private def box19941_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram63_run0 0 0 4 11 (32215663721435) true).map Grid.toRows)
private def box19941_13_gram63_right : Option (Grid 12) := box19941_13_gram63_rightRows.map Grid.ofRows
private theorem box19941_13_gram63_right_eq : splitChild? row19941Orientation.signs box19941_13_gram63_run0 0 0 4 11 (32215663721435) true = box19941_13_gram63_right := by decide +kernel

private def box19941_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram63_left.bind (run row19941Orientation.signs 32 0xb84184b084908130809481739062605250b140b19231903193b860b4918487b384b064b0b940b6a7b0739062605250b140b1b671a671b3419231612060b4918481b38173b07340b1b6714371b34184b064b06120b6a760b487b37183b073605250b140b1b671a6714371b3416120b6a760b487b381b37183b073605250b140b1b671a6714371b341903164b06120b6a760b4918487b381b37183b073b671a6714371b341612074ba43baa3b4a1b460b487b381b37183b073605243b150b140b1b34184b064b0))).map Grid.toRows)
private def box19941_13_gram64_run0 : Option (Grid 12) := box19941_13_gram64_run0Rows.map Grid.ofRows
private theorem box19941_13_gram64_run0_eq : (box19941_13_gram63_left.bind (run row19941Orientation.signs 32 0xb84184b084908130809481739062605250b140b19231903193b860b4918487b384b064b0b940b6a7b0739062605250b140b1b671a671b3419231612060b4918481b38173b07340b1b6714371b34184b064b06120b6a760b487b37183b073605250b140b1b671a6714371b3416120b6a760b487b381b37183b073605250b140b1b671a6714371b341903164b06120b6a760b4918487b381b37183b073b671a6714371b341612074ba43baa3b4a1b460b487b381b37183b073605243b150b140b1b34184b064b0)) = box19941_13_gram64_run0 := by decide +kernel

private def box19941_13_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram64_run0.bind (run row19941Orientation.signs 32 0xb84184b084908130809481739062605250b140b19231903193b860b4918487b384b064b0b940b6a7b0739062605250b140b1b671a671b3419231612060b4918481b38173b07340b1b6714371b34184b064b06120b6a760b487b37183b073605250b140b1b671a6714371b3416120b6a760b487b381b37183b073605250b140b1b671a6714371))).map Grid.toRows)
private def box19941_13_gram64_run32 : Option (Grid 12) := box19941_13_gram64_run32Rows.map Grid.ofRows
private theorem box19941_13_gram64_run32_eq : (box19941_13_gram64_run0.bind (run row19941Orientation.signs 32 0xb84184b084908130809481739062605250b140b19231903193b860b4918487b384b064b0b940b6a7b0739062605250b140b1b671a671b3419231612060b4918481b38173b07340b1b6714371b34184b064b06120b6a760b487b37183b073605250b140b1b671a6714371b3416120b6a760b487b381b37183b073605250b140b1b671a6714371)) = box19941_13_gram64_run32 := by decide +kernel

private def box19941_13_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram64_run32.bind (run row19941Orientation.signs 32 0xb84184b084908130809481739062605250b140b19231903193b860b4918487b384b064b0b940b6a7b0739062605250b140b1b671a671b3419231612060b4918481b38173b073))).map Grid.toRows)
private def box19941_13_gram64_run64 : Option (Grid 12) := box19941_13_gram64_run64Rows.map Grid.ofRows
private theorem box19941_13_gram64_run64_eq : (box19941_13_gram64_run32.bind (run row19941Orientation.signs 32 0xb84184b084908130809481739062605250b140b19231903193b860b4918487b384b064b0b940b6a7b0739062605250b140b1b671a671b3419231612060b4918481b38173b073)) = box19941_13_gram64_run64 := by decide +kernel

private def box19941_13_gram64_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram64_run64.bind (run row19941Orientation.signs 3 0xb84184b08490))).map Grid.toRows)
private def box19941_13_gram64_run96 : Option (Grid 12) := box19941_13_gram64_run96Rows.map Grid.ofRows
private theorem box19941_13_gram64_run96_eq : (box19941_13_gram64_run64.bind (run row19941Orientation.signs 3 0xb84184b08490)) = box19941_13_gram64_run96 := by decide +kernel

private theorem box19941_13_gram64_run : box19941_13_gram63_left.bind (run row19941Orientation.signs 99 0xb84184b084908130809481739062605250b140b19231903193b860b4918487b384b064b0b940b6a7b0739062605250b140b1b671a671b3419231612060b4918481b38173b07340b1b6714371b34184b064b06120b6a760b487b37183b073605250b140b1b671a6714371b3416120b6a760b487b381b37183b073605250b140b1b671a6714371b341903164b06120b6a760b4918487b381b37183b073b671a6714371b341612074ba43baa3b4a1b460b487b381b37183b073605243b150b140b1b34184b064b0) = box19941_13_gram64_run96 :=
  run_from_eq row19941Orientation.signs 32 67 0xb84184b084908130809481739062605250b140b19231903193b860b4918487b384b064b0b940b6a7b0739062605250b140b1b671a671b3419231612060b4918481b38173b07340b1b6714371b34184b064b06120b6a760b487b37183b073605250b140b1b671a6714371b3416120b6a760b487b381b37183b073605250b140b1b671a6714371b341903164b06120b6a760b4918487b381b37183b073b671a6714371b341612074ba43baa3b4a1b460b487b381b37183b073605243b150b140b1b34184b064b0 box19941_13_gram64_run0_eq (run_from_eq row19941Orientation.signs 32 35 0xb84184b084908130809481739062605250b140b19231903193b860b4918487b384b064b0b940b6a7b0739062605250b140b1b671a671b3419231612060b4918481b38173b07340b1b6714371b34184b064b06120b6a760b487b37183b073605250b140b1b671a6714371b3416120b6a760b487b381b37183b073605250b140b1b671a6714371 box19941_13_gram64_run32_eq (run_from_eq row19941Orientation.signs 32 3 0xb84184b084908130809481739062605250b140b19231903193b860b4918487b384b064b0b940b6a7b0739062605250b140b1b671a671b3419231612060b4918481b38173b073 box19941_13_gram64_run64_eq (box19941_13_gram64_run96_eq)))

def box19941_13_gram64 : Tree 12 := .close 99 0xb84184b084908130809481739062605250b140b19231903193b860b4918487b384b064b0b940b6a7b0739062605250b140b1b671a671b3419231612060b4918481b38173b07340b1b6714371b34184b064b06120b6a760b487b37183b073605250b140b1b671a6714371b3416120b6a760b487b381b37183b073605250b140b1b671a6714371b341903164b06120b6a760b4918487b381b37183b073b671a6714371b341612074ba43baa3b4a1b460b487b381b37183b073605243b150b140b1b34184b064b0
private theorem box19941_13_gram64_checked : box19941_13_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram63_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram64_run (by decide +kernel)

private def box19941_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram63_right.bind (run row19941Orientation.signs 32 0x90b3b0939062b051b34192319031b980b9409130431093b890b860b49184b05490625062605250b140b1923184b064b08490b680b94060b486949184908481b38173b0739062605264b150b140b1b671b3419231903184b061204310b6a760b4918487b381b38173b07360526532a6b164b150b140b1b671b34184b043b0612071baa1b461b460b487b3b073605264b154b150b140b1b341))).map Grid.toRows)
private def box19941_13_gram65_run0 : Option (Grid 12) := box19941_13_gram65_run0Rows.map Grid.ofRows
private theorem box19941_13_gram65_run0_eq : (box19941_13_gram63_right.bind (run row19941Orientation.signs 32 0x90b3b0939062b051b34192319031b980b9409130431093b890b860b49184b05490625062605250b140b1923184b064b08490b680b94060b486949184908481b38173b0739062605264b150b140b1b671b3419231903184b061204310b6a760b4918487b381b38173b07360526532a6b164b150b140b1b671b34184b043b0612071baa1b461b460b487b3b073605264b154b150b140b1b341)) = box19941_13_gram65_run0 := by decide +kernel

private def box19941_13_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram65_run0.bind (run row19941Orientation.signs 32 0x90b3b0939062b051b34192319031b980b9409130431093b890b860b49184b05490625062605250b140b1923184b064b08490b680b94060b486949184908481b38173b0739062605264b150b140b1b671b3419231903184b0))).map Grid.toRows)
private def box19941_13_gram65_run32 : Option (Grid 12) := box19941_13_gram65_run32Rows.map Grid.ofRows
private theorem box19941_13_gram65_run32_eq : (box19941_13_gram65_run0.bind (run row19941Orientation.signs 32 0x90b3b0939062b051b34192319031b980b9409130431093b890b860b49184b05490625062605250b140b1923184b064b08490b680b94060b486949184908481b38173b0739062605264b150b140b1b671b3419231903184b0)) = box19941_13_gram65_run32 := by decide +kernel

private def box19941_13_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram65_run32.bind (run row19941Orientation.signs 12 0x90b3b0939062b051b34192319031b980b9409130431093b8))).map Grid.toRows)
private def box19941_13_gram65_run64 : Option (Grid 12) := box19941_13_gram65_run64Rows.map Grid.ofRows
private theorem box19941_13_gram65_run64_eq : (box19941_13_gram65_run32.bind (run row19941Orientation.signs 12 0x90b3b0939062b051b34192319031b980b9409130431093b8)) = box19941_13_gram65_run64 := by decide +kernel

private theorem box19941_13_gram65_run : box19941_13_gram63_right.bind (run row19941Orientation.signs 76 0x90b3b0939062b051b34192319031b980b9409130431093b890b860b49184b05490625062605250b140b1923184b064b08490b680b94060b486949184908481b38173b0739062605264b150b140b1b671b3419231903184b061204310b6a760b4918487b381b38173b07360526532a6b164b150b140b1b671b34184b043b0612071baa1b461b460b487b3b073605264b154b150b140b1b341) = box19941_13_gram65_run64 :=
  run_from_eq row19941Orientation.signs 32 44 0x90b3b0939062b051b34192319031b980b9409130431093b890b860b49184b05490625062605250b140b1923184b064b08490b680b94060b486949184908481b38173b0739062605264b150b140b1b671b3419231903184b061204310b6a760b4918487b381b38173b07360526532a6b164b150b140b1b671b34184b043b0612071baa1b461b460b487b3b073605264b154b150b140b1b341 box19941_13_gram65_run0_eq (run_from_eq row19941Orientation.signs 32 12 0x90b3b0939062b051b34192319031b980b9409130431093b890b860b49184b05490625062605250b140b1923184b064b08490b680b94060b486949184908481b38173b0739062605264b150b140b1b671b3419231903184b0 box19941_13_gram65_run32_eq (box19941_13_gram65_run64_eq))

def box19941_13_gram65 : Tree 12 := .close 76 0x90b3b0939062b051b34192319031b980b9409130431093b890b860b49184b05490625062605250b140b1923184b064b08490b680b94060b486949184908481b38173b0739062605264b150b140b1b671b3419231903184b061204310b6a760b4918487b381b38173b07360526532a6b164b150b140b1b671b34184b043b0612071baa1b461b460b487b3b073605264b154b150b140b1b341
private theorem box19941_13_gram65_checked : box19941_13_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram63_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram65_run (by decide +kernel)

def box19941_13_gram63 : Tree 12 := .split 16 0x87b381b3b073b3414371718370b181b3b07365b2b65274b1b671b251b731b031 4 11 (32215663721435) box19941_13_gram64 box19941_13_gram65
private theorem box19941_13_gram63_checked : box19941_13_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram55_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram63_run box19941_13_gram63_left_eq box19941_13_gram63_right_eq box19941_13_gram64_checked box19941_13_gram65_checked

def box19941_13_gram55 : Tree 12 := .split 0 0x0 1 11 (55436766490183) box19941_13_gram56 box19941_13_gram63
private theorem box19941_13_gram55_checked : box19941_13_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram55_run box19941_13_gram55_left_eq box19941_13_gram55_right_eq box19941_13_gram56_checked box19941_13_gram63_checked

private def box19941_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram54_right.bind (run row19941Orientation.signs 5 0xb073703174ba71baa1b4))).map Grid.toRows)
private def box19941_13_gram66_run0 : Option (Grid 12) := box19941_13_gram66_run0Rows.map Grid.ofRows
private theorem box19941_13_gram66_run0_eq : (box19941_13_gram54_right.bind (run row19941Orientation.signs 5 0xb073703174ba71baa1b4)) = box19941_13_gram66_run0 := by decide +kernel

private theorem box19941_13_gram66_run : box19941_13_gram54_right.bind (run row19941Orientation.signs 5 0xb073703174ba71baa1b4) = box19941_13_gram66_run0 :=
  box19941_13_gram66_run0_eq

private def box19941_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram66_run0 0 0 1 11 (55436766490183) false).map Grid.toRows)
private def box19941_13_gram66_left : Option (Grid 12) := box19941_13_gram66_leftRows.map Grid.ofRows
private theorem box19941_13_gram66_left_eq : splitChild? row19941Orientation.signs box19941_13_gram66_run0 0 0 1 11 (55436766490183) false = box19941_13_gram66_left := by decide +kernel

private def box19941_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram66_run0 0 0 1 11 (55436766490183) true).map Grid.toRows)
private def box19941_13_gram66_right : Option (Grid 12) := box19941_13_gram66_rightRows.map Grid.ofRows
private theorem box19941_13_gram66_right_eq : splitChild? row19941Orientation.signs box19941_13_gram66_run0 0 0 1 11 (55436766490183) true = box19941_13_gram66_right := by decide +kernel

private def box19941_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram66_left.bind (run row19941Orientation.signs 13 0xb7a474b1b7a1b74174bab7a474b1b74174baa1b4b7a474b1b731))).map Grid.toRows)
private def box19941_13_gram67_run0 : Option (Grid 12) := box19941_13_gram67_run0Rows.map Grid.ofRows
private theorem box19941_13_gram67_run0_eq : (box19941_13_gram66_left.bind (run row19941Orientation.signs 13 0xb7a474b1b7a1b74174bab7a474b1b74174baa1b4b7a474b1b731)) = box19941_13_gram67_run0 := by decide +kernel

private theorem box19941_13_gram67_run : box19941_13_gram66_left.bind (run row19941Orientation.signs 13 0xb7a474b1b7a1b74174bab7a474b1b74174baa1b4b7a474b1b731) = box19941_13_gram67_run0 :=
  box19941_13_gram67_run0_eq

def box19941_13_gram67 : Tree 12 := .close 13 0xb7a474b1b7a1b74174bab7a474b1b74174baa1b4b7a474b1b731
private theorem box19941_13_gram67_checked : box19941_13_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram66_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram67_run (by decide +kernel)

private def box19941_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram66_right.bind (run row19941Orientation.signs 32 0x80949062605250b140b192719761726160b491749764b07364b1b671b741612074bab6a761b460b49184a6746052653264b150b140b1b671b74184b06370612074ba71baa1b461b460b481b3b073b652605274b164b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_13_gram68_run0 : Option (Grid 12) := box19941_13_gram68_run0Rows.map Grid.ofRows
private theorem box19941_13_gram68_run0_eq : (box19941_13_gram66_right.bind (run row19941Orientation.signs 32 0x80949062605250b140b192719761726160b491749764b07364b1b671b741612074bab6a761b460b49184a6746052653264b150b140b1b671b74184b06370612074ba71baa1b461b460b481b3b073b652605274b164b150b140b1b671b251b731b031)) = box19941_13_gram68_run0 := by decide +kernel

private def box19941_13_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram68_run0.bind (run row19941Orientation.signs 17 0x80949062605250b140b192719761726160b491749764b07364b1b671b741612074ba))).map Grid.toRows)
private def box19941_13_gram68_run32 : Option (Grid 12) := box19941_13_gram68_run32Rows.map Grid.ofRows
private theorem box19941_13_gram68_run32_eq : (box19941_13_gram68_run0.bind (run row19941Orientation.signs 17 0x80949062605250b140b192719761726160b491749764b07364b1b671b741612074ba)) = box19941_13_gram68_run32 := by decide +kernel

private theorem box19941_13_gram68_run : box19941_13_gram66_right.bind (run row19941Orientation.signs 49 0x80949062605250b140b192719761726160b491749764b07364b1b671b741612074bab6a761b460b49184a6746052653264b150b140b1b671b74184b06370612074ba71baa1b461b460b481b3b073b652605274b164b150b140b1b671b251b731b031) = box19941_13_gram68_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x80949062605250b140b192719761726160b491749764b07364b1b671b741612074bab6a761b460b49184a6746052653264b150b140b1b671b74184b06370612074ba71baa1b461b460b481b3b073b652605274b164b150b140b1b671b251b731b031 box19941_13_gram68_run0_eq (box19941_13_gram68_run32_eq)

def box19941_13_gram68 : Tree 12 := .close 49 0x80949062605250b140b192719761726160b491749764b07364b1b671b741612074bab6a761b460b49184a6746052653264b150b140b1b671b74184b06370612074ba71baa1b461b460b481b3b073b652605274b164b150b140b1b671b251b731b031
private theorem box19941_13_gram68_checked : box19941_13_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram66_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram68_run (by decide +kernel)

def box19941_13_gram66 : Tree 12 := .split 5 0xb073703174ba71baa1b4 1 11 (55436766490183) box19941_13_gram67 box19941_13_gram68
private theorem box19941_13_gram66_checked : box19941_13_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram54_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram66_run box19941_13_gram66_left_eq box19941_13_gram66_right_eq box19941_13_gram67_checked box19941_13_gram68_checked

def box19941_13_gram54 : Tree 12 := .split 6 0x7081817393b887b381b3b731 4 11 (43826215105809) box19941_13_gram55 box19941_13_gram66
private theorem box19941_13_gram54_checked : box19941_13_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram53_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram54_run box19941_13_gram54_left_eq box19941_13_gram54_right_eq box19941_13_gram55_checked box19941_13_gram66_checked

private theorem box19941_13_gram69_run : box19941_13_gram53_right.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram53_right :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram53_right

private def box19941_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram53_right 0 0 4 11 (43826215105809) false).map Grid.toRows)
private def box19941_13_gram69_left : Option (Grid 12) := box19941_13_gram69_leftRows.map Grid.ofRows
private theorem box19941_13_gram69_left_eq : splitChild? row19941Orientation.signs box19941_13_gram53_right 0 0 4 11 (43826215105809) false = box19941_13_gram69_left := by decide +kernel

private def box19941_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram53_right 0 0 4 11 (43826215105809) true).map Grid.toRows)
private def box19941_13_gram69_right : Option (Grid 12) := box19941_13_gram69_rightRows.map Grid.ofRows
private theorem box19941_13_gram69_right_eq : splitChild? row19941Orientation.signs box19941_13_gram53_right 0 0 4 11 (43826215105809) true = box19941_13_gram69_right := by decide +kernel

private theorem box19941_13_gram70_run : box19941_13_gram69_left.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram69_left :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram69_left

private def box19941_13_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram69_left 0 0 1 11 (55436766490183) false).map Grid.toRows)
private def box19941_13_gram70_left : Option (Grid 12) := box19941_13_gram70_leftRows.map Grid.ofRows
private theorem box19941_13_gram70_left_eq : splitChild? row19941Orientation.signs box19941_13_gram69_left 0 0 1 11 (55436766490183) false = box19941_13_gram70_left := by decide +kernel

private def box19941_13_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram69_left 0 0 1 11 (55436766490183) true).map Grid.toRows)
private def box19941_13_gram70_right : Option (Grid 12) := box19941_13_gram70_rightRows.map Grid.ofRows
private theorem box19941_13_gram70_right_eq : splitChild? row19941Orientation.signs box19941_13_gram69_left 0 0 1 11 (55436766490183) true = box19941_13_gram70_right := by decide +kernel

private def box19941_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram70_left.bind (run row19941Orientation.signs 4 0xb65254b1b251b051))).map Grid.toRows)
private def box19941_13_gram71_run0 : Option (Grid 12) := box19941_13_gram71_run0Rows.map Grid.ofRows
private theorem box19941_13_gram71_run0_eq : (box19941_13_gram70_left.bind (run row19941Orientation.signs 4 0xb65254b1b251b051)) = box19941_13_gram71_run0 := by decide +kernel

private theorem box19941_13_gram71_run : box19941_13_gram70_left.bind (run row19941Orientation.signs 4 0xb65254b1b251b051) = box19941_13_gram71_run0 :=
  box19941_13_gram71_run0_eq

private def box19941_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram71_run0 0 0 3 11 (-125100074796427) false).map Grid.toRows)
private def box19941_13_gram71_left : Option (Grid 12) := box19941_13_gram71_leftRows.map Grid.ofRows
private theorem box19941_13_gram71_left_eq : splitChild? row19941Orientation.signs box19941_13_gram71_run0 0 0 3 11 (-125100074796427) false = box19941_13_gram71_left := by decide +kernel

private def box19941_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram71_run0 0 0 3 11 (-125100074796427) true).map Grid.toRows)
private def box19941_13_gram71_right : Option (Grid 12) := box19941_13_gram71_rightRows.map Grid.ofRows
private theorem box19941_13_gram71_right_eq : splitChild? row19941Orientation.signs box19941_13_gram71_run0 0 0 3 11 (-125100074796427) true = box19941_13_gram71_right := by decide +kernel

private def box19941_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram71_left.bind (run row19941Orientation.signs 30 0x605265b160b1b65161b0b680654061b460b4869460526532b671635184b064b061b0605250b140b1b031803181b38173b073708187b381b3b671b731))).map Grid.toRows)
private def box19941_13_gram72_run0 : Option (Grid 12) := box19941_13_gram72_run0Rows.map Grid.ofRows
private theorem box19941_13_gram72_run0_eq : (box19941_13_gram71_left.bind (run row19941Orientation.signs 30 0x605265b160b1b65161b0b680654061b460b4869460526532b671635184b064b061b0605250b140b1b031803181b38173b073708187b381b3b671b731)) = box19941_13_gram72_run0 := by decide +kernel

private theorem box19941_13_gram72_run : box19941_13_gram71_left.bind (run row19941Orientation.signs 30 0x605265b160b1b65161b0b680654061b460b4869460526532b671635184b064b061b0605250b140b1b031803181b38173b073708187b381b3b671b731) = box19941_13_gram72_run0 :=
  box19941_13_gram72_run0_eq

def box19941_13_gram72 : Tree 12 := .close 30 0x605265b160b1b65161b0b680654061b460b4869460526532b671635184b064b061b0605250b140b1b031803181b38173b073708187b381b3b671b731
private theorem box19941_13_gram72_checked : box19941_13_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram71_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram72_run (by decide +kernel)

private def box19941_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram71_right.bind (run row19941Orientation.signs 2 0x10b3b031))).map Grid.toRows)
private def box19941_13_gram73_run0 : Option (Grid 12) := box19941_13_gram73_run0Rows.map Grid.ofRows
private theorem box19941_13_gram73_run0_eq : (box19941_13_gram71_right.bind (run row19941Orientation.signs 2 0x10b3b031)) = box19941_13_gram73_run0 := by decide +kernel

private theorem box19941_13_gram73_run : box19941_13_gram71_right.bind (run row19941Orientation.signs 2 0x10b3b031) = box19941_13_gram73_run0 :=
  box19941_13_gram73_run0_eq

def box19941_13_gram73 : Tree 12 := .close 2 0x10b3b031
private theorem box19941_13_gram73_checked : box19941_13_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram71_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram73_run (by decide +kernel)

def box19941_13_gram71 : Tree 12 := .split 4 0xb65254b1b251b051 3 11 (-125100074796427) box19941_13_gram72 box19941_13_gram73
private theorem box19941_13_gram71_checked : box19941_13_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram70_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram71_run box19941_13_gram71_left_eq box19941_13_gram71_right_eq box19941_13_gram72_checked box19941_13_gram73_checked

private def box19941_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram70_right.bind (run row19941Orientation.signs 9 0x7081435187b381b3b65254b1b251b051b731))).map Grid.toRows)
private def box19941_13_gram74_run0 : Option (Grid 12) := box19941_13_gram74_run0Rows.map Grid.ofRows
private theorem box19941_13_gram74_run0_eq : (box19941_13_gram70_right.bind (run row19941Orientation.signs 9 0x7081435187b381b3b65254b1b251b051b731)) = box19941_13_gram74_run0 := by decide +kernel

private theorem box19941_13_gram74_run : box19941_13_gram70_right.bind (run row19941Orientation.signs 9 0x7081435187b381b3b65254b1b251b051b731) = box19941_13_gram74_run0 :=
  box19941_13_gram74_run0_eq

private def box19941_13_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram74_run0 0 0 3 11 (-125100074796427) false).map Grid.toRows)
private def box19941_13_gram74_left : Option (Grid 12) := box19941_13_gram74_leftRows.map Grid.ofRows
private theorem box19941_13_gram74_left_eq : splitChild? row19941Orientation.signs box19941_13_gram74_run0 0 0 3 11 (-125100074796427) false = box19941_13_gram74_left := by decide +kernel

private def box19941_13_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram74_run0 0 0 3 11 (-125100074796427) true).map Grid.toRows)
private def box19941_13_gram74_right : Option (Grid 12) := box19941_13_gram74_rightRows.map Grid.ofRows
private theorem box19941_13_gram74_right_eq : splitChild? row19941Orientation.signs box19941_13_gram74_run0 0 0 3 11 (-125100074796427) true = box19941_13_gram74_right := by decide +kernel

private def box19941_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram74_left.bind (run row19941Orientation.signs 17 0x653263206052653250b140b16520b07370b150b171838173b073708187b381b3b731))).map Grid.toRows)
private def box19941_13_gram75_run0 : Option (Grid 12) := box19941_13_gram75_run0Rows.map Grid.ofRows
private theorem box19941_13_gram75_run0_eq : (box19941_13_gram74_left.bind (run row19941Orientation.signs 17 0x653263206052653250b140b16520b07370b150b171838173b073708187b381b3b731)) = box19941_13_gram75_run0 := by decide +kernel

private theorem box19941_13_gram75_run : box19941_13_gram74_left.bind (run row19941Orientation.signs 17 0x653263206052653250b140b16520b07370b150b171838173b073708187b381b3b731) = box19941_13_gram75_run0 :=
  box19941_13_gram75_run0_eq

private def box19941_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram75_run0 0 0 4 11 (32215663721435) false).map Grid.toRows)
private def box19941_13_gram75_left : Option (Grid 12) := box19941_13_gram75_leftRows.map Grid.ofRows
private theorem box19941_13_gram75_left_eq : splitChild? row19941Orientation.signs box19941_13_gram75_run0 0 0 4 11 (32215663721435) false = box19941_13_gram75_left := by decide +kernel

private def box19941_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram75_run0 0 0 4 11 (32215663721435) true).map Grid.toRows)
private def box19941_13_gram75_right : Option (Grid 12) := box19941_13_gram75_rightRows.map Grid.ofRows
private theorem box19941_13_gram75_right_eq : splitChild? row19941Orientation.signs box19941_13_gram75_run0 0 0 4 11 (32215663721435) true = box19941_13_gram75_right := by decide +kernel

private def box19941_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram75_left.bind (run row19941Orientation.signs 21 0xa67164b06120b6a760b4b671a67164b0612043ba60b4a8b3b671a3414351a2b5a5b4a1b454b184b06120))).map Grid.toRows)
private def box19941_13_gram76_run0 : Option (Grid 12) := box19941_13_gram76_run0Rows.map Grid.ofRows
private theorem box19941_13_gram76_run0_eq : (box19941_13_gram75_left.bind (run row19941Orientation.signs 21 0xa67164b06120b6a760b4b671a67164b0612043ba60b4a8b3b671a3414351a2b5a5b4a1b454b184b06120)) = box19941_13_gram76_run0 := by decide +kernel

private theorem box19941_13_gram76_run : box19941_13_gram75_left.bind (run row19941Orientation.signs 21 0xa67164b06120b6a760b4b671a67164b0612043ba60b4a8b3b671a3414351a2b5a5b4a1b454b184b06120) = box19941_13_gram76_run0 :=
  box19941_13_gram76_run0_eq

private def box19941_13_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram76_run0 0 0 1 11 (61242042182370) false).map Grid.toRows)
private def box19941_13_gram76_left : Option (Grid 12) := box19941_13_gram76_leftRows.map Grid.ofRows
private theorem box19941_13_gram76_left_eq : splitChild? row19941Orientation.signs box19941_13_gram76_run0 0 0 1 11 (61242042182370) false = box19941_13_gram76_left := by decide +kernel

private def box19941_13_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram76_run0 0 0 1 11 (61242042182370) true).map Grid.toRows)
private def box19941_13_gram76_right : Option (Grid 12) := box19941_13_gram76_rightRows.map Grid.ofRows
private theorem box19941_13_gram76_right_eq : splitChild? row19941Orientation.signs box19941_13_gram76_run0 0 0 1 11 (61242042182370) true = box19941_13_gram76_right := by decide +kernel

private def box19941_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram76_left.bind (run row19941Orientation.signs 7 0x6540652060b4605250b140b1b031))).map Grid.toRows)
private def box19941_13_gram77_run0 : Option (Grid 12) := box19941_13_gram77_run0Rows.map Grid.ofRows
private theorem box19941_13_gram77_run0_eq : (box19941_13_gram76_left.bind (run row19941Orientation.signs 7 0x6540652060b4605250b140b1b031)) = box19941_13_gram77_run0 := by decide +kernel

private theorem box19941_13_gram77_run : box19941_13_gram76_left.bind (run row19941Orientation.signs 7 0x6540652060b4605250b140b1b031) = box19941_13_gram77_run0 :=
  box19941_13_gram77_run0_eq

def box19941_13_gram77 : Tree 12 := .close 7 0x6540652060b4605250b140b1b031
private theorem box19941_13_gram77_checked : box19941_13_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram76_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram77_run (by decide +kernel)

private def box19941_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram76_right.bind (run row19941Orientation.signs 32 0x8130809480a39062605240b1b051a34184b06520928660b48694b654b054a8b3a0b382a380a3a2535062a0b150b140b14351a051a3415341903184b064b06520b6a7a5b4a1b460b49184b654b073605254b143b150b140b1b671b051b731))).map Grid.toRows)
private def box19941_13_gram78_run0 : Option (Grid 12) := box19941_13_gram78_run0Rows.map Grid.ofRows
private theorem box19941_13_gram78_run0_eq : (box19941_13_gram76_right.bind (run row19941Orientation.signs 32 0x8130809480a39062605240b1b051a34184b06520928660b48694b654b054a8b3a0b382a380a3a2535062a0b150b140b14351a051a3415341903184b064b06520b6a7a5b4a1b460b49184b654b073605254b143b150b140b1b671b051b731)) = box19941_13_gram78_run0 := by decide +kernel

private def box19941_13_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram78_run0.bind (run row19941Orientation.signs 15 0x8130809480a39062605240b1b051a34184b06520928660b48694b654b054))).map Grid.toRows)
private def box19941_13_gram78_run32 : Option (Grid 12) := box19941_13_gram78_run32Rows.map Grid.ofRows
private theorem box19941_13_gram78_run32_eq : (box19941_13_gram78_run0.bind (run row19941Orientation.signs 15 0x8130809480a39062605240b1b051a34184b06520928660b48694b654b054)) = box19941_13_gram78_run32 := by decide +kernel

private theorem box19941_13_gram78_run : box19941_13_gram76_right.bind (run row19941Orientation.signs 47 0x8130809480a39062605240b1b051a34184b06520928660b48694b654b054a8b3a0b382a380a3a2535062a0b150b140b14351a051a3415341903184b064b06520b6a7a5b4a1b460b49184b654b073605254b143b150b140b1b671b051b731) = box19941_13_gram78_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x8130809480a39062605240b1b051a34184b06520928660b48694b654b054a8b3a0b382a380a3a2535062a0b150b140b14351a051a3415341903184b064b06520b6a7a5b4a1b460b49184b654b073605254b143b150b140b1b671b051b731 box19941_13_gram78_run0_eq (box19941_13_gram78_run32_eq)

def box19941_13_gram78 : Tree 12 := .close 47 0x8130809480a39062605240b1b051a34184b06520928660b48694b654b054a8b3a0b382a380a3a2535062a0b150b140b14351a051a3415341903184b064b06520b6a7a5b4a1b460b49184b654b073605254b143b150b140b1b671b051b731
private theorem box19941_13_gram78_checked : box19941_13_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram76_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram78_run (by decide +kernel)

def box19941_13_gram76 : Tree 12 := .split 21 0xa67164b06120b6a760b4b671a67164b0612043ba60b4a8b3b671a3414351a2b5a5b4a1b454b184b06120 1 11 (61242042182370) box19941_13_gram77 box19941_13_gram78
private theorem box19941_13_gram76_checked : box19941_13_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram75_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram76_run box19941_13_gram76_left_eq box19941_13_gram76_right_eq box19941_13_gram77_checked box19941_13_gram78_checked

private def box19941_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram75_right.bind (run row19941Orientation.signs 32 0xb9839362b94242b1926163b061b092a0b680b2402130321093b8b6a742969286a0769076a2b521b5b26561b4a0b460b491a4869491849084b964a9649764b65480b370b382a3b073a263a2536532a6b1b051a341a8b084b064b063b043b061b0b730b6305310b6a7b0545062a6b1b680612061b460b48694b654653264b0b680b6a7637586946532b67164b0a6806120b6a7637560b48694a8b3653264b1b6719041a6306120637561b4a0b460b4918464b1a0b1b671a341a04184b0612075ba74baa2b5a5b4a1b474b154b140b1))).map Grid.toRows)
private def box19941_13_gram79_run0 : Option (Grid 12) := box19941_13_gram79_run0Rows.map Grid.ofRows
private theorem box19941_13_gram79_run0_eq : (box19941_13_gram75_right.bind (run row19941Orientation.signs 32 0xb9839362b94242b1926163b061b092a0b680b2402130321093b8b6a742969286a0769076a2b521b5b26561b4a0b460b491a4869491849084b964a9649764b65480b370b382a3b073a263a2536532a6b1b051a341a8b084b064b063b043b061b0b730b6305310b6a7b0545062a6b1b680612061b460b48694b654653264b0b680b6a7637586946532b67164b0a6806120b6a7637560b48694a8b3653264b1b6719041a6306120637561b4a0b460b4918464b1a0b1b671a341a04184b0612075ba74baa2b5a5b4a1b474b154b140b1)) = box19941_13_gram79_run0 := by decide +kernel

private def box19941_13_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram79_run0.bind (run row19941Orientation.signs 32 0xb9839362b94242b1926163b061b092a0b680b2402130321093b8b6a742969286a0769076a2b521b5b26561b4a0b460b491a4869491849084b964a9649764b65480b370b382a3b073a263a2536532a6b1b051a341a8b084b064b063b043b061b0b730b6305310b6a7b0545062a6b1b680612061b460b48694b654653264b0b680b6a7637586946532b67164b0a680))).map Grid.toRows)
private def box19941_13_gram79_run32 : Option (Grid 12) := box19941_13_gram79_run32Rows.map Grid.ofRows
private theorem box19941_13_gram79_run32_eq : (box19941_13_gram79_run0.bind (run row19941Orientation.signs 32 0xb9839362b94242b1926163b061b092a0b680b2402130321093b8b6a742969286a0769076a2b521b5b26561b4a0b460b491a4869491849084b964a9649764b65480b370b382a3b073a263a2536532a6b1b051a341a8b084b064b063b043b061b0b730b6305310b6a7b0545062a6b1b680612061b460b48694b654653264b0b680b6a7637586946532b67164b0a680)) = box19941_13_gram79_run32 := by decide +kernel

private def box19941_13_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram79_run32.bind (run row19941Orientation.signs 32 0xb9839362b94242b1926163b061b092a0b680b2402130321093b8b6a742969286a0769076a2b521b5b26561b4a0b460b491a4869491849084b964a9649764b65480b370b382a3b073a263a2536532))).map Grid.toRows)
private def box19941_13_gram79_run64 : Option (Grid 12) := box19941_13_gram79_run64Rows.map Grid.ofRows
private theorem box19941_13_gram79_run64_eq : (box19941_13_gram79_run32.bind (run row19941Orientation.signs 32 0xb9839362b94242b1926163b061b092a0b680b2402130321093b8b6a742969286a0769076a2b521b5b26561b4a0b460b491a4869491849084b964a9649764b65480b370b382a3b073a263a2536532)) = box19941_13_gram79_run64 := by decide +kernel

private def box19941_13_gram79_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram79_run64.bind (run row19941Orientation.signs 7 0xb9839362b94242b1926163b061b0))).map Grid.toRows)
private def box19941_13_gram79_run96 : Option (Grid 12) := box19941_13_gram79_run96Rows.map Grid.ofRows
private theorem box19941_13_gram79_run96_eq : (box19941_13_gram79_run64.bind (run row19941Orientation.signs 7 0xb9839362b94242b1926163b061b0)) = box19941_13_gram79_run96 := by decide +kernel

private theorem box19941_13_gram79_run : box19941_13_gram75_right.bind (run row19941Orientation.signs 103 0xb9839362b94242b1926163b061b092a0b680b2402130321093b8b6a742969286a0769076a2b521b5b26561b4a0b460b491a4869491849084b964a9649764b65480b370b382a3b073a263a2536532a6b1b051a341a8b084b064b063b043b061b0b730b6305310b6a7b0545062a6b1b680612061b460b48694b654653264b0b680b6a7637586946532b67164b0a6806120b6a7637560b48694a8b3653264b1b6719041a6306120637561b4a0b460b4918464b1a0b1b671a341a04184b0612075ba74baa2b5a5b4a1b474b154b140b1) = box19941_13_gram79_run96 :=
  run_from_eq row19941Orientation.signs 32 71 0xb9839362b94242b1926163b061b092a0b680b2402130321093b8b6a742969286a0769076a2b521b5b26561b4a0b460b491a4869491849084b964a9649764b65480b370b382a3b073a263a2536532a6b1b051a341a8b084b064b063b043b061b0b730b6305310b6a7b0545062a6b1b680612061b460b48694b654653264b0b680b6a7637586946532b67164b0a6806120b6a7637560b48694a8b3653264b1b6719041a6306120637561b4a0b460b4918464b1a0b1b671a341a04184b0612075ba74baa2b5a5b4a1b474b154b140b1 box19941_13_gram79_run0_eq (run_from_eq row19941Orientation.signs 32 39 0xb9839362b94242b1926163b061b092a0b680b2402130321093b8b6a742969286a0769076a2b521b5b26561b4a0b460b491a4869491849084b964a9649764b65480b370b382a3b073a263a2536532a6b1b051a341a8b084b064b063b043b061b0b730b6305310b6a7b0545062a6b1b680612061b460b48694b654653264b0b680b6a7637586946532b67164b0a680 box19941_13_gram79_run32_eq (run_from_eq row19941Orientation.signs 32 7 0xb9839362b94242b1926163b061b092a0b680b2402130321093b8b6a742969286a0769076a2b521b5b26561b4a0b460b491a4869491849084b964a9649764b65480b370b382a3b073a263a2536532 box19941_13_gram79_run64_eq (box19941_13_gram79_run96_eq)))

def box19941_13_gram79 : Tree 12 := .close 103 0xb9839362b94242b1926163b061b092a0b680b2402130321093b8b6a742969286a0769076a2b521b5b26561b4a0b460b491a4869491849084b964a9649764b65480b370b382a3b073a263a2536532a6b1b051a341a8b084b064b063b043b061b0b730b6305310b6a7b0545062a6b1b680612061b460b48694b654653264b0b680b6a7637586946532b67164b0a6806120b6a7637560b48694a8b3653264b1b6719041a6306120637561b4a0b460b4918464b1a0b1b671a341a04184b0612075ba74baa2b5a5b4a1b474b154b140b1
private theorem box19941_13_gram79_checked : box19941_13_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram75_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram79_run (by decide +kernel)

def box19941_13_gram75 : Tree 12 := .split 17 0x653263206052653250b140b16520b07370b150b171838173b073708187b381b3b731 4 11 (32215663721435) box19941_13_gram76 box19941_13_gram79
private theorem box19941_13_gram75_checked : box19941_13_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram74_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram75_run box19941_13_gram75_left_eq box19941_13_gram75_right_eq box19941_13_gram76_checked box19941_13_gram79_checked

private def box19941_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram74_right.bind (run row19941Orientation.signs 9 0xb1535362653253b13250531050b1b031b073))).map Grid.toRows)
private def box19941_13_gram80_run0 : Option (Grid 12) := box19941_13_gram80_run0Rows.map Grid.ofRows
private theorem box19941_13_gram80_run0_eq : (box19941_13_gram74_right.bind (run row19941Orientation.signs 9 0xb1535362653253b13250531050b1b031b073)) = box19941_13_gram80_run0 := by decide +kernel

private theorem box19941_13_gram80_run : box19941_13_gram74_right.bind (run row19941Orientation.signs 9 0xb1535362653253b13250531050b1b031b073) = box19941_13_gram80_run0 :=
  box19941_13_gram80_run0_eq

def box19941_13_gram80 : Tree 12 := .close 9 0xb1535362653253b13250531050b1b031b073
private theorem box19941_13_gram80_checked : box19941_13_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram74_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram80_run (by decide +kernel)

def box19941_13_gram74 : Tree 12 := .split 9 0x7081435187b381b3b65254b1b251b051b731 3 11 (-125100074796427) box19941_13_gram75 box19941_13_gram80
private theorem box19941_13_gram74_checked : box19941_13_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram70_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram74_run box19941_13_gram74_left_eq box19941_13_gram74_right_eq box19941_13_gram75_checked box19941_13_gram80_checked

def box19941_13_gram70 : Tree 12 := .split 0 0x0 1 11 (55436766490183) box19941_13_gram71 box19941_13_gram74
private theorem box19941_13_gram70_checked : box19941_13_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram69_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram70_run box19941_13_gram70_left_eq box19941_13_gram70_right_eq box19941_13_gram71_checked box19941_13_gram74_checked

private def box19941_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram69_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_13_gram81_run0 : Option (Grid 12) := box19941_13_gram81_run0Rows.map Grid.ofRows
private theorem box19941_13_gram81_run0_eq : (box19941_13_gram69_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_13_gram81_run0 := by decide +kernel

private theorem box19941_13_gram81_run : box19941_13_gram69_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_13_gram81_run0 :=
  box19941_13_gram81_run0_eq

private def box19941_13_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram81_run0 0 0 1 11 (55436766490183) false).map Grid.toRows)
private def box19941_13_gram81_left : Option (Grid 12) := box19941_13_gram81_leftRows.map Grid.ofRows
private theorem box19941_13_gram81_left_eq : splitChild? row19941Orientation.signs box19941_13_gram81_run0 0 0 1 11 (55436766490183) false = box19941_13_gram81_left := by decide +kernel

private def box19941_13_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram81_run0 0 0 1 11 (55436766490183) true).map Grid.toRows)
private def box19941_13_gram81_right : Option (Grid 12) := box19941_13_gram81_rightRows.map Grid.ofRows
private theorem box19941_13_gram81_right_eq : splitChild? row19941Orientation.signs box19941_13_gram81_run0 0 0 1 11 (55436766490183) true = box19941_13_gram81_right := by decide +kernel

private def box19941_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram81_left.bind (run row19941Orientation.signs 30 0x86b0b680b640869460526532603264b0632032102153b65260526532b67184b0632061205310b210605250b140b1b031b073705175baa5b1b051b731))).map Grid.toRows)
private def box19941_13_gram82_run0 : Option (Grid 12) := box19941_13_gram82_run0Rows.map Grid.ofRows
private theorem box19941_13_gram82_run0_eq : (box19941_13_gram81_left.bind (run row19941Orientation.signs 30 0x86b0b680b640869460526532603264b0632032102153b65260526532b67184b0632061205310b210605250b140b1b031b073705175baa5b1b051b731)) = box19941_13_gram82_run0 := by decide +kernel

private theorem box19941_13_gram82_run : box19941_13_gram81_left.bind (run row19941Orientation.signs 30 0x86b0b680b640869460526532603264b0632032102153b65260526532b67184b0632061205310b210605250b140b1b031b073705175baa5b1b051b731) = box19941_13_gram82_run0 :=
  box19941_13_gram82_run0_eq

def box19941_13_gram82 : Tree 12 := .close 30 0x86b0b680b640869460526532603264b0632032102153b65260526532b67184b0632061205310b210605250b140b1b031b073705175baa5b1b051b731
private theorem box19941_13_gram82_checked : box19941_13_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram81_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram82_run (by decide +kernel)

private def box19941_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram81_right.bind (run row19941Orientation.signs 22 0x61536152653263206052653250b16320b073605270b150b1b073705175ba71bab652a5b154b1b251b051b731))).map Grid.toRows)
private def box19941_13_gram83_run0 : Option (Grid 12) := box19941_13_gram83_run0Rows.map Grid.ofRows
private theorem box19941_13_gram83_run0_eq : (box19941_13_gram81_right.bind (run row19941Orientation.signs 22 0x61536152653263206052653250b16320b073605270b150b1b073705175ba71bab652a5b154b1b251b051b731)) = box19941_13_gram83_run0 := by decide +kernel

private theorem box19941_13_gram83_run : box19941_13_gram81_right.bind (run row19941Orientation.signs 22 0x61536152653263206052653250b16320b073605270b150b1b073705175ba71bab652a5b154b1b251b051b731) = box19941_13_gram83_run0 :=
  box19941_13_gram83_run0_eq

private def box19941_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram83_run0 0 0 3 11 (-125100074796427) false).map Grid.toRows)
private def box19941_13_gram83_left : Option (Grid 12) := box19941_13_gram83_leftRows.map Grid.ofRows
private theorem box19941_13_gram83_left_eq : splitChild? row19941Orientation.signs box19941_13_gram83_run0 0 0 3 11 (-125100074796427) false = box19941_13_gram83_left := by decide +kernel

private def box19941_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram83_run0 0 0 3 11 (-125100074796427) true).map Grid.toRows)
private def box19941_13_gram83_right : Option (Grid 12) := box19941_13_gram83_rightRows.map Grid.ofRows
private theorem box19941_13_gram83_right_eq : splitChild? row19941Orientation.signs box19941_13_gram83_run0 0 0 3 11 (-125100074796427) true = box19941_13_gram83_right := by decide +kernel

private def box19941_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram83_left.bind (run row19941Orientation.signs 13 0xb671612060b4b6716120605250b140b174ba71ba81b3b073b731))).map Grid.toRows)
private def box19941_13_gram84_run0 : Option (Grid 12) := box19941_13_gram84_run0Rows.map Grid.ofRows
private theorem box19941_13_gram84_run0_eq : (box19941_13_gram83_left.bind (run row19941Orientation.signs 13 0xb671612060b4b6716120605250b140b174ba71ba81b3b073b731)) = box19941_13_gram84_run0 := by decide +kernel

private theorem box19941_13_gram84_run : box19941_13_gram83_left.bind (run row19941Orientation.signs 13 0xb671612060b4b6716120605250b140b174ba71ba81b3b073b731) = box19941_13_gram84_run0 :=
  box19941_13_gram84_run0_eq

private def box19941_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram84_run0 0 0 4 11 (55436766490183) false).map Grid.toRows)
private def box19941_13_gram84_left : Option (Grid 12) := box19941_13_gram84_leftRows.map Grid.ofRows
private theorem box19941_13_gram84_left_eq : splitChild? row19941Orientation.signs box19941_13_gram84_run0 0 0 4 11 (55436766490183) false = box19941_13_gram84_left := by decide +kernel

private def box19941_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram84_run0 0 0 4 11 (55436766490183) true).map Grid.toRows)
private def box19941_13_gram84_right : Option (Grid 12) := box19941_13_gram84_rightRows.map Grid.ofRows
private theorem box19941_13_gram84_right_eq : splitChild? row19941Orientation.signs box19941_13_gram84_run0 0 0 4 11 (55436766490183) true = box19941_13_gram84_right := by decide +kernel

private def box19941_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram84_left.bind (run row19941Orientation.signs 30 0x809490629271976161b49764b6546152653264b1b6a1726163706120b6a761b460b4a6b1703164b0b680a1b461b460b48694918474b154b184b064b0))).map Grid.toRows)
private def box19941_13_gram85_run0 : Option (Grid 12) := box19941_13_gram85_run0Rows.map Grid.ofRows
private theorem box19941_13_gram85_run0_eq : (box19941_13_gram84_left.bind (run row19941Orientation.signs 30 0x809490629271976161b49764b6546152653264b1b6a1726163706120b6a761b460b4a6b1703164b0b680a1b461b460b48694918474b154b184b064b0)) = box19941_13_gram85_run0 := by decide +kernel

private theorem box19941_13_gram85_run : box19941_13_gram84_left.bind (run row19941Orientation.signs 30 0x809490629271976161b49764b6546152653264b1b6a1726163706120b6a761b460b4a6b1703164b0b680a1b461b460b48694918474b154b184b064b0) = box19941_13_gram85_run0 :=
  box19941_13_gram85_run0_eq

def box19941_13_gram85 : Tree 12 := .close 30 0x809490629271976161b49764b6546152653264b1b6a1726163706120b6a761b460b4a6b1703164b0b680a1b461b460b48694918474b154b184b064b0
private theorem box19941_13_gram85_checked : box19941_13_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram84_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram85_run (by decide +kernel)

private def box19941_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram84_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4))).map Grid.toRows)
private def box19941_13_gram86_run0 : Option (Grid 12) := box19941_13_gram86_run0Rows.map Grid.ofRows
private theorem box19941_13_gram86_run0_eq : (box19941_13_gram84_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4)) = box19941_13_gram86_run0 := by decide +kernel

private theorem box19941_13_gram86_run : box19941_13_gram84_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4) = box19941_13_gram86_run0 :=
  box19941_13_gram86_run0_eq

def box19941_13_gram86 : Tree 12 := .close 2 0xb1a7a1b4
private theorem box19941_13_gram86_checked : box19941_13_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram84_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram86_run (by decide +kernel)

def box19941_13_gram84 : Tree 12 := .split 13 0xb671612060b4b6716120605250b140b174ba71ba81b3b073b731 4 11 (55436766490183) box19941_13_gram85 box19941_13_gram86
private theorem box19941_13_gram84_checked : box19941_13_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram83_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram84_run box19941_13_gram84_left_eq box19941_13_gram84_right_eq box19941_13_gram85_checked box19941_13_gram86_checked

private def box19941_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram83_right.bind (run row19941Orientation.signs 9 0x536265405310605264b150b140b1b671b031))).map Grid.toRows)
private def box19941_13_gram87_run0 : Option (Grid 12) := box19941_13_gram87_run0Rows.map Grid.ofRows
private theorem box19941_13_gram87_run0_eq : (box19941_13_gram83_right.bind (run row19941Orientation.signs 9 0x536265405310605264b150b140b1b671b031)) = box19941_13_gram87_run0 := by decide +kernel

private theorem box19941_13_gram87_run : box19941_13_gram83_right.bind (run row19941Orientation.signs 9 0x536265405310605264b150b140b1b671b031) = box19941_13_gram87_run0 :=
  box19941_13_gram87_run0_eq

def box19941_13_gram87 : Tree 12 := .close 9 0x536265405310605264b150b140b1b671b031
private theorem box19941_13_gram87_checked : box19941_13_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram83_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram87_run (by decide +kernel)

def box19941_13_gram83 : Tree 12 := .split 22 0x61536152653263206052653250b16320b073605270b150b1b073705175ba71bab652a5b154b1b251b051b731 3 11 (-125100074796427) box19941_13_gram84 box19941_13_gram87
private theorem box19941_13_gram83_checked : box19941_13_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram81_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram83_run box19941_13_gram83_left_eq box19941_13_gram83_right_eq box19941_13_gram84_checked box19941_13_gram87_checked

def box19941_13_gram81 : Tree 12 := .split 1 0xa1b4 1 11 (55436766490183) box19941_13_gram82 box19941_13_gram83
private theorem box19941_13_gram81_checked : box19941_13_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram69_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram81_run box19941_13_gram81_left_eq box19941_13_gram81_right_eq box19941_13_gram82_checked box19941_13_gram83_checked

def box19941_13_gram69 : Tree 12 := .split 0 0x0 4 11 (43826215105809) box19941_13_gram70 box19941_13_gram81
private theorem box19941_13_gram69_checked : box19941_13_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram53_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram69_run box19941_13_gram69_left_eq box19941_13_gram69_right_eq box19941_13_gram70_checked box19941_13_gram81_checked

def box19941_13_gram53 : Tree 12 := .split 1 0xb652 3 11 (-136710626180801) box19941_13_gram54 box19941_13_gram69
theorem box19941_13_gram53_checked : box19941_13_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram53_run box19941_13_gram53_left_eq box19941_13_gram53_right_eq box19941_13_gram54_checked box19941_13_gram69_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
