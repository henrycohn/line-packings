module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_30_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram38_left.bind (run row19941Orientation.signs 3 0x817393b887b3))).map Grid.toRows)
private def box19941_30_gram39_run0 : Option (Grid 12) := box19941_30_gram39_run0Rows.map Grid.ofRows
private theorem box19941_30_gram39_run0_eq : (box19941_30_gram38_left.bind (run row19941Orientation.signs 3 0x817393b887b3)) = box19941_30_gram39_run0 := by decide +kernel

private theorem box19941_30_gram39_run : box19941_30_gram38_left.bind (run row19941Orientation.signs 3 0x817393b887b3) = box19941_30_gram39_run0 :=
  box19941_30_gram39_run0_eq

private def box19941_30_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram39_run0 0 0 1 11 (41103732437500) false).map Grid.toRows)
private def box19941_30_gram39_left : Option (Grid 12) := box19941_30_gram39_leftRows.map Grid.ofRows
private theorem box19941_30_gram39_left_eq : splitChild? row19941Orientation.signs box19941_30_gram39_run0 0 0 1 11 (41103732437500) false = box19941_30_gram39_left := by decide +kernel

private def box19941_30_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram39_run0 0 0 1 11 (41103732437500) true).map Grid.toRows)
private def box19941_30_gram39_right : Option (Grid 12) := box19941_30_gram39_rightRows.map Grid.ofRows
private theorem box19941_30_gram39_right_eq : splitChild? row19941Orientation.signs box19941_30_gram39_run0 0 0 1 11 (41103732437500) true = box19941_30_gram39_right := by decide +kernel

private def box19941_30_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram39_left.bind (run row19941Orientation.signs 6 0x43b081b3b65240b1b731b031))).map Grid.toRows)
private def box19941_30_gram40_run0 : Option (Grid 12) := box19941_30_gram40_run0Rows.map Grid.ofRows
private theorem box19941_30_gram40_run0_eq : (box19941_30_gram39_left.bind (run row19941Orientation.signs 6 0x43b081b3b65240b1b731b031)) = box19941_30_gram40_run0 := by decide +kernel

private theorem box19941_30_gram40_run : box19941_30_gram39_left.bind (run row19941Orientation.signs 6 0x43b081b3b65240b1b731b031) = box19941_30_gram40_run0 :=
  box19941_30_gram40_run0_eq

private def box19941_30_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram40_run0 0 0 4 11 (63558453405296) false).map Grid.toRows)
private def box19941_30_gram40_left : Option (Grid 12) := box19941_30_gram40_leftRows.map Grid.ofRows
private theorem box19941_30_gram40_left_eq : splitChild? row19941Orientation.signs box19941_30_gram40_run0 0 0 4 11 (63558453405296) false = box19941_30_gram40_left := by decide +kernel

private def box19941_30_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram40_run0 0 0 4 11 (63558453405296) true).map Grid.toRows)
private def box19941_30_gram40_right : Option (Grid 12) := box19941_30_gram40_rightRows.map Grid.ofRows
private theorem box19941_30_gram40_right_eq : splitChild? row19941Orientation.signs box19941_30_gram40_run0 0 0 4 11 (63558453405296) true = box19941_30_gram40_right := by decide +kernel

private def box19941_30_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram40_left.bind (run row19941Orientation.signs 5 0xb67161b0b652b671b251))).map Grid.toRows)
private def box19941_30_gram41_run0 : Option (Grid 12) := box19941_30_gram41_run0Rows.map Grid.ofRows
private theorem box19941_30_gram41_run0_eq : (box19941_30_gram40_left.bind (run row19941Orientation.signs 5 0xb67161b0b652b671b251)) = box19941_30_gram41_run0 := by decide +kernel

private theorem box19941_30_gram41_run : box19941_30_gram40_left.bind (run row19941Orientation.signs 5 0xb67161b0b652b671b251) = box19941_30_gram41_run0 :=
  box19941_30_gram41_run0_eq

private def box19941_30_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram41_run0 0 0 1 11 (35490052195551) false).map Grid.toRows)
private def box19941_30_gram41_left : Option (Grid 12) := box19941_30_gram41_leftRows.map Grid.ofRows
private theorem box19941_30_gram41_left_eq : splitChild? row19941Orientation.signs box19941_30_gram41_run0 0 0 1 11 (35490052195551) false = box19941_30_gram41_left := by decide +kernel

private def box19941_30_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram41_run0 0 0 1 11 (35490052195551) true).map Grid.toRows)
private def box19941_30_gram41_right : Option (Grid 12) := box19941_30_gram41_rightRows.map Grid.ofRows
private theorem box19941_30_gram41_right_eq : splitChild? row19941Orientation.signs box19941_30_gram41_run0 0 0 1 11 (35490052195551) true = box19941_30_gram41_right := by decide +kernel

private def box19941_30_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram41_left.bind (run row19941Orientation.signs 19 0x31202153536232102153536232402130321021b54253653254b163b153b143b142b140b1b031))).map Grid.toRows)
private def box19941_30_gram42_run0 : Option (Grid 12) := box19941_30_gram42_run0Rows.map Grid.ofRows
private theorem box19941_30_gram42_run0_eq : (box19941_30_gram41_left.bind (run row19941Orientation.signs 19 0x31202153536232102153536232402130321021b54253653254b163b153b143b142b140b1b031)) = box19941_30_gram42_run0 := by decide +kernel

private theorem box19941_30_gram42_run : box19941_30_gram41_left.bind (run row19941Orientation.signs 19 0x31202153536232102153536232402130321021b54253653254b163b153b143b142b140b1b031) = box19941_30_gram42_run0 :=
  box19941_30_gram42_run0_eq

def box19941_30_gram42 : Tree 12 := .close 19 0x31202153536232102153536232402130321021b54253653254b163b153b143b142b140b1b031
private theorem box19941_30_gram42_checked : box19941_30_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram41_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram42_run (by decide +kernel)

private def box19941_30_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram41_right.bind (run row19941Orientation.signs 32 0x64988496869486b084b064b0b680b64086946052653263b160b150b1b671803184b064b061b0324071ba42b5a1b450b484b381b36153b65254b163b153b143b140b1b671b251b731b03161b0))).map Grid.toRows)
private def box19941_30_gram43_run0 : Option (Grid 12) := box19941_30_gram43_run0Rows.map Grid.ofRows
private theorem box19941_30_gram43_run0_eq : (box19941_30_gram41_right.bind (run row19941Orientation.signs 32 0x64988496869486b084b064b0b680b64086946052653263b160b150b1b671803184b064b061b0324071ba42b5a1b450b484b381b36153b65254b163b153b143b140b1b671b251b731b03161b0)) = box19941_30_gram43_run0 := by decide +kernel

private def box19941_30_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram43_run0.bind (run row19941Orientation.signs 6 0x64988496869486b084b064b0))).map Grid.toRows)
private def box19941_30_gram43_run32 : Option (Grid 12) := box19941_30_gram43_run32Rows.map Grid.ofRows
private theorem box19941_30_gram43_run32_eq : (box19941_30_gram43_run0.bind (run row19941Orientation.signs 6 0x64988496869486b084b064b0)) = box19941_30_gram43_run32 := by decide +kernel

private theorem box19941_30_gram43_run : box19941_30_gram41_right.bind (run row19941Orientation.signs 38 0x64988496869486b084b064b0b680b64086946052653263b160b150b1b671803184b064b061b0324071ba42b5a1b450b484b381b36153b65254b163b153b143b140b1b671b251b731b03161b0) = box19941_30_gram43_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x64988496869486b084b064b0b680b64086946052653263b160b150b1b671803184b064b061b0324071ba42b5a1b450b484b381b36153b65254b163b153b143b140b1b671b251b731b03161b0 box19941_30_gram43_run0_eq (box19941_30_gram43_run32_eq)

def box19941_30_gram43 : Tree 12 := .close 38 0x64988496869486b084b064b0b680b64086946052653263b160b150b1b671803184b064b061b0324071ba42b5a1b450b484b381b36153b65254b163b153b143b140b1b671b251b731b03161b0
private theorem box19941_30_gram43_checked : box19941_30_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram41_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram43_run (by decide +kernel)

def box19941_30_gram41 : Tree 12 := .split 5 0xb67161b0b652b671b251 1 11 (35490052195551) box19941_30_gram42 box19941_30_gram43
private theorem box19941_30_gram41_checked : box19941_30_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram40_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram41_run box19941_30_gram41_left_eq box19941_30_gram41_right_eq box19941_30_gram42_checked box19941_30_gram43_checked

private def box19941_30_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram40_right.bind (run row19941Orientation.signs 32 0x6375617542532153b6526152653242b1b2513240213063754253653242b1324021306375653242b1b25163759384653284b032402130637581734253215365328031324075ba637587b371b38173b0734253653263b142b140b1b7a1b671b25161b075ba617575b487b375b371b3b073a5b174b170b1b7a1b671954174ba71baa1b491b454b143b1))).map Grid.toRows)
private def box19941_30_gram44_run0 : Option (Grid 12) := box19941_30_gram44_run0Rows.map Grid.ofRows
private theorem box19941_30_gram44_run0_eq : (box19941_30_gram40_right.bind (run row19941Orientation.signs 32 0x6375617542532153b6526152653242b1b2513240213063754253653242b1324021306375653242b1b25163759384653284b032402130637581734253215365328031324075ba637587b371b38173b0734253653263b142b140b1b7a1b671b25161b075ba617575b487b375b371b3b073a5b174b170b1b7a1b671954174ba71baa1b491b454b143b1)) = box19941_30_gram44_run0 := by decide +kernel

private def box19941_30_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram44_run0.bind (run row19941Orientation.signs 32 0x6375617542532153b6526152653242b1b2513240213063754253653242b1324021306375653242b1b25163759384653284b032402130637581734253215365328031324075ba6375))).map Grid.toRows)
private def box19941_30_gram44_run32 : Option (Grid 12) := box19941_30_gram44_run32Rows.map Grid.ofRows
private theorem box19941_30_gram44_run32_eq : (box19941_30_gram44_run0.bind (run row19941Orientation.signs 32 0x6375617542532153b6526152653242b1b2513240213063754253653242b1324021306375653242b1b25163759384653284b032402130637581734253215365328031324075ba6375)) = box19941_30_gram44_run32 := by decide +kernel

private def box19941_30_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram44_run32.bind (run row19941Orientation.signs 4 0x6375617542532153))).map Grid.toRows)
private def box19941_30_gram44_run64 : Option (Grid 12) := box19941_30_gram44_run64Rows.map Grid.ofRows
private theorem box19941_30_gram44_run64_eq : (box19941_30_gram44_run32.bind (run row19941Orientation.signs 4 0x6375617542532153)) = box19941_30_gram44_run64 := by decide +kernel

private theorem box19941_30_gram44_run : box19941_30_gram40_right.bind (run row19941Orientation.signs 68 0x6375617542532153b6526152653242b1b2513240213063754253653242b1324021306375653242b1b25163759384653284b032402130637581734253215365328031324075ba637587b371b38173b0734253653263b142b140b1b7a1b671b25161b075ba617575b487b375b371b3b073a5b174b170b1b7a1b671954174ba71baa1b491b454b143b1) = box19941_30_gram44_run64 :=
  run_from_eq row19941Orientation.signs 32 36 0x6375617542532153b6526152653242b1b2513240213063754253653242b1324021306375653242b1b25163759384653284b032402130637581734253215365328031324075ba637587b371b38173b0734253653263b142b140b1b7a1b671b25161b075ba617575b487b375b371b3b073a5b174b170b1b7a1b671954174ba71baa1b491b454b143b1 box19941_30_gram44_run0_eq (run_from_eq row19941Orientation.signs 32 4 0x6375617542532153b6526152653242b1b2513240213063754253653242b1324021306375653242b1b25163759384653284b032402130637581734253215365328031324075ba6375 box19941_30_gram44_run32_eq (box19941_30_gram44_run64_eq))

private def box19941_30_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram44_run64 0 0 1 11 (35490052195551) false).map Grid.toRows)
private def box19941_30_gram44_left : Option (Grid 12) := box19941_30_gram44_leftRows.map Grid.ofRows
private theorem box19941_30_gram44_left_eq : splitChild? row19941Orientation.signs box19941_30_gram44_run64 0 0 1 11 (35490052195551) false = box19941_30_gram44_left := by decide +kernel

private def box19941_30_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram44_run64 0 0 1 11 (35490052195551) true).map Grid.toRows)
private def box19941_30_gram44_right : Option (Grid 12) := box19941_30_gram44_rightRows.map Grid.ofRows
private theorem box19941_30_gram44_right_eq : splitChild? row19941Orientation.signs box19941_30_gram44_run64 0 0 1 11 (35490052195551) true = box19941_30_gram44_right := by decide +kernel

private def box19941_30_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram44_left.bind (run row19941Orientation.signs 15 0x10535362502121303210215353623240425354b153b143b142b140b1b031))).map Grid.toRows)
private def box19941_30_gram45_run0 : Option (Grid 12) := box19941_30_gram45_run0Rows.map Grid.ofRows
private theorem box19941_30_gram45_run0_eq : (box19941_30_gram44_left.bind (run row19941Orientation.signs 15 0x10535362502121303210215353623240425354b153b143b142b140b1b031)) = box19941_30_gram45_run0 := by decide +kernel

private theorem box19941_30_gram45_run : box19941_30_gram44_left.bind (run row19941Orientation.signs 15 0x10535362502121303210215353623240425354b153b143b142b140b1b031) = box19941_30_gram45_run0 :=
  box19941_30_gram45_run0_eq

def box19941_30_gram45 : Tree 12 := .close 15 0x10535362502121303210215353623240425354b153b143b142b140b1b031
private theorem box19941_30_gram45_checked : box19941_30_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram44_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram45_run (by decide +kernel)

private def box19941_30_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram44_right.bind (run row19941Orientation.signs 32 0x9187879681969176869597858675976571b461b491849574917487b381736152653285b175b174b1b7a1b671753184b061b03240213074ba71ba649842b5867563759765b26575b4a1b48694957497b387b384b381b3b07395436052653285b175b174b164b154b153b143b160b140b1b7a1b671b251b731b031502132402130))).map Grid.toRows)
private def box19941_30_gram46_run0 : Option (Grid 12) := box19941_30_gram46_run0Rows.map Grid.ofRows
private theorem box19941_30_gram46_run0_eq : (box19941_30_gram44_right.bind (run row19941Orientation.signs 32 0x9187879681969176869597858675976571b461b491849574917487b381736152653285b175b174b1b7a1b671753184b061b03240213074ba71ba649842b5867563759765b26575b4a1b48694957497b387b384b381b3b07395436052653285b175b174b164b154b153b143b160b140b1b7a1b671b251b731b031502132402130)) = box19941_30_gram46_run0 := by decide +kernel

private def box19941_30_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram46_run0.bind (run row19941Orientation.signs 32 0x9187879681969176869597858675976571b461b491849574917487b381736152653285b175b174b1b7a1b671753184b061b03240213074ba71ba649842b58675))).map Grid.toRows)
private def box19941_30_gram46_run32 : Option (Grid 12) := box19941_30_gram46_run32Rows.map Grid.ofRows
private theorem box19941_30_gram46_run32_eq : (box19941_30_gram46_run0.bind (run row19941Orientation.signs 32 0x9187879681969176869597858675976571b461b491849574917487b381736152653285b175b174b1b7a1b671753184b061b03240213074ba71ba649842b58675)) = box19941_30_gram46_run32 := by decide +kernel

private theorem box19941_30_gram46_run : box19941_30_gram44_right.bind (run row19941Orientation.signs 64 0x9187879681969176869597858675976571b461b491849574917487b381736152653285b175b174b1b7a1b671753184b061b03240213074ba71ba649842b5867563759765b26575b4a1b48694957497b387b384b381b3b07395436052653285b175b174b164b154b153b143b160b140b1b7a1b671b251b731b031502132402130) = box19941_30_gram46_run32 :=
  run_from_eq row19941Orientation.signs 32 32 0x9187879681969176869597858675976571b461b491849574917487b381736152653285b175b174b1b7a1b671753184b061b03240213074ba71ba649842b5867563759765b26575b4a1b48694957497b387b384b381b3b07395436052653285b175b174b164b154b153b143b160b140b1b7a1b671b251b731b031502132402130 box19941_30_gram46_run0_eq (box19941_30_gram46_run32_eq)

def box19941_30_gram46 : Tree 12 := .close 64 0x9187879681969176869597858675976571b461b491849574917487b381736152653285b175b174b1b7a1b671753184b061b03240213074ba71ba649842b5867563759765b26575b4a1b48694957497b387b384b381b3b07395436052653285b175b174b164b154b153b143b160b140b1b7a1b671b251b731b031502132402130
private theorem box19941_30_gram46_checked : box19941_30_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram44_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram46_run (by decide +kernel)

def box19941_30_gram44 : Tree 12 := .split 68 0x6375617542532153b6526152653242b1b2513240213063754253653242b1324021306375653242b1b25163759384653284b032402130637581734253215365328031324075ba637587b371b38173b0734253653263b142b140b1b7a1b671b25161b075ba617575b487b375b371b3b073a5b174b170b1b7a1b671954174ba71baa1b491b454b143b1 1 11 (35490052195551) box19941_30_gram45 box19941_30_gram46
private theorem box19941_30_gram44_checked : box19941_30_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram40_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram44_run box19941_30_gram44_left_eq box19941_30_gram44_right_eq box19941_30_gram45_checked box19941_30_gram46_checked

def box19941_30_gram40 : Tree 12 := .split 6 0x43b081b3b65240b1b731b031 4 11 (63558453405296) box19941_30_gram41 box19941_30_gram44
private theorem box19941_30_gram40_checked : box19941_30_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram39_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram40_run box19941_30_gram40_left_eq box19941_30_gram40_right_eq box19941_30_gram41_checked box19941_30_gram44_checked

private def box19941_30_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram39_right.bind (run row19941Orientation.signs 9 0xb031b073708181b365b2b652b671b251b731))).map Grid.toRows)
private def box19941_30_gram47_run0 : Option (Grid 12) := box19941_30_gram47_run0Rows.map Grid.ofRows
private theorem box19941_30_gram47_run0_eq : (box19941_30_gram39_right.bind (run row19941Orientation.signs 9 0xb031b073708181b365b2b652b671b251b731)) = box19941_30_gram47_run0 := by decide +kernel

private theorem box19941_30_gram47_run : box19941_30_gram39_right.bind (run row19941Orientation.signs 9 0xb031b073708181b365b2b652b671b251b731) = box19941_30_gram47_run0 :=
  box19941_30_gram47_run0_eq

private def box19941_30_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram47_run0 0 0 4 11 (63558453405296) false).map Grid.toRows)
private def box19941_30_gram47_left : Option (Grid 12) := box19941_30_gram47_leftRows.map Grid.ofRows
private theorem box19941_30_gram47_left_eq : splitChild? row19941Orientation.signs box19941_30_gram47_run0 0 0 4 11 (63558453405296) false = box19941_30_gram47_left := by decide +kernel

private def box19941_30_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram47_run0 0 0 4 11 (63558453405296) true).map Grid.toRows)
private def box19941_30_gram47_right : Option (Grid 12) := box19941_30_gram47_rightRows.map Grid.ofRows
private theorem box19941_30_gram47_right_eq : splitChild? row19941Orientation.signs box19941_30_gram47_run0 0 0 4 11 (63558453405296) true = box19941_30_gram47_right := by decide +kernel

private def box19941_30_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram47_left.bind (run row19941Orientation.signs 14 0x61b060b4b67164b061b0605284b043b071ba42b5a1b450b454b140b1))).map Grid.toRows)
private def box19941_30_gram48_run0 : Option (Grid 12) := box19941_30_gram48_run0Rows.map Grid.ofRows
private theorem box19941_30_gram48_run0_eq : (box19941_30_gram47_left.bind (run row19941Orientation.signs 14 0x61b060b4b67164b061b0605284b043b071ba42b5a1b450b454b140b1)) = box19941_30_gram48_run0 := by decide +kernel

private theorem box19941_30_gram48_run : box19941_30_gram47_left.bind (run row19941Orientation.signs 14 0x61b060b4b67164b061b0605284b043b071ba42b5a1b450b454b140b1) = box19941_30_gram48_run0 :=
  box19941_30_gram48_run0_eq

private def box19941_30_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram48_run0 0 0 1 11 (46717412679449) false).map Grid.toRows)
private def box19941_30_gram48_left : Option (Grid 12) := box19941_30_gram48_leftRows.map Grid.ofRows
private theorem box19941_30_gram48_left_eq : splitChild? row19941Orientation.signs box19941_30_gram48_run0 0 0 1 11 (46717412679449) false = box19941_30_gram48_left := by decide +kernel

private def box19941_30_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram48_run0 0 0 1 11 (46717412679449) true).map Grid.toRows)
private def box19941_30_gram48_right : Option (Grid 12) := box19941_30_gram48_rightRows.map Grid.ofRows
private theorem box19941_30_gram48_right_eq : splitChild? row19941Orientation.signs box19941_30_gram48_run0 0 0 1 11 (46717412679449) true = box19941_30_gram48_right := by decide +kernel

private def box19941_30_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram48_left.bind (run row19941Orientation.signs 32 0x908686946094908490626052653260b16351904186b084b064b061b0b680b64061b460b4869491849243b65260526532b251b631803184b064b061b03240632081b3425380436052653254b163b153b143b150b140b1b671b731b03181b061b0))).map Grid.toRows)
private def box19941_30_gram49_run0 : Option (Grid 12) := box19941_30_gram49_run0Rows.map Grid.ofRows
private theorem box19941_30_gram49_run0_eq : (box19941_30_gram48_left.bind (run row19941Orientation.signs 32 0x908686946094908490626052653260b16351904186b084b064b061b0b680b64061b460b4869491849243b65260526532b251b631803184b064b061b03240632081b3425380436052653254b163b153b143b150b140b1b671b731b03181b061b0)) = box19941_30_gram49_run0 := by decide +kernel

private def box19941_30_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram49_run0.bind (run row19941Orientation.signs 16 0x908686946094908490626052653260b16351904186b084b064b061b0b680b640))).map Grid.toRows)
private def box19941_30_gram49_run32 : Option (Grid 12) := box19941_30_gram49_run32Rows.map Grid.ofRows
private theorem box19941_30_gram49_run32_eq : (box19941_30_gram49_run0.bind (run row19941Orientation.signs 16 0x908686946094908490626052653260b16351904186b084b064b061b0b680b640)) = box19941_30_gram49_run32 := by decide +kernel

private theorem box19941_30_gram49_run : box19941_30_gram48_left.bind (run row19941Orientation.signs 48 0x908686946094908490626052653260b16351904186b084b064b061b0b680b64061b460b4869491849243b65260526532b251b631803184b064b061b03240632081b3425380436052653254b163b153b143b150b140b1b671b731b03181b061b0) = box19941_30_gram49_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x908686946094908490626052653260b16351904186b084b064b061b0b680b64061b460b4869491849243b65260526532b251b631803184b064b061b03240632081b3425380436052653254b163b153b143b150b140b1b671b731b03181b061b0 box19941_30_gram49_run0_eq (box19941_30_gram49_run32_eq)

def box19941_30_gram49 : Tree 12 := .close 48 0x908686946094908490626052653260b16351904186b084b064b061b0b680b64061b460b4869491849243b65260526532b251b631803184b064b061b03240632081b3425380436052653254b163b153b143b150b140b1b671b731b03181b061b0
private theorem box19941_30_gram49_checked : box19941_30_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram48_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram49_run (by decide +kernel)

private def box19941_30_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram48_right.bind (run row19941Orientation.signs 32 0x30b8b398b098b0948094b98390626052653260b140b1b0519231803184b091b0b980b6806350b94093402130321093b821b5b26561b486949184908481b3804390625062b6526052653264b160b1b6716351b251904184b081b061b0b9402130321021b5b26561b491849243804390626052653260b1b67163515341904184b064b061b0324071ba42b5b26561b4918484b381b39243b6526052653254b163b153b143b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_30_gram50_run0 : Option (Grid 12) := box19941_30_gram50_run0Rows.map Grid.ofRows
private theorem box19941_30_gram50_run0_eq : (box19941_30_gram48_right.bind (run row19941Orientation.signs 32 0x30b8b398b098b0948094b98390626052653260b140b1b0519231803184b091b0b980b6806350b94093402130321093b821b5b26561b486949184908481b3804390625062b6526052653264b160b1b6716351b251904184b081b061b0b9402130321021b5b26561b491849243804390626052653260b1b67163515341904184b064b061b0324071ba42b5b26561b4918484b381b39243b6526052653254b163b153b143b150b140b1b671b251b731b031)) = box19941_30_gram50_run0 := by decide +kernel

private def box19941_30_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram50_run0.bind (run row19941Orientation.signs 32 0x30b8b398b098b0948094b98390626052653260b140b1b0519231803184b091b0b980b6806350b94093402130321093b821b5b26561b486949184908481b3804390625062b6526052653264b160b1b6716351b251904184b081b061b0b9402130321021b5b26561b49184924380439062))).map Grid.toRows)
private def box19941_30_gram50_run32 : Option (Grid 12) := box19941_30_gram50_run32Rows.map Grid.ofRows
private theorem box19941_30_gram50_run32_eq : (box19941_30_gram50_run0.bind (run row19941Orientation.signs 32 0x30b8b398b098b0948094b98390626052653260b140b1b0519231803184b091b0b980b6806350b94093402130321093b821b5b26561b486949184908481b3804390625062b6526052653264b160b1b6716351b251904184b081b061b0b9402130321021b5b26561b49184924380439062)) = box19941_30_gram50_run32 := by decide +kernel

private def box19941_30_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram50_run32.bind (run row19941Orientation.signs 24 0x30b8b398b098b0948094b98390626052653260b140b1b0519231803184b091b0b980b6806350b94093402130321093b8))).map Grid.toRows)
private def box19941_30_gram50_run64 : Option (Grid 12) := box19941_30_gram50_run64Rows.map Grid.ofRows
private theorem box19941_30_gram50_run64_eq : (box19941_30_gram50_run32.bind (run row19941Orientation.signs 24 0x30b8b398b098b0948094b98390626052653260b140b1b0519231803184b091b0b980b6806350b94093402130321093b8)) = box19941_30_gram50_run64 := by decide +kernel

private theorem box19941_30_gram50_run : box19941_30_gram48_right.bind (run row19941Orientation.signs 88 0x30b8b398b098b0948094b98390626052653260b140b1b0519231803184b091b0b980b6806350b94093402130321093b821b5b26561b486949184908481b3804390625062b6526052653264b160b1b6716351b251904184b081b061b0b9402130321021b5b26561b491849243804390626052653260b1b67163515341904184b064b061b0324071ba42b5b26561b4918484b381b39243b6526052653254b163b153b143b150b140b1b671b251b731b031) = box19941_30_gram50_run64 :=
  run_from_eq row19941Orientation.signs 32 56 0x30b8b398b098b0948094b98390626052653260b140b1b0519231803184b091b0b980b6806350b94093402130321093b821b5b26561b486949184908481b3804390625062b6526052653264b160b1b6716351b251904184b081b061b0b9402130321021b5b26561b491849243804390626052653260b1b67163515341904184b064b061b0324071ba42b5b26561b4918484b381b39243b6526052653254b163b153b143b150b140b1b671b251b731b031 box19941_30_gram50_run0_eq (run_from_eq row19941Orientation.signs 32 24 0x30b8b398b098b0948094b98390626052653260b140b1b0519231803184b091b0b980b6806350b94093402130321093b821b5b26561b486949184908481b3804390625062b6526052653264b160b1b6716351b251904184b081b061b0b9402130321021b5b26561b49184924380439062 box19941_30_gram50_run32_eq (box19941_30_gram50_run64_eq))

def box19941_30_gram50 : Tree 12 := .close 88 0x30b8b398b098b0948094b98390626052653260b140b1b0519231803184b091b0b980b6806350b94093402130321093b821b5b26561b486949184908481b3804390625062b6526052653264b160b1b6716351b251904184b081b061b0b9402130321021b5b26561b491849243804390626052653260b1b67163515341904184b064b061b0324071ba42b5b26561b4918484b381b39243b6526052653254b163b153b143b150b140b1b671b251b731b031
private theorem box19941_30_gram50_checked : box19941_30_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram48_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram50_run (by decide +kernel)

def box19941_30_gram48 : Tree 12 := .split 14 0x61b060b4b67164b061b0605284b043b071ba42b5a1b450b454b140b1 1 11 (46717412679449) box19941_30_gram49 box19941_30_gram50
private theorem box19941_30_gram48_checked : box19941_30_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram47_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram48_run box19941_30_gram48_left_eq box19941_30_gram48_right_eq box19941_30_gram49_checked box19941_30_gram50_checked

private def box19941_30_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram47_right.bind (run row19941Orientation.signs 3 0x74ba71baa1b4))).map Grid.toRows)
private def box19941_30_gram51_run0 : Option (Grid 12) := box19941_30_gram51_run0Rows.map Grid.ofRows
private theorem box19941_30_gram51_run0_eq : (box19941_30_gram47_right.bind (run row19941Orientation.signs 3 0x74ba71baa1b4)) = box19941_30_gram51_run0 := by decide +kernel

private theorem box19941_30_gram51_run : box19941_30_gram47_right.bind (run row19941Orientation.signs 3 0x74ba71baa1b4) = box19941_30_gram51_run0 :=
  box19941_30_gram51_run0_eq

private def box19941_30_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram51_run0 0 0 1 11 (46717412679449) false).map Grid.toRows)
private def box19941_30_gram51_left : Option (Grid 12) := box19941_30_gram51_leftRows.map Grid.ofRows
private theorem box19941_30_gram51_left_eq : splitChild? row19941Orientation.signs box19941_30_gram51_run0 0 0 1 11 (46717412679449) false = box19941_30_gram51_left := by decide +kernel

private def box19941_30_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram51_run0 0 0 1 11 (46717412679449) true).map Grid.toRows)
private def box19941_30_gram51_right : Option (Grid 12) := box19941_30_gram51_rightRows.map Grid.ofRows
private theorem box19941_30_gram51_right_eq : splitChild? row19941Orientation.signs box19941_30_gram51_run0 0 0 1 11 (46717412679449) true = box19941_30_gram51_right := by decide +kernel

private def box19941_30_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram51_left.bind (run row19941Orientation.signs 7 0xb74174ba71baa1b474b1b7a1b731))).map Grid.toRows)
private def box19941_30_gram52_run0 : Option (Grid 12) := box19941_30_gram52_run0Rows.map Grid.ofRows
private theorem box19941_30_gram52_run0_eq : (box19941_30_gram51_left.bind (run row19941Orientation.signs 7 0xb74174ba71baa1b474b1b7a1b731)) = box19941_30_gram52_run0 := by decide +kernel

private theorem box19941_30_gram52_run : box19941_30_gram51_left.bind (run row19941Orientation.signs 7 0xb74174ba71baa1b474b1b7a1b731) = box19941_30_gram52_run0 :=
  box19941_30_gram52_run0_eq

def box19941_30_gram52 : Tree 12 := .close 7 0xb74174ba71baa1b474b1b7a1b731
private theorem box19941_30_gram52_checked : box19941_30_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram51_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram52_run (by decide +kernel)

private def box19941_30_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram51_right.bind (run row19941Orientation.signs 4 0xb7a474b1b7a1b731))).map Grid.toRows)
private def box19941_30_gram53_run0 : Option (Grid 12) := box19941_30_gram53_run0Rows.map Grid.ofRows
private theorem box19941_30_gram53_run0_eq : (box19941_30_gram51_right.bind (run row19941Orientation.signs 4 0xb7a474b1b7a1b731)) = box19941_30_gram53_run0 := by decide +kernel

private theorem box19941_30_gram53_run : box19941_30_gram51_right.bind (run row19941Orientation.signs 4 0xb7a474b1b7a1b731) = box19941_30_gram53_run0 :=
  box19941_30_gram53_run0_eq

def box19941_30_gram53 : Tree 12 := .close 4 0xb7a474b1b7a1b731
private theorem box19941_30_gram53_checked : box19941_30_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram51_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram53_run (by decide +kernel)

def box19941_30_gram51 : Tree 12 := .split 3 0x74ba71baa1b4 1 11 (46717412679449) box19941_30_gram52 box19941_30_gram53
private theorem box19941_30_gram51_checked : box19941_30_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram47_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram51_run box19941_30_gram51_left_eq box19941_30_gram51_right_eq box19941_30_gram52_checked box19941_30_gram53_checked

def box19941_30_gram47 : Tree 12 := .split 9 0xb031b073708181b365b2b652b671b251b731 4 11 (63558453405296) box19941_30_gram48 box19941_30_gram51
private theorem box19941_30_gram47_checked : box19941_30_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram39_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram47_run box19941_30_gram47_left_eq box19941_30_gram47_right_eq box19941_30_gram48_checked box19941_30_gram51_checked

def box19941_30_gram39 : Tree 12 := .split 3 0x817393b887b3 1 11 (41103732437500) box19941_30_gram40 box19941_30_gram47
theorem box19941_30_gram39_checked : box19941_30_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram38_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram39_run box19941_30_gram39_left_eq box19941_30_gram39_right_eq box19941_30_gram40_checked box19941_30_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
