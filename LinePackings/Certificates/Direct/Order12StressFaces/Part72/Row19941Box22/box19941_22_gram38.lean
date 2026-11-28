module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

/-! # Gram checks for row 19941 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_22_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram12_right.bind (run row19941Orientation.signs 2 0x708181b3))).map Grid.toRows)
private def box19941_22_gram38_run0 : Option (Grid 12) := box19941_22_gram38_run0Rows.map Grid.ofRows
private theorem box19941_22_gram38_run0_eq : (box19941_22_gram12_right.bind (run row19941Orientation.signs 2 0x708181b3)) = box19941_22_gram38_run0 := by decide +kernel

private theorem box19941_22_gram38_run : box19941_22_gram12_right.bind (run row19941Orientation.signs 2 0x708181b3) = box19941_22_gram38_run0 :=
  box19941_22_gram38_run0_eq

private def box19941_22_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram38_run0 0 0 4 11 (48313523612990) false).map Grid.toRows)
private def box19941_22_gram38_left : Option (Grid 12) := box19941_22_gram38_leftRows.map Grid.ofRows
private theorem box19941_22_gram38_left_eq : splitChild? row19941Orientation.signs box19941_22_gram38_run0 0 0 4 11 (48313523612990) false = box19941_22_gram38_left := by decide +kernel

private def box19941_22_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram38_run0 0 0 4 11 (48313523612990) true).map Grid.toRows)
private def box19941_22_gram38_right : Option (Grid 12) := box19941_22_gram38_rightRows.map Grid.ofRows
private theorem box19941_22_gram38_right_eq : splitChild? row19941Orientation.signs box19941_22_gram38_run0 0 0 4 11 (48313523612990) true = box19941_22_gram38_right := by decide +kernel

private theorem box19941_22_gram39_run : box19941_22_gram38_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram38_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram38_left

private def box19941_22_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram38_left 0 0 1 11 (59722300216936) false).map Grid.toRows)
private def box19941_22_gram39_left : Option (Grid 12) := box19941_22_gram39_leftRows.map Grid.ofRows
private theorem box19941_22_gram39_left_eq : splitChild? row19941Orientation.signs box19941_22_gram38_left 0 0 1 11 (59722300216936) false = box19941_22_gram39_left := by decide +kernel

private def box19941_22_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram38_left 0 0 1 11 (59722300216936) true).map Grid.toRows)
private def box19941_22_gram39_right : Option (Grid 12) := box19941_22_gram39_rightRows.map Grid.ofRows
private theorem box19941_22_gram39_right_eq : splitChild? row19941Orientation.signs box19941_22_gram38_left 0 0 1 11 (59722300216936) true = box19941_22_gram39_right := by decide +kernel

private def box19941_22_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram39_left.bind (run row19941Orientation.signs 9 0x215370b121303210b073215353b1b731b031))).map Grid.toRows)
private def box19941_22_gram40_run0 : Option (Grid 12) := box19941_22_gram40_run0Rows.map Grid.ofRows
private theorem box19941_22_gram40_run0_eq : (box19941_22_gram39_left.bind (run row19941Orientation.signs 9 0x215370b121303210b073215353b1b731b031)) = box19941_22_gram40_run0 := by decide +kernel

private theorem box19941_22_gram40_run : box19941_22_gram39_left.bind (run row19941Orientation.signs 9 0x215370b121303210b073215353b1b731b031) = box19941_22_gram40_run0 :=
  box19941_22_gram40_run0_eq

private def box19941_22_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram40_run0 0 0 4 11 (36904747009044) false).map Grid.toRows)
private def box19941_22_gram40_left : Option (Grid 12) := box19941_22_gram40_leftRows.map Grid.ofRows
private theorem box19941_22_gram40_left_eq : splitChild? row19941Orientation.signs box19941_22_gram40_run0 0 0 4 11 (36904747009044) false = box19941_22_gram40_left := by decide +kernel

private def box19941_22_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram40_run0 0 0 4 11 (36904747009044) true).map Grid.toRows)
private def box19941_22_gram40_right : Option (Grid 12) := box19941_22_gram40_rightRows.map Grid.ofRows
private theorem box19941_22_gram40_right_eq : splitChild? row19941Orientation.signs box19941_22_gram40_run0 0 0 4 11 (36904747009044) true = box19941_22_gram40_right := by decide +kernel

private def box19941_22_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram40_left.bind (run row19941Orientation.signs 23 0x61b440b160b487b3b07364b1a051b3412130321043baa5b4a3b4a1b42153b65254b143b1b671b251b34121303210))).map Grid.toRows)
private def box19941_22_gram41_run0 : Option (Grid 12) := box19941_22_gram41_run0Rows.map Grid.ofRows
private theorem box19941_22_gram41_run0_eq : (box19941_22_gram40_left.bind (run row19941Orientation.signs 23 0x61b440b160b487b3b07364b1a051b3412130321043baa5b4a3b4a1b42153b65254b143b1b671b251b34121303210)) = box19941_22_gram41_run0 := by decide +kernel

private theorem box19941_22_gram41_run : box19941_22_gram40_left.bind (run row19941Orientation.signs 23 0x61b440b160b487b3b07364b1a051b3412130321043baa5b4a3b4a1b42153b65254b143b1b671b251b34121303210) = box19941_22_gram41_run0 :=
  box19941_22_gram41_run0_eq

private def box19941_22_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram41_run0 0 0 3 11 (-148029501310859) false).map Grid.toRows)
private def box19941_22_gram41_left : Option (Grid 12) := box19941_22_gram41_leftRows.map Grid.ofRows
private theorem box19941_22_gram41_left_eq : splitChild? row19941Orientation.signs box19941_22_gram41_run0 0 0 3 11 (-148029501310859) false = box19941_22_gram41_left := by decide +kernel

private def box19941_22_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram41_run0 0 0 3 11 (-148029501310859) true).map Grid.toRows)
private def box19941_22_gram41_right : Option (Grid 12) := box19941_22_gram41_rightRows.map Grid.ofRows
private theorem box19941_22_gram41_right_eq : splitChild? row19941Orientation.signs box19941_22_gram41_run0 0 0 3 11 (-148029501310859) true = box19941_22_gram41_right := by decide +kernel

private def box19941_22_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram41_left.bind (run row19941Orientation.signs 32 0x809480a390626052653240b1a051a341923140315021a8b084b02130321093b8a0b460b4918481b3a0b380b38173b073215364b153b143b1a0b1b671b731b03184b06120))).map Grid.toRows)
private def box19941_22_gram42_run0 : Option (Grid 12) := box19941_22_gram42_run0Rows.map Grid.ofRows
private theorem box19941_22_gram42_run0_eq : (box19941_22_gram41_left.bind (run row19941Orientation.signs 32 0x809480a390626052653240b1a051a341923140315021a8b084b02130321093b8a0b460b4918481b3a0b380b38173b073215364b153b143b1a0b1b671b731b03184b06120)) = box19941_22_gram42_run0 := by decide +kernel

private def box19941_22_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram42_run0.bind (run row19941Orientation.signs 2 0x809480a3))).map Grid.toRows)
private def box19941_22_gram42_run32 : Option (Grid 12) := box19941_22_gram42_run32Rows.map Grid.ofRows
private theorem box19941_22_gram42_run32_eq : (box19941_22_gram42_run0.bind (run row19941Orientation.signs 2 0x809480a3)) = box19941_22_gram42_run32 := by decide +kernel

private theorem box19941_22_gram42_run : box19941_22_gram41_left.bind (run row19941Orientation.signs 34 0x809480a390626052653240b1a051a341923140315021a8b084b02130321093b8a0b460b4918481b3a0b380b38173b073215364b153b143b1a0b1b671b731b03184b06120) = box19941_22_gram42_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x809480a390626052653240b1a051a341923140315021a8b084b02130321093b8a0b460b4918481b3a0b380b38173b073215364b153b143b1a0b1b671b731b03184b06120 box19941_22_gram42_run0_eq (box19941_22_gram42_run32_eq)

def box19941_22_gram42 : Tree 12 := .close 34 0x809480a390626052653240b1a051a341923140315021a8b084b02130321093b8a0b460b4918481b3a0b380b38173b073215364b153b143b1a0b1b671b731b03184b06120
private theorem box19941_22_gram42_checked : box19941_22_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram41_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram42_run (by decide +kernel)

private def box19941_22_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram41_right.bind (run row19941Orientation.signs 29 0x409880949062923193b860b4b671b94061209062923160b49184b67184b0612060b4718381736052653263b150b140b1612060b487b381b3b073))).map Grid.toRows)
private def box19941_22_gram43_run0 : Option (Grid 12) := box19941_22_gram43_run0Rows.map Grid.ofRows
private theorem box19941_22_gram43_run0_eq : (box19941_22_gram41_right.bind (run row19941Orientation.signs 29 0x409880949062923193b860b4b671b94061209062923160b49184b67184b0612060b4718381736052653263b150b140b1612060b487b381b3b073)) = box19941_22_gram43_run0 := by decide +kernel

private theorem box19941_22_gram43_run : box19941_22_gram41_right.bind (run row19941Orientation.signs 29 0x409880949062923193b860b4b671b94061209062923160b49184b67184b0612060b4718381736052653263b150b140b1612060b487b381b3b073) = box19941_22_gram43_run0 :=
  box19941_22_gram43_run0_eq

def box19941_22_gram43 : Tree 12 := .close 29 0x409880949062923193b860b4b671b94061209062923160b49184b67184b0612060b4718381736052653263b150b140b1612060b487b381b3b073
private theorem box19941_22_gram43_checked : box19941_22_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram41_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram43_run (by decide +kernel)

def box19941_22_gram41 : Tree 12 := .split 23 0x61b440b160b487b3b07364b1a051b3412130321043baa5b4a3b4a1b42153b65254b143b1b671b251b34121303210 3 11 (-148029501310859) box19941_22_gram42 box19941_22_gram43
private theorem box19941_22_gram41_checked : box19941_22_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram40_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram41_run box19941_22_gram41_left_eq box19941_22_gram41_right_eq box19941_22_gram42_checked box19941_22_gram43_checked

private def box19941_22_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram40_right.bind (run row19941Orientation.signs 13 0x61b484b064b140b16120b073b34160b4b65243b140b1b671b251))).map Grid.toRows)
private def box19941_22_gram44_run0 : Option (Grid 12) := box19941_22_gram44_run0Rows.map Grid.ofRows
private theorem box19941_22_gram44_run0_eq : (box19941_22_gram40_right.bind (run row19941Orientation.signs 13 0x61b484b064b140b16120b073b34160b4b65243b140b1b671b251)) = box19941_22_gram44_run0 := by decide +kernel

private theorem box19941_22_gram44_run : box19941_22_gram40_right.bind (run row19941Orientation.signs 13 0x61b484b064b140b16120b073b34160b4b65243b140b1b671b251) = box19941_22_gram44_run0 :=
  box19941_22_gram44_run0_eq

private def box19941_22_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram44_run0 0 0 3 11 (-148372150703174) false).map Grid.toRows)
private def box19941_22_gram44_left : Option (Grid 12) := box19941_22_gram44_leftRows.map Grid.ofRows
private theorem box19941_22_gram44_left_eq : splitChild? row19941Orientation.signs box19941_22_gram44_run0 0 0 3 11 (-148372150703174) false = box19941_22_gram44_left := by decide +kernel

private def box19941_22_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram44_run0 0 0 3 11 (-148372150703174) true).map Grid.toRows)
private def box19941_22_gram44_right : Option (Grid 12) := box19941_22_gram44_rightRows.map Grid.ofRows
private theorem box19941_22_gram44_right_eq : splitChild? row19941Orientation.signs box19941_22_gram44_run0 0 0 3 11 (-148372150703174) true = box19941_22_gram44_right := by decide +kernel

private def box19941_22_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram44_left.bind (run row19941Orientation.signs 27 0x809480b3b07390626052653240b1b34192319031502184b02130321093b860b4918481b380b3b073215364b153b143b1b671b731b031))).map Grid.toRows)
private def box19941_22_gram45_run0 : Option (Grid 12) := box19941_22_gram45_run0Rows.map Grid.ofRows
private theorem box19941_22_gram45_run0_eq : (box19941_22_gram44_left.bind (run row19941Orientation.signs 27 0x809480b3b07390626052653240b1b34192319031502184b02130321093b860b4918481b380b3b073215364b153b143b1b671b731b031)) = box19941_22_gram45_run0 := by decide +kernel

private theorem box19941_22_gram45_run : box19941_22_gram44_left.bind (run row19941Orientation.signs 27 0x809480b3b07390626052653240b1b34192319031502184b02130321093b860b4918481b380b3b073215364b153b143b1b671b731b031) = box19941_22_gram45_run0 :=
  box19941_22_gram45_run0_eq

def box19941_22_gram45 : Tree 12 := .close 27 0x809480b3b07390626052653240b1b34192319031502184b02130321093b860b4918481b380b3b073215364b153b143b1b671b731b031
private theorem box19941_22_gram45_checked : box19941_22_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram44_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram45_run (by decide +kernel)

private def box19941_22_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram44_right.bind (run row19941Orientation.signs 13 0x9231903184b060b491847183817340b1b67184b087b381b3b073))).map Grid.toRows)
private def box19941_22_gram46_run0 : Option (Grid 12) := box19941_22_gram46_run0Rows.map Grid.ofRows
private theorem box19941_22_gram46_run0_eq : (box19941_22_gram44_right.bind (run row19941Orientation.signs 13 0x9231903184b060b491847183817340b1b67184b087b381b3b073)) = box19941_22_gram46_run0 := by decide +kernel

private theorem box19941_22_gram46_run : box19941_22_gram44_right.bind (run row19941Orientation.signs 13 0x9231903184b060b491847183817340b1b67184b087b381b3b073) = box19941_22_gram46_run0 :=
  box19941_22_gram46_run0_eq

private def box19941_22_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram46_run0 0 0 1 11 (54017911914963) false).map Grid.toRows)
private def box19941_22_gram46_left : Option (Grid 12) := box19941_22_gram46_leftRows.map Grid.ofRows
private theorem box19941_22_gram46_left_eq : splitChild? row19941Orientation.signs box19941_22_gram46_run0 0 0 1 11 (54017911914963) false = box19941_22_gram46_left := by decide +kernel

private def box19941_22_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram46_run0 0 0 1 11 (54017911914963) true).map Grid.toRows)
private def box19941_22_gram46_right : Option (Grid 12) := box19941_22_gram46_rightRows.map Grid.ofRows
private theorem box19941_22_gram46_right_eq : splitChild? row19941Orientation.signs box19941_22_gram46_run0 0 0 1 11 (54017911914963) true = box19941_22_gram46_right := by decide +kernel

private def box19941_22_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram46_left.bind (run row19941Orientation.signs 28 0x809490629271976172619184976464b184b021306120321074ba61b460b42153b6526052653274b163b153b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_22_gram47_run0 : Option (Grid 12) := box19941_22_gram47_run0Rows.map Grid.ofRows
private theorem box19941_22_gram47_run0_eq : (box19941_22_gram46_left.bind (run row19941Orientation.signs 28 0x809490629271976172619184976464b184b021306120321074ba61b460b42153b6526052653274b163b153b150b140b1b671b251b731b031)) = box19941_22_gram47_run0 := by decide +kernel

private theorem box19941_22_gram47_run : box19941_22_gram46_left.bind (run row19941Orientation.signs 28 0x809490629271976172619184976464b184b021306120321074ba61b460b42153b6526052653274b163b153b150b140b1b671b251b731b031) = box19941_22_gram47_run0 :=
  box19941_22_gram47_run0_eq

def box19941_22_gram47 : Tree 12 := .close 28 0x809490629271976172619184976464b184b021306120321074ba61b460b42153b6526052653274b163b153b150b140b1b671b251b731b031
private theorem box19941_22_gram47_checked : box19941_22_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram46_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram47_run (by decide +kernel)

private def box19941_22_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram46_right.bind (run row19941Orientation.signs 32 0x809480739062605292b150b140b1b25184b0b94021303210b26560b49184908487b381b380b370b3b07321539062b6526052653263b153b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_22_gram48_run0 : Option (Grid 12) := box19941_22_gram48_run0Rows.map Grid.ofRows
private theorem box19941_22_gram48_run0_eq : (box19941_22_gram46_right.bind (run row19941Orientation.signs 32 0x809480739062605292b150b140b1b25184b0b94021303210b26560b49184908487b381b380b370b3b07321539062b6526052653263b153b150b140b1b671b251b731b031)) = box19941_22_gram48_run0 := by decide +kernel

private def box19941_22_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram48_run0.bind (run row19941Orientation.signs 2 0x80948073))).map Grid.toRows)
private def box19941_22_gram48_run32 : Option (Grid 12) := box19941_22_gram48_run32Rows.map Grid.ofRows
private theorem box19941_22_gram48_run32_eq : (box19941_22_gram48_run0.bind (run row19941Orientation.signs 2 0x80948073)) = box19941_22_gram48_run32 := by decide +kernel

private theorem box19941_22_gram48_run : box19941_22_gram46_right.bind (run row19941Orientation.signs 34 0x809480739062605292b150b140b1b25184b0b94021303210b26560b49184908487b381b380b370b3b07321539062b6526052653263b153b150b140b1b671b251b731b031) = box19941_22_gram48_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x809480739062605292b150b140b1b25184b0b94021303210b26560b49184908487b381b380b370b3b07321539062b6526052653263b153b150b140b1b671b251b731b031 box19941_22_gram48_run0_eq (box19941_22_gram48_run32_eq)

def box19941_22_gram48 : Tree 12 := .close 34 0x809480739062605292b150b140b1b25184b0b94021303210b26560b49184908487b381b380b370b3b07321539062b6526052653263b153b150b140b1b671b251b731b031
private theorem box19941_22_gram48_checked : box19941_22_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram46_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram48_run (by decide +kernel)

def box19941_22_gram46 : Tree 12 := .split 13 0x9231903184b060b491847183817340b1b67184b087b381b3b073 1 11 (54017911914963) box19941_22_gram47 box19941_22_gram48
private theorem box19941_22_gram46_checked : box19941_22_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram44_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram46_run box19941_22_gram46_left_eq box19941_22_gram46_right_eq box19941_22_gram47_checked box19941_22_gram48_checked

def box19941_22_gram44 : Tree 12 := .split 13 0x61b484b064b140b16120b073b34160b4b65243b140b1b671b251 3 11 (-148372150703174) box19941_22_gram45 box19941_22_gram46
private theorem box19941_22_gram44_checked : box19941_22_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram40_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram44_run box19941_22_gram44_left_eq box19941_22_gram44_right_eq box19941_22_gram45_checked box19941_22_gram46_checked

def box19941_22_gram40 : Tree 12 := .split 9 0x215370b121303210b073215353b1b731b031 4 11 (36904747009044) box19941_22_gram41 box19941_22_gram44
private theorem box19941_22_gram40_checked : box19941_22_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram39_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram40_run box19941_22_gram40_left_eq box19941_22_gram40_right_eq box19941_22_gram41_checked box19941_22_gram44_checked

private def box19941_22_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram39_right.bind (run row19941Orientation.signs 13 0x53625321213032106375215353626532753121303210215353b1))).map Grid.toRows)
private def box19941_22_gram49_run0 : Option (Grid 12) := box19941_22_gram49_run0Rows.map Grid.ofRows
private theorem box19941_22_gram49_run0_eq : (box19941_22_gram39_right.bind (run row19941Orientation.signs 13 0x53625321213032106375215353626532753121303210215353b1)) = box19941_22_gram49_run0 := by decide +kernel

private theorem box19941_22_gram49_run : box19941_22_gram39_right.bind (run row19941Orientation.signs 13 0x53625321213032106375215353626532753121303210215353b1) = box19941_22_gram49_run0 :=
  box19941_22_gram49_run0_eq

def box19941_22_gram49 : Tree 12 := .close 13 0x53625321213032106375215353626532753121303210215353b1
private theorem box19941_22_gram49_checked : box19941_22_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram39_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram49_run (by decide +kernel)

def box19941_22_gram39 : Tree 12 := .split 0 0x0 1 11 (59722300216936) box19941_22_gram40 box19941_22_gram49
private theorem box19941_22_gram39_checked : box19941_22_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram38_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram39_run box19941_22_gram39_left_eq box19941_22_gram39_right_eq box19941_22_gram40_checked box19941_22_gram49_checked

private theorem box19941_22_gram50_run : box19941_22_gram38_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram38_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram38_right

private def box19941_22_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram38_right 0 0 1 11 (59722300216936) false).map Grid.toRows)
private def box19941_22_gram50_left : Option (Grid 12) := box19941_22_gram50_leftRows.map Grid.ofRows
private theorem box19941_22_gram50_left_eq : splitChild? row19941Orientation.signs box19941_22_gram38_right 0 0 1 11 (59722300216936) false = box19941_22_gram50_left := by decide +kernel

private def box19941_22_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram38_right 0 0 1 11 (59722300216936) true).map Grid.toRows)
private def box19941_22_gram50_right : Option (Grid 12) := box19941_22_gram50_rightRows.map Grid.ofRows
private theorem box19941_22_gram50_right_eq : splitChild? row19941Orientation.signs box19941_22_gram38_right 0 0 1 11 (59722300216936) true = box19941_22_gram50_right := by decide +kernel

private def box19941_22_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram50_left.bind (run row19941Orientation.signs 28 0x2130321021536152653263702130321060b42153b652605240b1b671b2517031502121306120321074ba71baa1b4b073215353b1b731b031))).map Grid.toRows)
private def box19941_22_gram51_run0 : Option (Grid 12) := box19941_22_gram51_run0Rows.map Grid.ofRows
private theorem box19941_22_gram51_run0_eq : (box19941_22_gram50_left.bind (run row19941Orientation.signs 28 0x2130321021536152653263702130321060b42153b652605240b1b671b2517031502121306120321074ba71baa1b4b073215353b1b731b031)) = box19941_22_gram51_run0 := by decide +kernel

private theorem box19941_22_gram51_run : box19941_22_gram50_left.bind (run row19941Orientation.signs 28 0x2130321021536152653263702130321060b42153b652605240b1b671b2517031502121306120321074ba71baa1b4b073215353b1b731b031) = box19941_22_gram51_run0 :=
  box19941_22_gram51_run0_eq

private def box19941_22_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram51_run0 0 0 3 11 (-150992513048509) false).map Grid.toRows)
private def box19941_22_gram51_left : Option (Grid 12) := box19941_22_gram51_leftRows.map Grid.ofRows
private theorem box19941_22_gram51_left_eq : splitChild? row19941Orientation.signs box19941_22_gram51_run0 0 0 3 11 (-150992513048509) false = box19941_22_gram51_left := by decide +kernel

private def box19941_22_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram51_run0 0 0 3 11 (-150992513048509) true).map Grid.toRows)
private def box19941_22_gram51_right : Option (Grid 12) := box19941_22_gram51_rightRows.map Grid.ofRows
private theorem box19941_22_gram51_right_eq : splitChild? row19941Orientation.signs box19941_22_gram51_run0 0 0 3 11 (-150992513048509) true = box19941_22_gram51_right := by decide +kernel

private def box19941_22_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram51_left.bind (run row19941Orientation.signs 26 0x61526532613263b1b6713251b341532121303210b6a76375215361526532a6b175b163b153b143b132b1b671b251b73121303210))).map Grid.toRows)
private def box19941_22_gram52_run0 : Option (Grid 12) := box19941_22_gram52_run0Rows.map Grid.ofRows
private theorem box19941_22_gram52_run0_eq : (box19941_22_gram51_left.bind (run row19941Orientation.signs 26 0x61526532613263b1b6713251b341532121303210b6a76375215361526532a6b175b163b153b143b132b1b671b251b73121303210)) = box19941_22_gram52_run0 := by decide +kernel

private theorem box19941_22_gram52_run : box19941_22_gram51_left.bind (run row19941Orientation.signs 26 0x61526532613263b1b6713251b341532121303210b6a76375215361526532a6b175b163b153b143b132b1b671b251b73121303210) = box19941_22_gram52_run0 :=
  box19941_22_gram52_run0_eq

def box19941_22_gram52 : Tree 12 := .close 26 0x61526532613263b1b6713251b341532121303210b6a76375215361526532a6b175b163b153b143b132b1b671b251b73121303210
private theorem box19941_22_gram52_checked : box19941_22_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram51_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram52_run (by decide +kernel)

private def box19941_22_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram51_right.bind (run row19941Orientation.signs 26 0x61526532637060b4b67161526532637060b4b6718173b65261526052653250b140b1b25163702130321060b487b381b3b0732153))).map Grid.toRows)
private def box19941_22_gram53_run0 : Option (Grid 12) := box19941_22_gram53_run0Rows.map Grid.ofRows
private theorem box19941_22_gram53_run0_eq : (box19941_22_gram51_right.bind (run row19941Orientation.signs 26 0x61526532637060b4b67161526532637060b4b6718173b65261526052653250b140b1b25163702130321060b487b381b3b0732153)) = box19941_22_gram53_run0 := by decide +kernel

private theorem box19941_22_gram53_run : box19941_22_gram51_right.bind (run row19941Orientation.signs 26 0x61526532637060b4b67161526532637060b4b6718173b65261526052653250b140b1b25163702130321060b487b381b3b0732153) = box19941_22_gram53_run0 :=
  box19941_22_gram53_run0_eq

private def box19941_22_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram53_run0 0 0 4 11 (59722300216936) false).map Grid.toRows)
private def box19941_22_gram53_left : Option (Grid 12) := box19941_22_gram53_leftRows.map Grid.ofRows
private theorem box19941_22_gram53_left_eq : splitChild? row19941Orientation.signs box19941_22_gram53_run0 0 0 4 11 (59722300216936) false = box19941_22_gram53_left := by decide +kernel

private def box19941_22_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram53_run0 0 0 4 11 (59722300216936) true).map Grid.toRows)
private def box19941_22_gram53_right : Option (Grid 12) := box19941_22_gram53_rightRows.map Grid.ofRows
private theorem box19941_22_gram53_right_eq : splitChild? row19941Orientation.signs box19941_22_gram53_run0 0 0 4 11 (59722300216936) true = box19941_22_gram53_right := by decide +kernel

private def box19941_22_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram53_left.bind (run row19941Orientation.signs 32 0x8170873081308094906292719761726161b460b4918497646152653264b1b671637184b0637061b480736152653274b164b1b6717031637071baa1b461b460b440b1b671))).map Grid.toRows)
private def box19941_22_gram54_run0 : Option (Grid 12) := box19941_22_gram54_run0Rows.map Grid.ofRows
private theorem box19941_22_gram54_run0_eq : (box19941_22_gram53_left.bind (run row19941Orientation.signs 32 0x8170873081308094906292719761726161b460b4918497646152653264b1b671637184b0637061b480736152653274b164b1b6717031637071baa1b461b460b440b1b671)) = box19941_22_gram54_run0 := by decide +kernel

private def box19941_22_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram54_run0.bind (run row19941Orientation.signs 2 0x81708730))).map Grid.toRows)
private def box19941_22_gram54_run32 : Option (Grid 12) := box19941_22_gram54_run32Rows.map Grid.ofRows
private theorem box19941_22_gram54_run32_eq : (box19941_22_gram54_run0.bind (run row19941Orientation.signs 2 0x81708730)) = box19941_22_gram54_run32 := by decide +kernel

private theorem box19941_22_gram54_run : box19941_22_gram53_left.bind (run row19941Orientation.signs 34 0x8170873081308094906292719761726161b460b4918497646152653264b1b671637184b0637061b480736152653274b164b1b6717031637071baa1b461b460b440b1b671) = box19941_22_gram54_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x8170873081308094906292719761726161b460b4918497646152653264b1b671637184b0637061b480736152653274b164b1b6717031637071baa1b461b460b440b1b671 box19941_22_gram54_run0_eq (box19941_22_gram54_run32_eq)

def box19941_22_gram54 : Tree 12 := .close 34 0x8170873081308094906292719761726161b460b4918497646152653264b1b671637184b0637061b480736152653274b164b1b6717031637071baa1b461b460b440b1b671
private theorem box19941_22_gram54_checked : box19941_22_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram53_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram54_run (by decide +kernel)

private def box19941_22_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram53_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4))).map Grid.toRows)
private def box19941_22_gram55_run0 : Option (Grid 12) := box19941_22_gram55_run0Rows.map Grid.ofRows
private theorem box19941_22_gram55_run0_eq : (box19941_22_gram53_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4)) = box19941_22_gram55_run0 := by decide +kernel

private theorem box19941_22_gram55_run : box19941_22_gram53_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4) = box19941_22_gram55_run0 :=
  box19941_22_gram55_run0_eq

def box19941_22_gram55 : Tree 12 := .close 2 0xb1a7a1b4
private theorem box19941_22_gram55_checked : box19941_22_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram53_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram55_run (by decide +kernel)

def box19941_22_gram53 : Tree 12 := .split 26 0x61526532637060b4b67161526532637060b4b6718173b65261526052653250b140b1b25163702130321060b487b381b3b0732153 4 11 (59722300216936) box19941_22_gram54 box19941_22_gram55
private theorem box19941_22_gram53_checked : box19941_22_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram51_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram53_run box19941_22_gram53_left_eq box19941_22_gram53_right_eq box19941_22_gram54_checked box19941_22_gram55_checked

def box19941_22_gram51 : Tree 12 := .split 28 0x2130321021536152653263702130321060b42153b652605240b1b671b2517031502121306120321074ba71baa1b4b073215353b1b731b031 3 11 (-150992513048509) box19941_22_gram52 box19941_22_gram53
private theorem box19941_22_gram51_checked : box19941_22_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram50_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram51_run box19941_22_gram51_left_eq box19941_22_gram51_right_eq box19941_22_gram52_checked box19941_22_gram53_checked

private def box19941_22_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram50_right.bind (run row19941Orientation.signs 13 0x53625321213032106375215353626532753121303210215353b1))).map Grid.toRows)
private def box19941_22_gram56_run0 : Option (Grid 12) := box19941_22_gram56_run0Rows.map Grid.ofRows
private theorem box19941_22_gram56_run0_eq : (box19941_22_gram50_right.bind (run row19941Orientation.signs 13 0x53625321213032106375215353626532753121303210215353b1)) = box19941_22_gram56_run0 := by decide +kernel

private theorem box19941_22_gram56_run : box19941_22_gram50_right.bind (run row19941Orientation.signs 13 0x53625321213032106375215353626532753121303210215353b1) = box19941_22_gram56_run0 :=
  box19941_22_gram56_run0_eq

def box19941_22_gram56 : Tree 12 := .close 13 0x53625321213032106375215353626532753121303210215353b1
private theorem box19941_22_gram56_checked : box19941_22_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram50_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram56_run (by decide +kernel)

def box19941_22_gram50 : Tree 12 := .split 0 0x0 1 11 (59722300216936) box19941_22_gram51 box19941_22_gram56
private theorem box19941_22_gram50_checked : box19941_22_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram38_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram50_run box19941_22_gram50_left_eq box19941_22_gram50_right_eq box19941_22_gram51_checked box19941_22_gram56_checked

def box19941_22_gram38 : Tree 12 := .split 2 0x708181b3 4 11 (48313523612990) box19941_22_gram39 box19941_22_gram50
theorem box19941_22_gram38_checked : box19941_22_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram12_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram38_run box19941_22_gram38_left_eq box19941_22_gram38_right_eq box19941_22_gram39_checked box19941_22_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
