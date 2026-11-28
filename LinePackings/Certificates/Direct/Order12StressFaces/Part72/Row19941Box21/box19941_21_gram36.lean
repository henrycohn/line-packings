module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds

/-! # Gram checks for row 19941 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_21_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram12_right.bind (run row19941Orientation.signs 6 0xb073708181b3b652b251b731))).map Grid.toRows)
private def box19941_21_gram36_run0 : Option (Grid 12) := box19941_21_gram36_run0Rows.map Grid.ofRows
private theorem box19941_21_gram36_run0_eq : (box19941_21_gram12_right.bind (run row19941Orientation.signs 6 0xb073708181b3b652b251b731)) = box19941_21_gram36_run0 := by decide +kernel

private theorem box19941_21_gram36_run : box19941_21_gram12_right.bind (run row19941Orientation.signs 6 0xb073708181b3b652b251b731) = box19941_21_gram36_run0 :=
  box19941_21_gram36_run0_eq

private def box19941_21_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram36_run0 0 0 4 11 (47813236682661) false).map Grid.toRows)
private def box19941_21_gram36_left : Option (Grid 12) := box19941_21_gram36_leftRows.map Grid.ofRows
private theorem box19941_21_gram36_left_eq : splitChild? row19941Orientation.signs box19941_21_gram36_run0 0 0 4 11 (47813236682661) false = box19941_21_gram36_left := by decide +kernel

private def box19941_21_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram36_run0 0 0 4 11 (47813236682661) true).map Grid.toRows)
private def box19941_21_gram36_right : Option (Grid 12) := box19941_21_gram36_rightRows.map Grid.ofRows
private theorem box19941_21_gram36_right_eq : splitChild? row19941Orientation.signs box19941_21_gram36_run0 0 0 4 11 (47813236682661) true = box19941_21_gram36_right := by decide +kernel

private theorem box19941_21_gram37_run : box19941_21_gram36_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram36_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram36_left

private def box19941_21_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram36_left 0 0 1 11 (59244553927812) false).map Grid.toRows)
private def box19941_21_gram37_left : Option (Grid 12) := box19941_21_gram37_leftRows.map Grid.ofRows
private theorem box19941_21_gram37_left_eq : splitChild? row19941Orientation.signs box19941_21_gram36_left 0 0 1 11 (59244553927812) false = box19941_21_gram37_left := by decide +kernel

private def box19941_21_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram36_left 0 0 1 11 (59244553927812) true).map Grid.toRows)
private def box19941_21_gram37_right : Option (Grid 12) := box19941_21_gram37_rightRows.map Grid.ofRows
private theorem box19941_21_gram37_right_eq : splitChild? row19941Orientation.signs box19941_21_gram36_left 0 0 1 11 (59244553927812) true = box19941_21_gram37_right := by decide +kernel

private def box19941_21_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram37_left.bind (run row19941Orientation.signs 6 0x21303210215353b1b731b031))).map Grid.toRows)
private def box19941_21_gram38_run0 : Option (Grid 12) := box19941_21_gram38_run0Rows.map Grid.ofRows
private theorem box19941_21_gram38_run0_eq : (box19941_21_gram37_left.bind (run row19941Orientation.signs 6 0x21303210215353b1b731b031)) = box19941_21_gram38_run0 := by decide +kernel

private theorem box19941_21_gram38_run : box19941_21_gram37_left.bind (run row19941Orientation.signs 6 0x21303210215353b1b731b031) = box19941_21_gram38_run0 :=
  box19941_21_gram38_run0_eq

private def box19941_21_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram38_run0 0 0 4 11 (36381919437510) false).map Grid.toRows)
private def box19941_21_gram38_left : Option (Grid 12) := box19941_21_gram38_leftRows.map Grid.ofRows
private theorem box19941_21_gram38_left_eq : splitChild? row19941Orientation.signs box19941_21_gram38_run0 0 0 4 11 (36381919437510) false = box19941_21_gram38_left := by decide +kernel

private def box19941_21_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram38_run0 0 0 4 11 (36381919437510) true).map Grid.toRows)
private def box19941_21_gram38_right : Option (Grid 12) := box19941_21_gram38_rightRows.map Grid.ofRows
private theorem box19941_21_gram38_right_eq : splitChild? row19941Orientation.signs box19941_21_gram38_run0 0 0 4 11 (36381919437510) true = box19941_21_gram38_right := by decide +kernel

private def box19941_21_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram38_left.bind (run row19941Orientation.signs 22 0x40b187b3b073b34143717183a05174baa5b4a1b460b487b381b3b073b65254b170b1b671b251b34121303210))).map Grid.toRows)
private def box19941_21_gram39_run0 : Option (Grid 12) := box19941_21_gram39_run0Rows.map Grid.ofRows
private theorem box19941_21_gram39_run0_eq : (box19941_21_gram38_left.bind (run row19941Orientation.signs 22 0x40b187b3b073b34143717183a05174baa5b4a1b460b487b381b3b073b65254b170b1b671b251b34121303210)) = box19941_21_gram39_run0 := by decide +kernel

private theorem box19941_21_gram39_run : box19941_21_gram38_left.bind (run row19941Orientation.signs 22 0x40b187b3b073b34143717183a05174baa5b4a1b460b487b381b3b073b65254b170b1b671b251b34121303210) = box19941_21_gram39_run0 :=
  box19941_21_gram39_run0_eq

private def box19941_21_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram39_run0 0 0 3 11 (-148314821844041) false).map Grid.toRows)
private def box19941_21_gram39_left : Option (Grid 12) := box19941_21_gram39_leftRows.map Grid.ofRows
private theorem box19941_21_gram39_left_eq : splitChild? row19941Orientation.signs box19941_21_gram39_run0 0 0 3 11 (-148314821844041) false = box19941_21_gram39_left := by decide +kernel

private def box19941_21_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram39_run0 0 0 3 11 (-148314821844041) true).map Grid.toRows)
private def box19941_21_gram39_right : Option (Grid 12) := box19941_21_gram39_rightRows.map Grid.ofRows
private theorem box19941_21_gram39_right_eq : splitChild? row19941Orientation.signs box19941_21_gram39_run0 0 0 3 11 (-148314821844041) true = box19941_21_gram39_right := by decide +kernel

private def box19941_21_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram39_left.bind (run row19941Orientation.signs 32 0x30b8809480a390626052653240b1a051b341a3419231903140315021a8b084b043b02130321093b8a0b460b4918481b3a0b380b38173b073215364b1a3b153b143b1a0b1b671b731b03184b06120))).map Grid.toRows)
private def box19941_21_gram40_run0 : Option (Grid 12) := box19941_21_gram40_run0Rows.map Grid.ofRows
private theorem box19941_21_gram40_run0_eq : (box19941_21_gram39_left.bind (run row19941Orientation.signs 32 0x30b8809480a390626052653240b1a051b341a3419231903140315021a8b084b043b02130321093b8a0b460b4918481b3a0b380b38173b073215364b1a3b153b143b1a0b1b671b731b03184b06120)) = box19941_21_gram40_run0 := by decide +kernel

private def box19941_21_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram40_run0.bind (run row19941Orientation.signs 7 0x30b8809480a390626052653240b1))).map Grid.toRows)
private def box19941_21_gram40_run32 : Option (Grid 12) := box19941_21_gram40_run32Rows.map Grid.ofRows
private theorem box19941_21_gram40_run32_eq : (box19941_21_gram40_run0.bind (run row19941Orientation.signs 7 0x30b8809480a390626052653240b1)) = box19941_21_gram40_run32 := by decide +kernel

private theorem box19941_21_gram40_run : box19941_21_gram39_left.bind (run row19941Orientation.signs 39 0x30b8809480a390626052653240b1a051b341a3419231903140315021a8b084b043b02130321093b8a0b460b4918481b3a0b380b38173b073215364b1a3b153b143b1a0b1b671b731b03184b06120) = box19941_21_gram40_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x30b8809480a390626052653240b1a051b341a3419231903140315021a8b084b043b02130321093b8a0b460b4918481b3a0b380b38173b073215364b1a3b153b143b1a0b1b671b731b03184b06120 box19941_21_gram40_run0_eq (box19941_21_gram40_run32_eq)

def box19941_21_gram40 : Tree 12 := .close 39 0x30b8809480a390626052653240b1a051b341a3419231903140315021a8b084b043b02130321093b8a0b460b4918481b3a0b380b38173b073215364b1a3b153b143b1a0b1b671b731b03184b06120
private theorem box19941_21_gram40_checked : box19941_21_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram39_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram40_run (by decide +kernel)

private def box19941_21_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram39_right.bind (run row19941Orientation.signs 25 0x612060b4b67184b0612060b4a8b3718381736052653264b163b150b140b1a341612060b487b381b3b073605243b150b1b671))).map Grid.toRows)
private def box19941_21_gram41_run0 : Option (Grid 12) := box19941_21_gram41_run0Rows.map Grid.ofRows
private theorem box19941_21_gram41_run0_eq : (box19941_21_gram39_right.bind (run row19941Orientation.signs 25 0x612060b4b67184b0612060b4a8b3718381736052653264b163b150b140b1a341612060b487b381b3b073605243b150b1b671)) = box19941_21_gram41_run0 := by decide +kernel

private theorem box19941_21_gram41_run : box19941_21_gram39_right.bind (run row19941Orientation.signs 25 0x612060b4b67184b0612060b4a8b3718381736052653264b163b150b140b1a341612060b487b381b3b073605243b150b1b671) = box19941_21_gram41_run0 :=
  box19941_21_gram41_run0_eq

private def box19941_21_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram41_run0 0 0 1 11 (53528895305236) false).map Grid.toRows)
private def box19941_21_gram41_left : Option (Grid 12) := box19941_21_gram41_leftRows.map Grid.ofRows
private theorem box19941_21_gram41_left_eq : splitChild? row19941Orientation.signs box19941_21_gram41_run0 0 0 1 11 (53528895305236) false = box19941_21_gram41_left := by decide +kernel

private def box19941_21_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram41_run0 0 0 1 11 (53528895305236) true).map Grid.toRows)
private def box19941_21_gram41_right : Option (Grid 12) := box19941_21_gram41_rightRows.map Grid.ofRows
private theorem box19941_21_gram41_right_eq : splitChild? row19941Orientation.signs box19941_21_gram41_run0 0 0 1 11 (53528895305236) true = box19941_21_gram41_right := by decide +kernel

private def box19941_21_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram41_left.bind (run row19941Orientation.signs 32 0x30b8809480a39062a0b1b05192312130321093b860b49184b96421535062b652b671b25184b064b0213061203210a1b460b4a8b32153b6526052a3b153b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_21_gram42_run0 : Option (Grid 12) := box19941_21_gram42_run0Rows.map Grid.ofRows
private theorem box19941_21_gram42_run0_eq : (box19941_21_gram41_left.bind (run row19941Orientation.signs 32 0x30b8809480a39062a0b1b05192312130321093b860b49184b96421535062b652b671b25184b064b0213061203210a1b460b4a8b32153b6526052a3b153b150b140b1b671b251b731b031)) = box19941_21_gram42_run0 := by decide +kernel

private def box19941_21_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram42_run0.bind (run row19941Orientation.signs 5 0x30b8809480a39062a0b1))).map Grid.toRows)
private def box19941_21_gram42_run32 : Option (Grid 12) := box19941_21_gram42_run32Rows.map Grid.ofRows
private theorem box19941_21_gram42_run32_eq : (box19941_21_gram42_run0.bind (run row19941Orientation.signs 5 0x30b8809480a39062a0b1)) = box19941_21_gram42_run32 := by decide +kernel

private theorem box19941_21_gram42_run : box19941_21_gram41_left.bind (run row19941Orientation.signs 37 0x30b8809480a39062a0b1b05192312130321093b860b49184b96421535062b652b671b25184b064b0213061203210a1b460b4a8b32153b6526052a3b153b150b140b1b671b251b731b031) = box19941_21_gram42_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x30b8809480a39062a0b1b05192312130321093b860b49184b96421535062b652b671b25184b064b0213061203210a1b460b4a8b32153b6526052a3b153b150b140b1b671b251b731b031 box19941_21_gram42_run0_eq (box19941_21_gram42_run32_eq)

def box19941_21_gram42 : Tree 12 := .close 37 0x30b8809480a39062a0b1b05192312130321093b860b49184b96421535062b652b671b25184b064b0213061203210a1b460b4a8b32153b6526052a3b153b150b140b1b671b251b731b031
private theorem box19941_21_gram42_checked : box19941_21_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram41_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram42_run (by decide +kernel)

private def box19941_21_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram41_right.bind (run row19941Orientation.signs 30 0x30b8809480a39062605250b140b1a341923184b021303210a1b4a0b460b49184a8b381b3a0b380a3b0732153a3b153b143b1a0b140b1b671b731b031))).map Grid.toRows)
private def box19941_21_gram43_run0 : Option (Grid 12) := box19941_21_gram43_run0Rows.map Grid.ofRows
private theorem box19941_21_gram43_run0_eq : (box19941_21_gram41_right.bind (run row19941Orientation.signs 30 0x30b8809480a39062605250b140b1a341923184b021303210a1b4a0b460b49184a8b381b3a0b380a3b0732153a3b153b143b1a0b140b1b671b731b031)) = box19941_21_gram43_run0 := by decide +kernel

private theorem box19941_21_gram43_run : box19941_21_gram41_right.bind (run row19941Orientation.signs 30 0x30b8809480a39062605250b140b1a341923184b021303210a1b4a0b460b49184a8b381b3a0b380a3b0732153a3b153b143b1a0b140b1b671b731b031) = box19941_21_gram43_run0 :=
  box19941_21_gram43_run0_eq

def box19941_21_gram43 : Tree 12 := .close 30 0x30b8809480a39062605250b140b1a341923184b021303210a1b4a0b460b49184a8b381b3a0b380a3b0732153a3b153b143b1a0b140b1b671b731b031
private theorem box19941_21_gram43_checked : box19941_21_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram41_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram43_run (by decide +kernel)

def box19941_21_gram41 : Tree 12 := .split 25 0x612060b4b67184b0612060b4a8b3718381736052653264b163b150b140b1a341612060b487b381b3b073605243b150b1b671 1 11 (53528895305236) box19941_21_gram42 box19941_21_gram43
private theorem box19941_21_gram41_checked : box19941_21_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram39_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram41_run box19941_21_gram41_left_eq box19941_21_gram41_right_eq box19941_21_gram42_checked box19941_21_gram43_checked

def box19941_21_gram39 : Tree 12 := .split 22 0x40b187b3b073b34143717183a05174baa5b4a1b460b487b381b3b073b65254b170b1b671b251b34121303210 3 11 (-148314821844041) box19941_21_gram40 box19941_21_gram41
private theorem box19941_21_gram39_checked : box19941_21_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram38_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram39_run box19941_21_gram39_left_eq box19941_21_gram39_right_eq box19941_21_gram40_checked box19941_21_gram41_checked

private def box19941_21_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram38_right.bind (run row19941Orientation.signs 13 0x61b4612060b484b064b140b1b671b073b341b65243b170b1b251))).map Grid.toRows)
private def box19941_21_gram44_run0 : Option (Grid 12) := box19941_21_gram44_run0Rows.map Grid.ofRows
private theorem box19941_21_gram44_run0_eq : (box19941_21_gram38_right.bind (run row19941Orientation.signs 13 0x61b4612060b484b064b140b1b671b073b341b65243b170b1b251)) = box19941_21_gram44_run0 := by decide +kernel

private theorem box19941_21_gram44_run : box19941_21_gram38_right.bind (run row19941Orientation.signs 13 0x61b4612060b484b064b140b1b671b073b341b65243b170b1b251) = box19941_21_gram44_run0 :=
  box19941_21_gram44_run0_eq

private def box19941_21_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram44_run0 0 0 3 11 (-148601457464282) false).map Grid.toRows)
private def box19941_21_gram44_left : Option (Grid 12) := box19941_21_gram44_leftRows.map Grid.ofRows
private theorem box19941_21_gram44_left_eq : splitChild? row19941Orientation.signs box19941_21_gram44_run0 0 0 3 11 (-148601457464282) false = box19941_21_gram44_left := by decide +kernel

private def box19941_21_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram44_run0 0 0 3 11 (-148601457464282) true).map Grid.toRows)
private def box19941_21_gram44_right : Option (Grid 12) := box19941_21_gram44_rightRows.map Grid.ofRows
private theorem box19941_21_gram44_right_eq : splitChild? row19941Orientation.signs box19941_21_gram44_run0 0 0 3 11 (-148601457464282) true = box19941_21_gram44_right := by decide +kernel

private def box19941_21_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram44_left.bind (run row19941Orientation.signs 28 0x30b88094807390626052653240b1b3419231502184b02130321093b860b4918487b381b380b370b3b073215364b153b143b1b671b731b031))).map Grid.toRows)
private def box19941_21_gram45_run0 : Option (Grid 12) := box19941_21_gram45_run0Rows.map Grid.ofRows
private theorem box19941_21_gram45_run0_eq : (box19941_21_gram44_left.bind (run row19941Orientation.signs 28 0x30b88094807390626052653240b1b3419231502184b02130321093b860b4918487b381b380b370b3b073215364b153b143b1b671b731b031)) = box19941_21_gram45_run0 := by decide +kernel

private theorem box19941_21_gram45_run : box19941_21_gram44_left.bind (run row19941Orientation.signs 28 0x30b88094807390626052653240b1b3419231502184b02130321093b860b4918487b381b380b370b3b073215364b153b143b1b671b731b031) = box19941_21_gram45_run0 :=
  box19941_21_gram45_run0_eq

def box19941_21_gram45 : Tree 12 := .close 28 0x30b88094807390626052653240b1b3419231502184b02130321093b860b4918487b381b380b370b3b073215364b153b143b1b671b731b031
private theorem box19941_21_gram45_checked : box19941_21_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram44_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram45_run (by decide +kernel)

private def box19941_21_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram44_right.bind (run row19941Orientation.signs 15 0x903184b0612060b4918471838173605250b140b1b67184b087b381b3b073))).map Grid.toRows)
private def box19941_21_gram46_run0 : Option (Grid 12) := box19941_21_gram46_run0Rows.map Grid.ofRows
private theorem box19941_21_gram46_run0_eq : (box19941_21_gram44_right.bind (run row19941Orientation.signs 15 0x903184b0612060b4918471838173605250b140b1b67184b087b381b3b073)) = box19941_21_gram46_run0 := by decide +kernel

private theorem box19941_21_gram46_run : box19941_21_gram44_right.bind (run row19941Orientation.signs 15 0x903184b0612060b4918471838173605250b140b1b67184b087b381b3b073) = box19941_21_gram46_run0 :=
  box19941_21_gram46_run0_eq

private def box19941_21_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram46_run0 0 0 1 11 (53528895305236) false).map Grid.toRows)
private def box19941_21_gram46_left : Option (Grid 12) := box19941_21_gram46_leftRows.map Grid.ofRows
private theorem box19941_21_gram46_left_eq : splitChild? row19941Orientation.signs box19941_21_gram46_run0 0 0 1 11 (53528895305236) false = box19941_21_gram46_left := by decide +kernel

private def box19941_21_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram46_run0 0 0 1 11 (53528895305236) true).map Grid.toRows)
private def box19941_21_gram46_right : Option (Grid 12) := box19941_21_gram46_rightRows.map Grid.ofRows
private theorem box19941_21_gram46_right_eq : splitChild? row19941Orientation.signs box19941_21_gram46_run0 0 0 1 11 (53528895305236) true = box19941_21_gram46_right := by decide +kernel

private def box19941_21_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram46_left.bind (run row19941Orientation.signs 30 0x80949062927197617261612091849764215364b184b021306120321074ba61b460b42153b6526052653274b163b153b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_21_gram47_run0 : Option (Grid 12) := box19941_21_gram47_run0Rows.map Grid.ofRows
private theorem box19941_21_gram47_run0_eq : (box19941_21_gram46_left.bind (run row19941Orientation.signs 30 0x80949062927197617261612091849764215364b184b021306120321074ba61b460b42153b6526052653274b163b153b150b140b1b671b251b731b031)) = box19941_21_gram47_run0 := by decide +kernel

private theorem box19941_21_gram47_run : box19941_21_gram46_left.bind (run row19941Orientation.signs 30 0x80949062927197617261612091849764215364b184b021306120321074ba61b460b42153b6526052653274b163b153b150b140b1b671b251b731b031) = box19941_21_gram47_run0 :=
  box19941_21_gram47_run0_eq

def box19941_21_gram47 : Tree 12 := .close 30 0x80949062927197617261612091849764215364b184b021306120321074ba61b460b42153b6526052653274b163b153b150b140b1b671b251b731b031
private theorem box19941_21_gram47_checked : box19941_21_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram46_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram47_run (by decide +kernel)

private def box19941_21_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram46_right.bind (run row19941Orientation.signs 32 0x30b8809480739062605292b150b140b1b25184b0b94021303210b26560b49184908487b381b380b370b3b073215390626052653264b163b153b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_21_gram48_run0 : Option (Grid 12) := box19941_21_gram48_run0Rows.map Grid.ofRows
private theorem box19941_21_gram48_run0_eq : (box19941_21_gram46_right.bind (run row19941Orientation.signs 32 0x30b8809480739062605292b150b140b1b25184b0b94021303210b26560b49184908487b381b380b370b3b073215390626052653264b163b153b150b140b1b671b731b031)) = box19941_21_gram48_run0 := by decide +kernel

private def box19941_21_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram48_run0.bind (run row19941Orientation.signs 2 0x30b88094))).map Grid.toRows)
private def box19941_21_gram48_run32 : Option (Grid 12) := box19941_21_gram48_run32Rows.map Grid.ofRows
private theorem box19941_21_gram48_run32_eq : (box19941_21_gram48_run0.bind (run row19941Orientation.signs 2 0x30b88094)) = box19941_21_gram48_run32 := by decide +kernel

private theorem box19941_21_gram48_run : box19941_21_gram46_right.bind (run row19941Orientation.signs 34 0x30b8809480739062605292b150b140b1b25184b0b94021303210b26560b49184908487b381b380b370b3b073215390626052653264b163b153b150b140b1b671b731b031) = box19941_21_gram48_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x30b8809480739062605292b150b140b1b25184b0b94021303210b26560b49184908487b381b380b370b3b073215390626052653264b163b153b150b140b1b671b731b031 box19941_21_gram48_run0_eq (box19941_21_gram48_run32_eq)

def box19941_21_gram48 : Tree 12 := .close 34 0x30b8809480739062605292b150b140b1b25184b0b94021303210b26560b49184908487b381b380b370b3b073215390626052653264b163b153b150b140b1b671b731b031
private theorem box19941_21_gram48_checked : box19941_21_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram46_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram48_run (by decide +kernel)

def box19941_21_gram46 : Tree 12 := .split 15 0x903184b0612060b4918471838173605250b140b1b67184b087b381b3b073 1 11 (53528895305236) box19941_21_gram47 box19941_21_gram48
private theorem box19941_21_gram46_checked : box19941_21_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram44_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram46_run box19941_21_gram46_left_eq box19941_21_gram46_right_eq box19941_21_gram47_checked box19941_21_gram48_checked

def box19941_21_gram44 : Tree 12 := .split 13 0x61b4612060b484b064b140b1b671b073b341b65243b170b1b251 3 11 (-148601457464282) box19941_21_gram45 box19941_21_gram46
private theorem box19941_21_gram44_checked : box19941_21_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram38_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram44_run box19941_21_gram44_left_eq box19941_21_gram44_right_eq box19941_21_gram45_checked box19941_21_gram46_checked

def box19941_21_gram38 : Tree 12 := .split 6 0x21303210215353b1b731b031 4 11 (36381919437510) box19941_21_gram39 box19941_21_gram44
private theorem box19941_21_gram38_checked : box19941_21_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram37_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram38_run box19941_21_gram38_left_eq box19941_21_gram38_right_eq box19941_21_gram39_checked box19941_21_gram44_checked

private def box19941_21_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram37_right.bind (run row19941Orientation.signs 32 0x8094807390629271976172617231612061b460b4918481b3817321535362b6526052653264b150b140b19781b671b251b34184b0213063206120321061b460b487b381b371b380b370b3b073215364b153b143b170b140b1b671b341b731b031))).map Grid.toRows)
private def box19941_21_gram49_run0 : Option (Grid 12) := box19941_21_gram49_run0Rows.map Grid.ofRows
private theorem box19941_21_gram49_run0_eq : (box19941_21_gram37_right.bind (run row19941Orientation.signs 32 0x8094807390629271976172617231612061b460b4918481b3817321535362b6526052653264b150b140b19781b671b251b34184b0213063206120321061b460b487b381b371b380b370b3b073215364b153b143b170b140b1b671b341b731b031)) = box19941_21_gram49_run0 := by decide +kernel

private def box19941_21_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram49_run0.bind (run row19941Orientation.signs 16 0x8094807390629271976172617231612061b460b4918481b3817321535362b652))).map Grid.toRows)
private def box19941_21_gram49_run32 : Option (Grid 12) := box19941_21_gram49_run32Rows.map Grid.ofRows
private theorem box19941_21_gram49_run32_eq : (box19941_21_gram49_run0.bind (run row19941Orientation.signs 16 0x8094807390629271976172617231612061b460b4918481b3817321535362b652)) = box19941_21_gram49_run32 := by decide +kernel

private theorem box19941_21_gram49_run : box19941_21_gram37_right.bind (run row19941Orientation.signs 48 0x8094807390629271976172617231612061b460b4918481b3817321535362b6526052653264b150b140b19781b671b251b34184b0213063206120321061b460b487b381b371b380b370b3b073215364b153b143b170b140b1b671b341b731b031) = box19941_21_gram49_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x8094807390629271976172617231612061b460b4918481b3817321535362b6526052653264b150b140b19781b671b251b34184b0213063206120321061b460b487b381b371b380b370b3b073215364b153b143b170b140b1b671b341b731b031 box19941_21_gram49_run0_eq (box19941_21_gram49_run32_eq)

def box19941_21_gram49 : Tree 12 := .close 48 0x8094807390629271976172617231612061b460b4918481b3817321535362b6526052653264b150b140b19781b671b251b34184b0213063206120321061b460b487b381b371b380b370b3b073215364b153b143b170b140b1b671b341b731b031
private theorem box19941_21_gram49_checked : box19941_21_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram37_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram49_run (by decide +kernel)

def box19941_21_gram37 : Tree 12 := .split 0 0x0 1 11 (59244553927812) box19941_21_gram38 box19941_21_gram49
private theorem box19941_21_gram37_checked : box19941_21_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram36_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram37_run box19941_21_gram37_left_eq box19941_21_gram37_right_eq box19941_21_gram38_checked box19941_21_gram49_checked

private def box19941_21_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram36_right.bind (run row19941Orientation.signs 5 0x61b464b1b67171baa1b4))).map Grid.toRows)
private def box19941_21_gram50_run0 : Option (Grid 12) := box19941_21_gram50_run0Rows.map Grid.ofRows
private theorem box19941_21_gram50_run0_eq : (box19941_21_gram36_right.bind (run row19941Orientation.signs 5 0x61b464b1b67171baa1b4)) = box19941_21_gram50_run0 := by decide +kernel

private theorem box19941_21_gram50_run : box19941_21_gram36_right.bind (run row19941Orientation.signs 5 0x61b464b1b67171baa1b4) = box19941_21_gram50_run0 :=
  box19941_21_gram50_run0_eq

private def box19941_21_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram50_run0 0 0 1 11 (59244553927812) false).map Grid.toRows)
private def box19941_21_gram50_left : Option (Grid 12) := box19941_21_gram50_leftRows.map Grid.ofRows
private theorem box19941_21_gram50_left_eq : splitChild? row19941Orientation.signs box19941_21_gram50_run0 0 0 1 11 (59244553927812) false = box19941_21_gram50_left := by decide +kernel

private def box19941_21_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram50_run0 0 0 1 11 (59244553927812) true).map Grid.toRows)
private def box19941_21_gram50_right : Option (Grid 12) := box19941_21_gram50_rightRows.map Grid.ofRows
private theorem box19941_21_gram50_right_eq : splitChild? row19941Orientation.signs box19941_21_gram50_run0 0 0 1 11 (59244553927812) true = box19941_21_gram50_right := by decide +kernel

private def box19941_21_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram50_left.bind (run row19941Orientation.signs 6 0x703174ba71baa1b4b731b031))).map Grid.toRows)
private def box19941_21_gram51_run0 : Option (Grid 12) := box19941_21_gram51_run0Rows.map Grid.ofRows
private theorem box19941_21_gram51_run0_eq : (box19941_21_gram50_left.bind (run row19941Orientation.signs 6 0x703174ba71baa1b4b731b031)) = box19941_21_gram51_run0 := by decide +kernel

private theorem box19941_21_gram51_run : box19941_21_gram50_left.bind (run row19941Orientation.signs 6 0x703174ba71baa1b4b731b031) = box19941_21_gram51_run0 :=
  box19941_21_gram51_run0_eq

private def box19941_21_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram51_run0 0 0 3 11 (-150695091889020) false).map Grid.toRows)
private def box19941_21_gram51_left : Option (Grid 12) := box19941_21_gram51_leftRows.map Grid.ofRows
private theorem box19941_21_gram51_left_eq : splitChild? row19941Orientation.signs box19941_21_gram51_run0 0 0 3 11 (-150695091889020) false = box19941_21_gram51_left := by decide +kernel

private def box19941_21_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram51_run0 0 0 3 11 (-150695091889020) true).map Grid.toRows)
private def box19941_21_gram51_right : Option (Grid 12) := box19941_21_gram51_rightRows.map Grid.ofRows
private theorem box19941_21_gram51_right_eq : splitChild? row19941Orientation.signs box19941_21_gram51_run0 0 0 3 11 (-150695091889020) true = box19941_21_gram51_right := by decide +kernel

private def box19941_21_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram51_left.bind (run row19941Orientation.signs 12 0x1053536250212130321063752153653275b163b153b1b731))).map Grid.toRows)
private def box19941_21_gram52_run0 : Option (Grid 12) := box19941_21_gram52_run0Rows.map Grid.ofRows
private theorem box19941_21_gram52_run0_eq : (box19941_21_gram51_left.bind (run row19941Orientation.signs 12 0x1053536250212130321063752153653275b163b153b1b731)) = box19941_21_gram52_run0 := by decide +kernel

private theorem box19941_21_gram52_run : box19941_21_gram51_left.bind (run row19941Orientation.signs 12 0x1053536250212130321063752153653275b163b153b1b731) = box19941_21_gram52_run0 :=
  box19941_21_gram52_run0_eq

def box19941_21_gram52 : Tree 12 := .close 12 0x1053536250212130321063752153653275b163b153b1b731
private theorem box19941_21_gram52_checked : box19941_21_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram51_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram52_run (by decide +kernel)

private def box19941_21_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram51_right.bind (run row19941Orientation.signs 16 0x61526532637060b4b671612060b48173605250b140b187b381b3b073b652b251))).map Grid.toRows)
private def box19941_21_gram53_run0 : Option (Grid 12) := box19941_21_gram53_run0Rows.map Grid.ofRows
private theorem box19941_21_gram53_run0_eq : (box19941_21_gram51_right.bind (run row19941Orientation.signs 16 0x61526532637060b4b671612060b48173605250b140b187b381b3b073b652b251)) = box19941_21_gram53_run0 := by decide +kernel

private theorem box19941_21_gram53_run : box19941_21_gram51_right.bind (run row19941Orientation.signs 16 0x61526532637060b4b671612060b48173605250b140b187b381b3b073b652b251) = box19941_21_gram53_run0 :=
  box19941_21_gram53_run0_eq

private def box19941_21_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram53_run0 0 0 4 11 (59244553927812) false).map Grid.toRows)
private def box19941_21_gram53_left : Option (Grid 12) := box19941_21_gram53_leftRows.map Grid.ofRows
private theorem box19941_21_gram53_left_eq : splitChild? row19941Orientation.signs box19941_21_gram53_run0 0 0 4 11 (59244553927812) false = box19941_21_gram53_left := by decide +kernel

private def box19941_21_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram53_run0 0 0 4 11 (59244553927812) true).map Grid.toRows)
private def box19941_21_gram53_right : Option (Grid 12) := box19941_21_gram53_rightRows.map Grid.ofRows
private theorem box19941_21_gram53_right_eq : splitChild? row19941Orientation.signs box19941_21_gram53_run0 0 0 4 11 (59244553927812) true = box19941_21_gram53_right := by decide +kernel

private def box19941_21_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram53_left.bind (run row19941Orientation.signs 32 0x8130809490629271976172619174976464b1b671b6a761b4918461526532a6b164b1b671637184b0637061b460b480736152653274b164b1b6717031637071baa1b460b440b1b671))).map Grid.toRows)
private def box19941_21_gram54_run0 : Option (Grid 12) := box19941_21_gram54_run0Rows.map Grid.ofRows
private theorem box19941_21_gram54_run0_eq : (box19941_21_gram53_left.bind (run row19941Orientation.signs 32 0x8130809490629271976172619174976464b1b671b6a761b4918461526532a6b164b1b671637184b0637061b460b480736152653274b164b1b6717031637071baa1b460b440b1b671)) = box19941_21_gram54_run0 := by decide +kernel

private def box19941_21_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram54_run0.bind (run row19941Orientation.signs 4 0x8130809490629271))).map Grid.toRows)
private def box19941_21_gram54_run32 : Option (Grid 12) := box19941_21_gram54_run32Rows.map Grid.ofRows
private theorem box19941_21_gram54_run32_eq : (box19941_21_gram54_run0.bind (run row19941Orientation.signs 4 0x8130809490629271)) = box19941_21_gram54_run32 := by decide +kernel

private theorem box19941_21_gram54_run : box19941_21_gram53_left.bind (run row19941Orientation.signs 36 0x8130809490629271976172619174976464b1b671b6a761b4918461526532a6b164b1b671637184b0637061b460b480736152653274b164b1b6717031637071baa1b460b440b1b671) = box19941_21_gram54_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x8130809490629271976172619174976464b1b671b6a761b4918461526532a6b164b1b671637184b0637061b460b480736152653274b164b1b6717031637071baa1b460b440b1b671 box19941_21_gram54_run0_eq (box19941_21_gram54_run32_eq)

def box19941_21_gram54 : Tree 12 := .close 36 0x8130809490629271976172619174976464b1b671b6a761b4918461526532a6b164b1b671637184b0637061b460b480736152653274b164b1b6717031637071baa1b460b440b1b671
private theorem box19941_21_gram54_checked : box19941_21_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram53_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram54_run (by decide +kernel)

private def box19941_21_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram53_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4))).map Grid.toRows)
private def box19941_21_gram55_run0 : Option (Grid 12) := box19941_21_gram55_run0Rows.map Grid.ofRows
private theorem box19941_21_gram55_run0_eq : (box19941_21_gram53_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4)) = box19941_21_gram55_run0 := by decide +kernel

private theorem box19941_21_gram55_run : box19941_21_gram53_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4) = box19941_21_gram55_run0 :=
  box19941_21_gram55_run0_eq

def box19941_21_gram55 : Tree 12 := .close 2 0xb1a7a1b4
private theorem box19941_21_gram55_checked : box19941_21_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram53_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram55_run (by decide +kernel)

def box19941_21_gram53 : Tree 12 := .split 16 0x61526532637060b4b671612060b48173605250b140b187b381b3b073b652b251 4 11 (59244553927812) box19941_21_gram54 box19941_21_gram55
private theorem box19941_21_gram53_checked : box19941_21_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram51_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram53_run box19941_21_gram53_left_eq box19941_21_gram53_right_eq box19941_21_gram54_checked box19941_21_gram55_checked

def box19941_21_gram51 : Tree 12 := .split 6 0x703174ba71baa1b4b731b031 3 11 (-150695091889020) box19941_21_gram52 box19941_21_gram53
private theorem box19941_21_gram51_checked : box19941_21_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram50_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram51_run box19941_21_gram51_left_eq box19941_21_gram51_right_eq box19941_21_gram52_checked box19941_21_gram53_checked

private def box19941_21_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram50_right.bind (run row19941Orientation.signs 32 0x809480739062605240b1927197619031502184b021306120321097b461b470b460b4918487b381b3b0737253215353626052653264b140b1b3417531502184b0213063206120321074bab6a760b470b3b0732153a6b153b143b140b1b671b731b031))).map Grid.toRows)
private def box19941_21_gram56_run0 : Option (Grid 12) := box19941_21_gram56_run0Rows.map Grid.ofRows
private theorem box19941_21_gram56_run0_eq : (box19941_21_gram50_right.bind (run row19941Orientation.signs 32 0x809480739062605240b1927197619031502184b021306120321097b461b470b460b4918487b381b3b0737253215353626052653264b140b1b3417531502184b0213063206120321074bab6a760b470b3b0732153a6b153b143b140b1b671b731b031)) = box19941_21_gram56_run0 := by decide +kernel

private def box19941_21_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram56_run0.bind (run row19941Orientation.signs 17 0x809480739062605240b1927197619031502184b021306120321097b461b470b460b4))).map Grid.toRows)
private def box19941_21_gram56_run32 : Option (Grid 12) := box19941_21_gram56_run32Rows.map Grid.ofRows
private theorem box19941_21_gram56_run32_eq : (box19941_21_gram56_run0.bind (run row19941Orientation.signs 17 0x809480739062605240b1927197619031502184b021306120321097b461b470b460b4)) = box19941_21_gram56_run32 := by decide +kernel

private theorem box19941_21_gram56_run : box19941_21_gram50_right.bind (run row19941Orientation.signs 49 0x809480739062605240b1927197619031502184b021306120321097b461b470b460b4918487b381b3b0737253215353626052653264b140b1b3417531502184b0213063206120321074bab6a760b470b3b0732153a6b153b143b140b1b671b731b031) = box19941_21_gram56_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x809480739062605240b1927197619031502184b021306120321097b461b470b460b4918487b381b3b0737253215353626052653264b140b1b3417531502184b0213063206120321074bab6a760b470b3b0732153a6b153b143b140b1b671b731b031 box19941_21_gram56_run0_eq (box19941_21_gram56_run32_eq)

def box19941_21_gram56 : Tree 12 := .close 49 0x809480739062605240b1927197619031502184b021306120321097b461b470b460b4918487b381b3b0737253215353626052653264b140b1b3417531502184b0213063206120321074bab6a760b470b3b0732153a6b153b143b140b1b671b731b031
private theorem box19941_21_gram56_checked : box19941_21_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram50_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram56_run (by decide +kernel)

def box19941_21_gram50 : Tree 12 := .split 5 0x61b464b1b67171baa1b4 1 11 (59244553927812) box19941_21_gram51 box19941_21_gram56
private theorem box19941_21_gram50_checked : box19941_21_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram36_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram50_run box19941_21_gram50_left_eq box19941_21_gram50_right_eq box19941_21_gram51_checked box19941_21_gram56_checked

def box19941_21_gram36 : Tree 12 := .split 6 0xb073708181b3b652b251b731 4 11 (47813236682661) box19941_21_gram37 box19941_21_gram50
theorem box19941_21_gram36_checked : box19941_21_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram12_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram36_run box19941_21_gram36_left_eq box19941_21_gram36_right_eq box19941_21_gram37_checked box19941_21_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
