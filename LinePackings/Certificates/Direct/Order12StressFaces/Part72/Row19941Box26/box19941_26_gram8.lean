module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

/-! # Gram checks for row 19941 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_26_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram7_left.bind (run row19941Orientation.signs 1 0x93b8))).map Grid.toRows)
private def box19941_26_gram8_run0 : Option (Grid 12) := box19941_26_gram8_run0Rows.map Grid.ofRows
private theorem box19941_26_gram8_run0_eq : (box19941_26_gram7_left.bind (run row19941Orientation.signs 1 0x93b8)) = box19941_26_gram8_run0 := by decide +kernel

private theorem box19941_26_gram8_run : box19941_26_gram7_left.bind (run row19941Orientation.signs 1 0x93b8) = box19941_26_gram8_run0 :=
  box19941_26_gram8_run0_eq

private def box19941_26_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram8_run0 0 0 1 11 (50318914074800) false).map Grid.toRows)
private def box19941_26_gram8_left : Option (Grid 12) := box19941_26_gram8_leftRows.map Grid.ofRows
private theorem box19941_26_gram8_left_eq : splitChild? row19941Orientation.signs box19941_26_gram8_run0 0 0 1 11 (50318914074800) false = box19941_26_gram8_left := by decide +kernel

private def box19941_26_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram8_run0 0 0 1 11 (50318914074800) true).map Grid.toRows)
private def box19941_26_gram8_right : Option (Grid 12) := box19941_26_gram8_rightRows.map Grid.ofRows
private theorem box19941_26_gram8_right_eq : splitChild? row19941Orientation.signs box19941_26_gram8_run0 0 0 1 11 (50318914074800) true = box19941_26_gram8_right := by decide +kernel

private def box19941_26_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram8_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_26_gram9_run0 : Option (Grid 12) := box19941_26_gram9_run0Rows.map Grid.ofRows
private theorem box19941_26_gram9_run0_eq : (box19941_26_gram8_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_26_gram9_run0 := by decide +kernel

private theorem box19941_26_gram9_run : box19941_26_gram8_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_26_gram9_run0 :=
  box19941_26_gram9_run0_eq

private def box19941_26_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram9_run0 0 0 4 11 (50318914074800) false).map Grid.toRows)
private def box19941_26_gram9_left : Option (Grid 12) := box19941_26_gram9_leftRows.map Grid.ofRows
private theorem box19941_26_gram9_left_eq : splitChild? row19941Orientation.signs box19941_26_gram9_run0 0 0 4 11 (50318914074800) false = box19941_26_gram9_left := by decide +kernel

private def box19941_26_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram9_run0 0 0 4 11 (50318914074800) true).map Grid.toRows)
private def box19941_26_gram9_right : Option (Grid 12) := box19941_26_gram9_rightRows.map Grid.ofRows
private theorem box19941_26_gram9_right_eq : splitChild? row19941Orientation.signs box19941_26_gram9_run0 0 0 4 11 (50318914074800) true = box19941_26_gram9_right := by decide +kernel

private theorem box19941_26_gram10_run : box19941_26_gram9_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram9_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram9_left

private def box19941_26_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram9_left 0 0 1 11 (39000603088564) false).map Grid.toRows)
private def box19941_26_gram10_left : Option (Grid 12) := box19941_26_gram10_leftRows.map Grid.ofRows
private theorem box19941_26_gram10_left_eq : splitChild? row19941Orientation.signs box19941_26_gram9_left 0 0 1 11 (39000603088564) false = box19941_26_gram10_left := by decide +kernel

private def box19941_26_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram9_left 0 0 1 11 (39000603088564) true).map Grid.toRows)
private def box19941_26_gram10_right : Option (Grid 12) := box19941_26_gram10_rightRows.map Grid.ofRows
private theorem box19941_26_gram10_right_eq : splitChild? row19941Orientation.signs box19941_26_gram9_left 0 0 1 11 (39000603088564) true = box19941_26_gram10_right := by decide +kernel

private def box19941_26_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram10_left.bind (run row19941Orientation.signs 30 0x1053536232102153536221303210215353625021213032102153536221303210215353622130321021536532213063203210215321303210215353b1))).map Grid.toRows)
private def box19941_26_gram11_run0 : Option (Grid 12) := box19941_26_gram11_run0Rows.map Grid.ofRows
private theorem box19941_26_gram11_run0_eq : (box19941_26_gram10_left.bind (run row19941Orientation.signs 30 0x1053536232102153536221303210215353625021213032102153536221303210215353622130321021536532213063203210215321303210215353b1)) = box19941_26_gram11_run0 := by decide +kernel

private theorem box19941_26_gram11_run : box19941_26_gram10_left.bind (run row19941Orientation.signs 30 0x1053536232102153536221303210215353625021213032102153536221303210215353622130321021536532213063203210215321303210215353b1) = box19941_26_gram11_run0 :=
  box19941_26_gram11_run0_eq

def box19941_26_gram11 : Tree 12 := .close 30 0x1053536232102153536221303210215353625021213032102153536221303210215353622130321021536532213063203210215321303210215353b1
private theorem box19941_26_gram11_checked : box19941_26_gram11.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram10_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram11_run (by decide +kernel)

private def box19941_26_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram10_right.bind (run row19941Orientation.signs 17 0x213032102153b652321070812130321087b381b3215365b253b1b671b251b731b031))).map Grid.toRows)
private def box19941_26_gram12_run0 : Option (Grid 12) := box19941_26_gram12_run0Rows.map Grid.ofRows
private theorem box19941_26_gram12_run0_eq : (box19941_26_gram10_right.bind (run row19941Orientation.signs 17 0x213032102153b652321070812130321087b381b3215365b253b1b671b251b731b031)) = box19941_26_gram12_run0 := by decide +kernel

private theorem box19941_26_gram12_run : box19941_26_gram10_right.bind (run row19941Orientation.signs 17 0x213032102153b652321070812130321087b381b3215365b253b1b671b251b731b031) = box19941_26_gram12_run0 :=
  box19941_26_gram12_run0_eq

private def box19941_26_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram12_run0 0 0 3 11 (-152183712950926) false).map Grid.toRows)
private def box19941_26_gram12_left : Option (Grid 12) := box19941_26_gram12_leftRows.map Grid.ofRows
private theorem box19941_26_gram12_left_eq : splitChild? row19941Orientation.signs box19941_26_gram12_run0 0 0 3 11 (-152183712950926) false = box19941_26_gram12_left := by decide +kernel

private def box19941_26_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram12_run0 0 0 3 11 (-152183712950926) true).map Grid.toRows)
private def box19941_26_gram12_right : Option (Grid 12) := box19941_26_gram12_rightRows.map Grid.ofRows
private theorem box19941_26_gram12_right_eq : splitChild? row19941Orientation.signs box19941_26_gram12_run0 0 0 3 11 (-152183712950926) true = box19941_26_gram12_right := by decide +kernel

private def box19941_26_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram12_left.bind (run row19941Orientation.signs 11 0x215353622130321063752153653275b163b153b1b731))).map Grid.toRows)
private def box19941_26_gram13_run0 : Option (Grid 12) := box19941_26_gram13_run0Rows.map Grid.ofRows
private theorem box19941_26_gram13_run0_eq : (box19941_26_gram12_left.bind (run row19941Orientation.signs 11 0x215353622130321063752153653275b163b153b1b731)) = box19941_26_gram13_run0 := by decide +kernel

private theorem box19941_26_gram13_run : box19941_26_gram12_left.bind (run row19941Orientation.signs 11 0x215353622130321063752153653275b163b153b1b731) = box19941_26_gram13_run0 :=
  box19941_26_gram13_run0_eq

def box19941_26_gram13 : Tree 12 := .close 11 0x215353622130321063752153653275b163b153b1b731
private theorem box19941_26_gram13_checked : box19941_26_gram13.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram12_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram13_run (by decide +kernel)

private def box19941_26_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram12_right.bind (run row19941Orientation.signs 32 0x6152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b171838173b073b6526152653263b170b1b2512130321087b381b3b0732153b652b25121303210))).map Grid.toRows)
private def box19941_26_gram14_run0 : Option (Grid 12) := box19941_26_gram14_run0Rows.map Grid.ofRows
private theorem box19941_26_gram14_run0_eq : (box19941_26_gram12_right.bind (run row19941Orientation.signs 32 0x6152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b171838173b073b6526152653263b170b1b2512130321087b381b3b0732153b652b25121303210)) = box19941_26_gram14_run0 := by decide +kernel

private def box19941_26_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram14_run0.bind (run row19941Orientation.signs 14 0x6152653263b16152653263b16152653263b16152653263b161526532))).map Grid.toRows)
private def box19941_26_gram14_run32 : Option (Grid 12) := box19941_26_gram14_run32Rows.map Grid.ofRows
private theorem box19941_26_gram14_run32_eq : (box19941_26_gram14_run0.bind (run row19941Orientation.signs 14 0x6152653263b16152653263b16152653263b16152653263b161526532)) = box19941_26_gram14_run32 := by decide +kernel

private theorem box19941_26_gram14_run : box19941_26_gram12_right.bind (run row19941Orientation.signs 46 0x6152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b171838173b073b6526152653263b170b1b2512130321087b381b3b0732153b652b25121303210) = box19941_26_gram14_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0x6152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b171838173b073b6526152653263b170b1b2512130321087b381b3b0732153b652b25121303210 box19941_26_gram14_run0_eq (box19941_26_gram14_run32_eq)

private def box19941_26_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram14_run32 0 0 4 11 (39000603088564) false).map Grid.toRows)
private def box19941_26_gram14_left : Option (Grid 12) := box19941_26_gram14_leftRows.map Grid.ofRows
private theorem box19941_26_gram14_left_eq : splitChild? row19941Orientation.signs box19941_26_gram14_run32 0 0 4 11 (39000603088564) false = box19941_26_gram14_left := by decide +kernel

private def box19941_26_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram14_run32 0 0 4 11 (39000603088564) true).map Grid.toRows)
private def box19941_26_gram14_right : Option (Grid 12) := box19941_26_gram14_rightRows.map Grid.ofRows
private theorem box19941_26_gram14_right_eq : splitChild? row19941Orientation.signs box19941_26_gram14_run32 0 0 4 11 (39000603088564) true = box19941_26_gram14_right := by decide +kernel

private def box19941_26_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram14_left.bind (run row19941Orientation.signs 32 0x6152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b1))).map Grid.toRows)
private def box19941_26_gram15_run0 : Option (Grid 12) := box19941_26_gram15_run0Rows.map Grid.ofRows
private theorem box19941_26_gram15_run0_eq : (box19941_26_gram14_left.bind (run row19941Orientation.signs 32 0x6152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b1)) = box19941_26_gram15_run0 := by decide +kernel

private def box19941_26_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram15_run0.bind (run row19941Orientation.signs 4 0x6152653263b16152))).map Grid.toRows)
private def box19941_26_gram15_run32 : Option (Grid 12) := box19941_26_gram15_run32Rows.map Grid.ofRows
private theorem box19941_26_gram15_run32_eq : (box19941_26_gram15_run0.bind (run row19941Orientation.signs 4 0x6152653263b16152)) = box19941_26_gram15_run32 := by decide +kernel

private theorem box19941_26_gram15_run : box19941_26_gram14_left.bind (run row19941Orientation.signs 36 0x6152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b1) = box19941_26_gram15_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x6152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b1 box19941_26_gram15_run0_eq (box19941_26_gram15_run32_eq)

private def box19941_26_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram15_run32 0 0 1 11 (44659758581682) false).map Grid.toRows)
private def box19941_26_gram15_left : Option (Grid 12) := box19941_26_gram15_leftRows.map Grid.ofRows
private theorem box19941_26_gram15_left_eq : splitChild? row19941Orientation.signs box19941_26_gram15_run32 0 0 1 11 (44659758581682) false = box19941_26_gram15_left := by decide +kernel

private def box19941_26_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram15_run32 0 0 1 11 (44659758581682) true).map Grid.toRows)
private def box19941_26_gram15_right : Option (Grid 12) := box19941_26_gram15_rightRows.map Grid.ofRows
private theorem box19941_26_gram15_right_eq : splitChild? row19941Orientation.signs box19941_26_gram15_run32 0 0 1 11 (44659758581682) true = box19941_26_gram15_right := by decide +kernel

private def box19941_26_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram15_left.bind (run row19941Orientation.signs 32 0x5362653263b15341321063b8869421535362b6526152653263b143b1b251534184b064b0213061204310321060b42153b652605254b153b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_26_gram16_run0 : Option (Grid 12) := box19941_26_gram16_run0Rows.map Grid.ofRows
private theorem box19941_26_gram16_run0_eq : (box19941_26_gram15_left.bind (run row19941Orientation.signs 32 0x5362653263b15341321063b8869421535362b6526152653263b143b1b251534184b064b0213061204310321060b42153b652605254b153b150b140b1b671b251b731b031)) = box19941_26_gram16_run0 := by decide +kernel

private def box19941_26_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram16_run0.bind (run row19941Orientation.signs 2 0x53626532))).map Grid.toRows)
private def box19941_26_gram16_run32 : Option (Grid 12) := box19941_26_gram16_run32Rows.map Grid.ofRows
private theorem box19941_26_gram16_run32_eq : (box19941_26_gram16_run0.bind (run row19941Orientation.signs 2 0x53626532)) = box19941_26_gram16_run32 := by decide +kernel

private theorem box19941_26_gram16_run : box19941_26_gram15_left.bind (run row19941Orientation.signs 34 0x5362653263b15341321063b8869421535362b6526152653263b143b1b251534184b064b0213061204310321060b42153b652605254b153b150b140b1b671b251b731b031) = box19941_26_gram16_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x5362653263b15341321063b8869421535362b6526152653263b143b1b251534184b064b0213061204310321060b42153b652605254b153b150b140b1b671b251b731b031 box19941_26_gram16_run0_eq (box19941_26_gram16_run32_eq)

def box19941_26_gram16 : Tree 12 := .close 34 0x5362653263b15341321063b8869421535362b6526152653263b143b1b251534184b064b0213061204310321060b42153b652605254b153b150b140b1b671b251b731b031
private theorem box19941_26_gram16_checked : box19941_26_gram16.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram15_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram16_run (by decide +kernel)

private def box19941_26_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram15_right.bind (run row19941Orientation.signs 32 0x80949062605260b140b1b681b0519231903150212130321093b861b486949184b96421535362b6526152653264b163b1b67184b02130321061b481b321536152653264b163b153b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_26_gram17_run0 : Option (Grid 12) := box19941_26_gram17_run0Rows.map Grid.ofRows
private theorem box19941_26_gram17_run0_eq : (box19941_26_gram15_right.bind (run row19941Orientation.signs 32 0x80949062605260b140b1b681b0519231903150212130321093b861b486949184b96421535362b6526152653264b163b1b67184b02130321061b481b321536152653264b163b153b140b1b671b251b731b031)) = box19941_26_gram17_run0 := by decide +kernel

private def box19941_26_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram17_run0.bind (run row19941Orientation.signs 9 0x80949062605260b140b1b681b05192319031))).map Grid.toRows)
private def box19941_26_gram17_run32 : Option (Grid 12) := box19941_26_gram17_run32Rows.map Grid.ofRows
private theorem box19941_26_gram17_run32_eq : (box19941_26_gram17_run0.bind (run row19941Orientation.signs 9 0x80949062605260b140b1b681b05192319031)) = box19941_26_gram17_run32 := by decide +kernel

private theorem box19941_26_gram17_run : box19941_26_gram15_right.bind (run row19941Orientation.signs 41 0x80949062605260b140b1b681b0519231903150212130321093b861b486949184b96421535362b6526152653264b163b1b67184b02130321061b481b321536152653264b163b153b140b1b671b251b731b031) = box19941_26_gram17_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x80949062605260b140b1b681b0519231903150212130321093b861b486949184b96421535362b6526152653264b163b1b67184b02130321061b481b321536152653264b163b153b140b1b671b251b731b031 box19941_26_gram17_run0_eq (box19941_26_gram17_run32_eq)

def box19941_26_gram17 : Tree 12 := .close 41 0x80949062605260b140b1b681b0519231903150212130321093b861b486949184b96421535362b6526152653264b163b1b67184b02130321061b481b321536152653264b163b153b140b1b671b251b731b031
private theorem box19941_26_gram17_checked : box19941_26_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram15_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram17_run (by decide +kernel)

def box19941_26_gram15 : Tree 12 := .split 36 0x6152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b1 1 11 (44659758581682) box19941_26_gram16 box19941_26_gram17
private theorem box19941_26_gram15_checked : box19941_26_gram15.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram14_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram15_run box19941_26_gram15_left_eq box19941_26_gram15_right_eq box19941_26_gram16_checked box19941_26_gram17_checked

private theorem box19941_26_gram18_run : box19941_26_gram14_right.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram14_right :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram14_right

private def box19941_26_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram14_right 0 0 1 11 (44659758581682) false).map Grid.toRows)
private def box19941_26_gram18_left : Option (Grid 12) := box19941_26_gram18_leftRows.map Grid.ofRows
private theorem box19941_26_gram18_left_eq : splitChild? row19941Orientation.signs box19941_26_gram14_right 0 0 1 11 (44659758581682) false = box19941_26_gram18_left := by decide +kernel

private def box19941_26_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram14_right 0 0 1 11 (44659758581682) true).map Grid.toRows)
private def box19941_26_gram18_right : Option (Grid 12) := box19941_26_gram18_rightRows.map Grid.ofRows
private theorem box19941_26_gram18_right_eq : splitChild? row19941Orientation.signs box19941_26_gram14_right 0 0 1 11 (44659758581682) true = box19941_26_gram18_right := by decide +kernel

private def box19941_26_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram18_left.bind (run row19941Orientation.signs 22 0x215353622130321063b8869421535362b652b25184b064b0213032102153605253b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_26_gram19_run0 : Option (Grid 12) := box19941_26_gram19_run0Rows.map Grid.ofRows
private theorem box19941_26_gram19_run0_eq : (box19941_26_gram18_left.bind (run row19941Orientation.signs 22 0x215353622130321063b8869421535362b652b25184b064b0213032102153605253b150b140b1b671b731b031)) = box19941_26_gram19_run0 := by decide +kernel

private theorem box19941_26_gram19_run : box19941_26_gram18_left.bind (run row19941Orientation.signs 22 0x215353622130321063b8869421535362b652b25184b064b0213032102153605253b150b140b1b671b731b031) = box19941_26_gram19_run0 :=
  box19941_26_gram19_run0_eq

def box19941_26_gram19 : Tree 12 := .close 22 0x215353622130321063b8869421535362b652b25184b064b0213032102153605253b150b140b1b671b731b031
private theorem box19941_26_gram19_checked : box19941_26_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram18_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram19_run (by decide +kernel)

private def box19941_26_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram18_right.bind (run row19941Orientation.signs 10 0x31202153536232102153536221303210215353b1))).map Grid.toRows)
private def box19941_26_gram20_run0 : Option (Grid 12) := box19941_26_gram20_run0Rows.map Grid.ofRows
private theorem box19941_26_gram20_run0_eq : (box19941_26_gram18_right.bind (run row19941Orientation.signs 10 0x31202153536232102153536221303210215353b1)) = box19941_26_gram20_run0 := by decide +kernel

private theorem box19941_26_gram20_run : box19941_26_gram18_right.bind (run row19941Orientation.signs 10 0x31202153536232102153536221303210215353b1) = box19941_26_gram20_run0 :=
  box19941_26_gram20_run0_eq

def box19941_26_gram20 : Tree 12 := .close 10 0x31202153536232102153536221303210215353b1
private theorem box19941_26_gram20_checked : box19941_26_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram18_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram20_run (by decide +kernel)

def box19941_26_gram18 : Tree 12 := .split 0 0x0 1 11 (44659758581682) box19941_26_gram19 box19941_26_gram20
private theorem box19941_26_gram18_checked : box19941_26_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram14_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram18_run box19941_26_gram18_left_eq box19941_26_gram18_right_eq box19941_26_gram19_checked box19941_26_gram20_checked

def box19941_26_gram14 : Tree 12 := .split 46 0x6152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b171838173b073b6526152653263b170b1b2512130321087b381b3b0732153b652b25121303210 4 11 (39000603088564) box19941_26_gram15 box19941_26_gram18
private theorem box19941_26_gram14_checked : box19941_26_gram14.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram12_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram14_run box19941_26_gram14_left_eq box19941_26_gram14_right_eq box19941_26_gram15_checked box19941_26_gram18_checked

def box19941_26_gram12 : Tree 12 := .split 17 0x213032102153b652321070812130321087b381b3215365b253b1b671b251b731b031 3 11 (-152183712950926) box19941_26_gram13 box19941_26_gram14
private theorem box19941_26_gram12_checked : box19941_26_gram12.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram10_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram12_run box19941_26_gram12_left_eq box19941_26_gram12_right_eq box19941_26_gram13_checked box19941_26_gram14_checked

def box19941_26_gram10 : Tree 12 := .split 0 0x0 1 11 (39000603088564) box19941_26_gram11 box19941_26_gram12
private theorem box19941_26_gram10_checked : box19941_26_gram10.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram9_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram10_run box19941_26_gram10_left_eq box19941_26_gram10_right_eq box19941_26_gram11_checked box19941_26_gram12_checked

private def box19941_26_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram9_right.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_26_gram21_run0 : Option (Grid 12) := box19941_26_gram21_run0Rows.map Grid.ofRows
private theorem box19941_26_gram21_run0_eq : (box19941_26_gram9_right.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_26_gram21_run0 := by decide +kernel

private theorem box19941_26_gram21_run : box19941_26_gram9_right.bind (run row19941Orientation.signs 1 0x74ba) = box19941_26_gram21_run0 :=
  box19941_26_gram21_run0_eq

private def box19941_26_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram21_run0 0 0 1 11 (39000603088564) false).map Grid.toRows)
private def box19941_26_gram21_left : Option (Grid 12) := box19941_26_gram21_leftRows.map Grid.ofRows
private theorem box19941_26_gram21_left_eq : splitChild? row19941Orientation.signs box19941_26_gram21_run0 0 0 1 11 (39000603088564) false = box19941_26_gram21_left := by decide +kernel

private def box19941_26_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram21_run0 0 0 1 11 (39000603088564) true).map Grid.toRows)
private def box19941_26_gram21_right : Option (Grid 12) := box19941_26_gram21_rightRows.map Grid.ofRows
private theorem box19941_26_gram21_right_eq : splitChild? row19941Orientation.signs box19941_26_gram21_run0 0 0 1 11 (39000603088564) true = box19941_26_gram21_right := by decide +kernel

private def box19941_26_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram21_left.bind (run row19941Orientation.signs 28 0x10535362502121303210215353623210215353622130321021535362321021535362653232102153213063203210215321303210215353b1))).map Grid.toRows)
private def box19941_26_gram22_run0 : Option (Grid 12) := box19941_26_gram22_run0Rows.map Grid.ofRows
private theorem box19941_26_gram22_run0_eq : (box19941_26_gram21_left.bind (run row19941Orientation.signs 28 0x10535362502121303210215353623210215353622130321021535362321021535362653232102153213063203210215321303210215353b1)) = box19941_26_gram22_run0 := by decide +kernel

private theorem box19941_26_gram22_run : box19941_26_gram21_left.bind (run row19941Orientation.signs 28 0x10535362502121303210215353623210215353622130321021535362321021535362653232102153213063203210215321303210215353b1) = box19941_26_gram22_run0 :=
  box19941_26_gram22_run0_eq

def box19941_26_gram22 : Tree 12 := .close 28 0x10535362502121303210215353623210215353622130321021535362321021535362653232102153213063203210215321303210215353b1
private theorem box19941_26_gram22_checked : box19941_26_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram21_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram22_run (by decide +kernel)

private def box19941_26_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram21_right.bind (run row19941Orientation.signs 19 0x213032102153213063203210215370312130321074ba71baa1b470b4215353b1b051b731b031))).map Grid.toRows)
private def box19941_26_gram23_run0 : Option (Grid 12) := box19941_26_gram23_run0Rows.map Grid.ofRows
private theorem box19941_26_gram23_run0_eq : (box19941_26_gram21_right.bind (run row19941Orientation.signs 19 0x213032102153213063203210215370312130321074ba71baa1b470b4215353b1b051b731b031)) = box19941_26_gram23_run0 := by decide +kernel

private theorem box19941_26_gram23_run : box19941_26_gram21_right.bind (run row19941Orientation.signs 19 0x213032102153213063203210215370312130321074ba71baa1b470b4215353b1b051b731b031) = box19941_26_gram23_run0 :=
  box19941_26_gram23_run0_eq

private def box19941_26_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram23_run0 0 0 3 11 (-152183712950926) false).map Grid.toRows)
private def box19941_26_gram23_left : Option (Grid 12) := box19941_26_gram23_leftRows.map Grid.ofRows
private theorem box19941_26_gram23_left_eq : splitChild? row19941Orientation.signs box19941_26_gram23_run0 0 0 3 11 (-152183712950926) false = box19941_26_gram23_left := by decide +kernel

private def box19941_26_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram23_run0 0 0 3 11 (-152183712950926) true).map Grid.toRows)
private def box19941_26_gram23_right : Option (Grid 12) := box19941_26_gram23_rightRows.map Grid.ofRows
private theorem box19941_26_gram23_right_eq : splitChild? row19941Orientation.signs box19941_26_gram23_run0 0 0 3 11 (-152183712950926) true = box19941_26_gram23_right := by decide +kernel

private def box19941_26_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram23_left.bind (run row19941Orientation.signs 10 0x215353626532213032106375215375b153b1b731))).map Grid.toRows)
private def box19941_26_gram24_run0 : Option (Grid 12) := box19941_26_gram24_run0Rows.map Grid.ofRows
private theorem box19941_26_gram24_run0_eq : (box19941_26_gram23_left.bind (run row19941Orientation.signs 10 0x215353626532213032106375215375b153b1b731)) = box19941_26_gram24_run0 := by decide +kernel

private theorem box19941_26_gram24_run : box19941_26_gram23_left.bind (run row19941Orientation.signs 10 0x215353626532213032106375215375b153b1b731) = box19941_26_gram24_run0 :=
  box19941_26_gram24_run0_eq

def box19941_26_gram24 : Tree 12 := .close 10 0x215353626532213032106375215375b153b1b731
private theorem box19941_26_gram24_checked : box19941_26_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram23_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram24_run (by decide +kernel)

private def box19941_26_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram23_right.bind (run row19941Orientation.signs 25 0x6152653263b16152653263b181737253b6526152653263b1b2512130321087b381b3b0732153b65261526532b25121303210))).map Grid.toRows)
private def box19941_26_gram25_run0 : Option (Grid 12) := box19941_26_gram25_run0Rows.map Grid.ofRows
private theorem box19941_26_gram25_run0_eq : (box19941_26_gram23_right.bind (run row19941Orientation.signs 25 0x6152653263b16152653263b181737253b6526152653263b1b2512130321087b381b3b0732153b65261526532b25121303210)) = box19941_26_gram25_run0 := by decide +kernel

private theorem box19941_26_gram25_run : box19941_26_gram23_right.bind (run row19941Orientation.signs 25 0x6152653263b16152653263b181737253b6526152653263b1b2512130321087b381b3b0732153b65261526532b25121303210) = box19941_26_gram25_run0 :=
  box19941_26_gram25_run0_eq

private def box19941_26_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram25_run0 0 0 4 11 (61637225061036) false).map Grid.toRows)
private def box19941_26_gram25_left : Option (Grid 12) := box19941_26_gram25_leftRows.map Grid.ofRows
private theorem box19941_26_gram25_left_eq : splitChild? row19941Orientation.signs box19941_26_gram25_run0 0 0 4 11 (61637225061036) false = box19941_26_gram25_left := by decide +kernel

private def box19941_26_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram25_run0 0 0 4 11 (61637225061036) true).map Grid.toRows)
private def box19941_26_gram25_right : Option (Grid 12) := box19941_26_gram25_rightRows.map Grid.ofRows
private theorem box19941_26_gram25_right_eq : splitChild? row19941Orientation.signs box19941_26_gram25_run0 0 0 4 11 (61637225061036) true = box19941_26_gram25_right := by decide +kernel

private def box19941_26_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram25_left.bind (run row19941Orientation.signs 32 0x6152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b1703171baa1b46152653263b1))).map Grid.toRows)
private def box19941_26_gram26_run0 : Option (Grid 12) := box19941_26_gram26_run0Rows.map Grid.ofRows
private theorem box19941_26_gram26_run0_eq : (box19941_26_gram25_left.bind (run row19941Orientation.signs 32 0x6152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b1703171baa1b46152653263b1)) = box19941_26_gram26_run0 := by decide +kernel

private def box19941_26_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram26_run0.bind (run row19941Orientation.signs 7 0x6152653263b16152653263b16152))).map Grid.toRows)
private def box19941_26_gram26_run32 : Option (Grid 12) := box19941_26_gram26_run32Rows.map Grid.ofRows
private theorem box19941_26_gram26_run32_eq : (box19941_26_gram26_run0.bind (run row19941Orientation.signs 7 0x6152653263b16152653263b16152)) = box19941_26_gram26_run32 := by decide +kernel

private theorem box19941_26_gram26_run : box19941_26_gram25_left.bind (run row19941Orientation.signs 39 0x6152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b1703171baa1b46152653263b1) = box19941_26_gram26_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x6152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b1703171baa1b46152653263b1 box19941_26_gram26_run0_eq (box19941_26_gram26_run32_eq)

private def box19941_26_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram26_run32 0 0 1 11 (44659758581682) false).map Grid.toRows)
private def box19941_26_gram26_left : Option (Grid 12) := box19941_26_gram26_leftRows.map Grid.ofRows
private theorem box19941_26_gram26_left_eq : splitChild? row19941Orientation.signs box19941_26_gram26_run32 0 0 1 11 (44659758581682) false = box19941_26_gram26_left := by decide +kernel

private def box19941_26_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram26_run32 0 0 1 11 (44659758581682) true).map Grid.toRows)
private def box19941_26_gram26_right : Option (Grid 12) := box19941_26_gram26_rightRows.map Grid.ofRows
private theorem box19941_26_gram26_right_eq : splitChild? row19941Orientation.signs box19941_26_gram26_run32 0 0 1 11 (44659758581682) true = box19941_26_gram26_right := by decide +kernel

private def box19941_26_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram26_left.bind (run row19941Orientation.signs 32 0x809480b3b0739062605260b1b7a1b6719271b7619761502172402130321071ba42b5b26561b4b7a49184976421535362b6526152653274b164b163b1b671b25184b061b02130321074ba71baa1b461b4b7a42153b652605274b154b153b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_26_gram27_run0 : Option (Grid 12) := box19941_26_gram27_run0Rows.map Grid.ofRows
private theorem box19941_26_gram27_run0_eq : (box19941_26_gram26_left.bind (run row19941Orientation.signs 32 0x809480b3b0739062605260b1b7a1b6719271b7619761502172402130321071ba42b5b26561b4b7a49184976421535362b6526152653274b164b163b1b671b25184b061b02130321074ba71baa1b461b4b7a42153b652605274b154b153b150b140b1b671b251b731b031)) = box19941_26_gram27_run0 := by decide +kernel

private def box19941_26_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram27_run0.bind (run row19941Orientation.signs 21 0x809480b3b0739062605260b1b7a1b6719271b7619761502172402130321071ba42b5b26561b4b7a49184))).map Grid.toRows)
private def box19941_26_gram27_run32 : Option (Grid 12) := box19941_26_gram27_run32Rows.map Grid.ofRows
private theorem box19941_26_gram27_run32_eq : (box19941_26_gram27_run0.bind (run row19941Orientation.signs 21 0x809480b3b0739062605260b1b7a1b6719271b7619761502172402130321071ba42b5b26561b4b7a49184)) = box19941_26_gram27_run32 := by decide +kernel

private theorem box19941_26_gram27_run : box19941_26_gram26_left.bind (run row19941Orientation.signs 53 0x809480b3b0739062605260b1b7a1b6719271b7619761502172402130321071ba42b5b26561b4b7a49184976421535362b6526152653274b164b163b1b671b25184b061b02130321074ba71baa1b461b4b7a42153b652605274b154b153b150b140b1b671b251b731b031) = box19941_26_gram27_run32 :=
  run_from_eq row19941Orientation.signs 32 21 0x809480b3b0739062605260b1b7a1b6719271b7619761502172402130321071ba42b5b26561b4b7a49184976421535362b6526152653274b164b163b1b671b25184b061b02130321074ba71baa1b461b4b7a42153b652605274b154b153b150b140b1b671b251b731b031 box19941_26_gram27_run0_eq (box19941_26_gram27_run32_eq)

def box19941_26_gram27 : Tree 12 := .close 53 0x809480b3b0739062605260b1b7a1b6719271b7619761502172402130321071ba42b5b26561b4b7a49184976421535362b6526152653274b164b163b1b671b25184b061b02130321074ba71baa1b461b4b7a42153b652605274b154b153b150b140b1b671b251b731b031
private theorem box19941_26_gram27_checked : box19941_26_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram26_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram27_run (by decide +kernel)

private def box19941_26_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram26_right.bind (run row19941Orientation.signs 32 0x80949062605240515031502184b02130321092749764807321539243536274b164b142b160b1b67143717231703172402130321074ba71ba42b5b26561b487b321536152653274b154b163b153b143b140b1b671b731b031))).map Grid.toRows)
private def box19941_26_gram28_run0 : Option (Grid 12) := box19941_26_gram28_run0Rows.map Grid.ofRows
private theorem box19941_26_gram28_run0_eq : (box19941_26_gram26_right.bind (run row19941Orientation.signs 32 0x80949062605240515031502184b02130321092749764807321539243536274b164b142b160b1b67143717231703172402130321074ba71ba42b5b26561b487b321536152653274b154b163b153b143b140b1b671b731b031)) = box19941_26_gram28_run0 := by decide +kernel

private def box19941_26_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram28_run0.bind (run row19941Orientation.signs 12 0x80949062605240515031502184b021303210927497648073))).map Grid.toRows)
private def box19941_26_gram28_run32 : Option (Grid 12) := box19941_26_gram28_run32Rows.map Grid.ofRows
private theorem box19941_26_gram28_run32_eq : (box19941_26_gram28_run0.bind (run row19941Orientation.signs 12 0x80949062605240515031502184b021303210927497648073)) = box19941_26_gram28_run32 := by decide +kernel

private theorem box19941_26_gram28_run : box19941_26_gram26_right.bind (run row19941Orientation.signs 44 0x80949062605240515031502184b02130321092749764807321539243536274b164b142b160b1b67143717231703172402130321074ba71ba42b5b26561b487b321536152653274b154b163b153b143b140b1b671b731b031) = box19941_26_gram28_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x80949062605240515031502184b02130321092749764807321539243536274b164b142b160b1b67143717231703172402130321074ba71ba42b5b26561b487b321536152653274b154b163b153b143b140b1b671b731b031 box19941_26_gram28_run0_eq (box19941_26_gram28_run32_eq)

def box19941_26_gram28 : Tree 12 := .close 44 0x80949062605240515031502184b02130321092749764807321539243536274b164b142b160b1b67143717231703172402130321074ba71ba42b5b26561b487b321536152653274b154b163b153b143b140b1b671b731b031
private theorem box19941_26_gram28_checked : box19941_26_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram26_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram28_run (by decide +kernel)

def box19941_26_gram26 : Tree 12 := .split 39 0x6152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b1703171baa1b46152653263b1 1 11 (44659758581682) box19941_26_gram27 box19941_26_gram28
private theorem box19941_26_gram26_checked : box19941_26_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram25_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram26_run box19941_26_gram26_left_eq box19941_26_gram26_right_eq box19941_26_gram27_checked box19941_26_gram28_checked

private def box19941_26_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram25_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4))).map Grid.toRows)
private def box19941_26_gram29_run0 : Option (Grid 12) := box19941_26_gram29_run0Rows.map Grid.ofRows
private theorem box19941_26_gram29_run0_eq : (box19941_26_gram25_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4)) = box19941_26_gram29_run0 := by decide +kernel

private theorem box19941_26_gram29_run : box19941_26_gram25_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4) = box19941_26_gram29_run0 :=
  box19941_26_gram29_run0_eq

def box19941_26_gram29 : Tree 12 := .close 2 0xb1a7a1b4
private theorem box19941_26_gram29_checked : box19941_26_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram25_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram29_run (by decide +kernel)

def box19941_26_gram25 : Tree 12 := .split 25 0x6152653263b16152653263b181737253b6526152653263b1b2512130321087b381b3b0732153b65261526532b25121303210 4 11 (61637225061036) box19941_26_gram26 box19941_26_gram29
private theorem box19941_26_gram25_checked : box19941_26_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram23_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram25_run box19941_26_gram25_left_eq box19941_26_gram25_right_eq box19941_26_gram26_checked box19941_26_gram29_checked

def box19941_26_gram23 : Tree 12 := .split 19 0x213032102153213063203210215370312130321074ba71baa1b470b4215353b1b051b731b031 3 11 (-152183712950926) box19941_26_gram24 box19941_26_gram25
private theorem box19941_26_gram23_checked : box19941_26_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram21_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram23_run box19941_26_gram23_left_eq box19941_26_gram23_right_eq box19941_26_gram24_checked box19941_26_gram25_checked

def box19941_26_gram21 : Tree 12 := .split 1 0x74ba 1 11 (39000603088564) box19941_26_gram22 box19941_26_gram23
private theorem box19941_26_gram21_checked : box19941_26_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram9_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram21_run box19941_26_gram21_left_eq box19941_26_gram21_right_eq box19941_26_gram22_checked box19941_26_gram23_checked

def box19941_26_gram9 : Tree 12 := .split 1 0xb731 4 11 (50318914074800) box19941_26_gram10 box19941_26_gram21
private theorem box19941_26_gram9_checked : box19941_26_gram9.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram8_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram9_run box19941_26_gram9_left_eq box19941_26_gram9_right_eq box19941_26_gram10_checked box19941_26_gram21_checked

private theorem box19941_26_gram30_run : box19941_26_gram8_right.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram8_right :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram8_right

private def box19941_26_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram8_right 0 0 4 11 (50318914074800) false).map Grid.toRows)
private def box19941_26_gram30_left : Option (Grid 12) := box19941_26_gram30_leftRows.map Grid.ofRows
private theorem box19941_26_gram30_left_eq : splitChild? row19941Orientation.signs box19941_26_gram8_right 0 0 4 11 (50318914074800) false = box19941_26_gram30_left := by decide +kernel

private def box19941_26_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram8_right 0 0 4 11 (50318914074800) true).map Grid.toRows)
private def box19941_26_gram30_right : Option (Grid 12) := box19941_26_gram30_rightRows.map Grid.ofRows
private theorem box19941_26_gram30_right_eq : splitChild? row19941Orientation.signs box19941_26_gram8_right 0 0 4 11 (50318914074800) true = box19941_26_gram30_right := by decide +kernel

private theorem box19941_26_gram31_run : box19941_26_gram30_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram30_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram30_left

private def box19941_26_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram30_left 0 0 1 11 (61637225061036) false).map Grid.toRows)
private def box19941_26_gram31_left : Option (Grid 12) := box19941_26_gram31_leftRows.map Grid.ofRows
private theorem box19941_26_gram31_left_eq : splitChild? row19941Orientation.signs box19941_26_gram30_left 0 0 1 11 (61637225061036) false = box19941_26_gram31_left := by decide +kernel

private def box19941_26_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram30_left 0 0 1 11 (61637225061036) true).map Grid.toRows)
private def box19941_26_gram31_right : Option (Grid 12) := box19941_26_gram31_rightRows.map Grid.ofRows
private theorem box19941_26_gram31_right_eq : splitChild? row19941Orientation.signs box19941_26_gram30_left 0 0 1 11 (61637225061036) true = box19941_26_gram31_right := by decide +kernel

private def box19941_26_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram31_left.bind (run row19941Orientation.signs 15 0x2153536221303210215353623210215353626532213063203210215353b1))).map Grid.toRows)
private def box19941_26_gram32_run0 : Option (Grid 12) := box19941_26_gram32_run0Rows.map Grid.ofRows
private theorem box19941_26_gram32_run0_eq : (box19941_26_gram31_left.bind (run row19941Orientation.signs 15 0x2153536221303210215353623210215353626532213063203210215353b1)) = box19941_26_gram32_run0 := by decide +kernel

private theorem box19941_26_gram32_run : box19941_26_gram31_left.bind (run row19941Orientation.signs 15 0x2153536221303210215353623210215353626532213063203210215353b1) = box19941_26_gram32_run0 :=
  box19941_26_gram32_run0_eq

def box19941_26_gram32 : Tree 12 := .close 15 0x2153536221303210215353623210215353626532213063203210215353b1
private theorem box19941_26_gram32_checked : box19941_26_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram31_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram32_run (by decide +kernel)

private def box19941_26_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram31_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_26_gram33_run0 : Option (Grid 12) := box19941_26_gram33_run0Rows.map Grid.ofRows
private theorem box19941_26_gram33_run0_eq : (box19941_26_gram31_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_26_gram33_run0 := by decide +kernel

private theorem box19941_26_gram33_run : box19941_26_gram31_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_26_gram33_run0 :=
  box19941_26_gram33_run0_eq

def box19941_26_gram33 : Tree 12 := .close 1 0xb031
private theorem box19941_26_gram33_checked : box19941_26_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram31_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram33_run (by decide +kernel)

def box19941_26_gram31 : Tree 12 := .split 0 0x0 1 11 (61637225061036) box19941_26_gram32 box19941_26_gram33
private theorem box19941_26_gram31_checked : box19941_26_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram30_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram31_run box19941_26_gram31_left_eq box19941_26_gram31_right_eq box19941_26_gram32_checked box19941_26_gram33_checked

private theorem box19941_26_gram34_run : box19941_26_gram30_right.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram30_right :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram30_right

private def box19941_26_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram30_right 0 0 1 11 (61637225061036) false).map Grid.toRows)
private def box19941_26_gram34_left : Option (Grid 12) := box19941_26_gram34_leftRows.map Grid.ofRows
private theorem box19941_26_gram34_left_eq : splitChild? row19941Orientation.signs box19941_26_gram30_right 0 0 1 11 (61637225061036) false = box19941_26_gram34_left := by decide +kernel

private def box19941_26_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram30_right 0 0 1 11 (61637225061036) true).map Grid.toRows)
private def box19941_26_gram34_right : Option (Grid 12) := box19941_26_gram34_rightRows.map Grid.ofRows
private theorem box19941_26_gram34_right_eq : splitChild? row19941Orientation.signs box19941_26_gram30_right 0 0 1 11 (61637225061036) true = box19941_26_gram34_right := by decide +kernel

private def box19941_26_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram34_left.bind (run row19941Orientation.signs 15 0x2153536221303210215353623210215353626532213063203210215353b1))).map Grid.toRows)
private def box19941_26_gram35_run0 : Option (Grid 12) := box19941_26_gram35_run0Rows.map Grid.ofRows
private theorem box19941_26_gram35_run0_eq : (box19941_26_gram34_left.bind (run row19941Orientation.signs 15 0x2153536221303210215353623210215353626532213063203210215353b1)) = box19941_26_gram35_run0 := by decide +kernel

private theorem box19941_26_gram35_run : box19941_26_gram34_left.bind (run row19941Orientation.signs 15 0x2153536221303210215353623210215353626532213063203210215353b1) = box19941_26_gram35_run0 :=
  box19941_26_gram35_run0_eq

def box19941_26_gram35 : Tree 12 := .close 15 0x2153536221303210215353623210215353626532213063203210215353b1
private theorem box19941_26_gram35_checked : box19941_26_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram34_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram35_run (by decide +kernel)

private def box19941_26_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram34_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_26_gram36_run0 : Option (Grid 12) := box19941_26_gram36_run0Rows.map Grid.ofRows
private theorem box19941_26_gram36_run0_eq : (box19941_26_gram34_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_26_gram36_run0 := by decide +kernel

private theorem box19941_26_gram36_run : box19941_26_gram34_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_26_gram36_run0 :=
  box19941_26_gram36_run0_eq

def box19941_26_gram36 : Tree 12 := .close 1 0xb031
private theorem box19941_26_gram36_checked : box19941_26_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram34_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram36_run (by decide +kernel)

def box19941_26_gram34 : Tree 12 := .split 0 0x0 1 11 (61637225061036) box19941_26_gram35 box19941_26_gram36
private theorem box19941_26_gram34_checked : box19941_26_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram30_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram34_run box19941_26_gram34_left_eq box19941_26_gram34_right_eq box19941_26_gram35_checked box19941_26_gram36_checked

def box19941_26_gram30 : Tree 12 := .split 0 0x0 4 11 (50318914074800) box19941_26_gram31 box19941_26_gram34
private theorem box19941_26_gram30_checked : box19941_26_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram8_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram30_run box19941_26_gram30_left_eq box19941_26_gram30_right_eq box19941_26_gram31_checked box19941_26_gram34_checked

def box19941_26_gram8 : Tree 12 := .split 1 0x93b8 1 11 (50318914074800) box19941_26_gram9 box19941_26_gram30
theorem box19941_26_gram8_checked : box19941_26_gram8.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram7_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram8_run box19941_26_gram8_left_eq box19941_26_gram8_right_eq box19941_26_gram9_checked box19941_26_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
