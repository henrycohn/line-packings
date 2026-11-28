module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

/-! # Gram checks for row 19941 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_25_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram7_left.bind (run row19941Orientation.signs 1 0x93b8))).map Grid.toRows)
private def box19941_25_gram8_run0 : Option (Grid 12) := box19941_25_gram8_run0Rows.map Grid.ofRows
private theorem box19941_25_gram8_run0_eq : (box19941_25_gram7_left.bind (run row19941Orientation.signs 1 0x93b8)) = box19941_25_gram8_run0 := by decide +kernel

private theorem box19941_25_gram8_run : box19941_25_gram7_left.bind (run row19941Orientation.signs 1 0x93b8) = box19941_25_gram8_run0 :=
  box19941_25_gram8_run0_eq

private def box19941_25_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram8_run0 0 0 1 11 (49816930048273) false).map Grid.toRows)
private def box19941_25_gram8_left : Option (Grid 12) := box19941_25_gram8_leftRows.map Grid.ofRows
private theorem box19941_25_gram8_left_eq : splitChild? row19941Orientation.signs box19941_25_gram8_run0 0 0 1 11 (49816930048273) false = box19941_25_gram8_left := by decide +kernel

private def box19941_25_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram8_run0 0 0 1 11 (49816930048273) true).map Grid.toRows)
private def box19941_25_gram8_right : Option (Grid 12) := box19941_25_gram8_rightRows.map Grid.ofRows
private theorem box19941_25_gram8_right_eq : splitChild? row19941Orientation.signs box19941_25_gram8_run0 0 0 1 11 (49816930048273) true = box19941_25_gram8_right := by decide +kernel

private def box19941_25_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram8_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_25_gram9_run0 : Option (Grid 12) := box19941_25_gram9_run0Rows.map Grid.ofRows
private theorem box19941_25_gram9_run0_eq : (box19941_25_gram8_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_25_gram9_run0 := by decide +kernel

private theorem box19941_25_gram9_run : box19941_25_gram8_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_25_gram9_run0 :=
  box19941_25_gram9_run0_eq

private def box19941_25_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram9_run0 0 0 4 11 (49816930048273) false).map Grid.toRows)
private def box19941_25_gram9_left : Option (Grid 12) := box19941_25_gram9_leftRows.map Grid.ofRows
private theorem box19941_25_gram9_left_eq : splitChild? row19941Orientation.signs box19941_25_gram9_run0 0 0 4 11 (49816930048273) false = box19941_25_gram9_left := by decide +kernel

private def box19941_25_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram9_run0 0 0 4 11 (49816930048273) true).map Grid.toRows)
private def box19941_25_gram9_right : Option (Grid 12) := box19941_25_gram9_rightRows.map Grid.ofRows
private theorem box19941_25_gram9_right_eq : splitChild? row19941Orientation.signs box19941_25_gram9_run0 0 0 4 11 (49816930048273) true = box19941_25_gram9_right := by decide +kernel

private theorem box19941_25_gram10_run : box19941_25_gram9_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram9_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram9_left

private def box19941_25_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram9_left 0 0 1 11 (38475957199675) false).map Grid.toRows)
private def box19941_25_gram10_left : Option (Grid 12) := box19941_25_gram10_leftRows.map Grid.ofRows
private theorem box19941_25_gram10_left_eq : splitChild? row19941Orientation.signs box19941_25_gram9_left 0 0 1 11 (38475957199675) false = box19941_25_gram10_left := by decide +kernel

private def box19941_25_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram9_left 0 0 1 11 (38475957199675) true).map Grid.toRows)
private def box19941_25_gram10_right : Option (Grid 12) := box19941_25_gram10_rightRows.map Grid.ofRows
private theorem box19941_25_gram10_right_eq : splitChild? row19941Orientation.signs box19941_25_gram9_left 0 0 1 11 (38475957199675) true = box19941_25_gram10_right := by decide +kernel

private def box19941_25_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram10_left.bind (run row19941Orientation.signs 32 0x6152b052653263b12153b6526152653263b1b2515021213032102153b6526152653263b1b251213032102153b6526152653263b1b25121306120321042b561532153b65254b153b1b251))).map Grid.toRows)
private def box19941_25_gram11_run0 : Option (Grid 12) := box19941_25_gram11_run0Rows.map Grid.ofRows
private theorem box19941_25_gram11_run0_eq : (box19941_25_gram10_left.bind (run row19941Orientation.signs 32 0x6152b052653263b12153b6526152653263b1b2515021213032102153b6526152653263b1b251213032102153b6526152653263b1b25121306120321042b561532153b65254b153b1b251)) = box19941_25_gram11_run0 := by decide +kernel

private def box19941_25_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram11_run0.bind (run row19941Orientation.signs 5 0x6152b052653263b12153))).map Grid.toRows)
private def box19941_25_gram11_run32 : Option (Grid 12) := box19941_25_gram11_run32Rows.map Grid.ofRows
private theorem box19941_25_gram11_run32_eq : (box19941_25_gram11_run0.bind (run row19941Orientation.signs 5 0x6152b052653263b12153)) = box19941_25_gram11_run32 := by decide +kernel

private theorem box19941_25_gram11_run : box19941_25_gram10_left.bind (run row19941Orientation.signs 37 0x6152b052653263b12153b6526152653263b1b2515021213032102153b6526152653263b1b251213032102153b6526152653263b1b25121306120321042b561532153b65254b153b1b251) = box19941_25_gram11_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x6152b052653263b12153b6526152653263b1b2515021213032102153b6526152653263b1b251213032102153b6526152653263b1b25121306120321042b561532153b65254b153b1b251 box19941_25_gram11_run0_eq (box19941_25_gram11_run32_eq)

private def box19941_25_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram11_run32 0 0 3 11 (-151885685685653) false).map Grid.toRows)
private def box19941_25_gram11_left : Option (Grid 12) := box19941_25_gram11_leftRows.map Grid.ofRows
private theorem box19941_25_gram11_left_eq : splitChild? row19941Orientation.signs box19941_25_gram11_run32 0 0 3 11 (-151885685685653) false = box19941_25_gram11_left := by decide +kernel

private def box19941_25_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram11_run32 0 0 3 11 (-151885685685653) true).map Grid.toRows)
private def box19941_25_gram11_right : Option (Grid 12) := box19941_25_gram11_rightRows.map Grid.ofRows
private theorem box19941_25_gram11_right_eq : splitChild? row19941Orientation.signs box19941_25_gram11_run32 0 0 3 11 (-151885685685653) true = box19941_25_gram11_right := by decide +kernel

private def box19941_25_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram11_left.bind (run row19941Orientation.signs 21 0x64988496869486b164b1b67184b061b481b3b6526152653263b153b140b1b671b251b731b03121303210))).map Grid.toRows)
private def box19941_25_gram12_run0 : Option (Grid 12) := box19941_25_gram12_run0Rows.map Grid.ofRows
private theorem box19941_25_gram12_run0_eq : (box19941_25_gram11_left.bind (run row19941Orientation.signs 21 0x64988496869486b164b1b67184b061b481b3b6526152653263b153b140b1b671b251b731b03121303210)) = box19941_25_gram12_run0 := by decide +kernel

private theorem box19941_25_gram12_run : box19941_25_gram11_left.bind (run row19941Orientation.signs 21 0x64988496869486b164b1b67184b061b481b3b6526152653263b153b140b1b671b251b731b03121303210) = box19941_25_gram12_run0 :=
  box19941_25_gram12_run0_eq

def box19941_25_gram12 : Tree 12 := .close 21 0x64988496869486b164b1b67184b061b481b3b6526152653263b153b140b1b671b251b731b03121303210
private theorem box19941_25_gram12_checked : box19941_25_gram12.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram11_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram12_run (by decide +kernel)

private def box19941_25_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram11_right.bind (run row19941Orientation.signs 28 0x813080949062609492439043903193b8b9409184906260b184b061b4924364b1b6719041803181b34253605243b142b181b0431040b1b031))).map Grid.toRows)
private def box19941_25_gram13_run0 : Option (Grid 12) := box19941_25_gram13_run0Rows.map Grid.ofRows
private theorem box19941_25_gram13_run0_eq : (box19941_25_gram11_right.bind (run row19941Orientation.signs 28 0x813080949062609492439043903193b8b9409184906260b184b061b4924364b1b6719041803181b34253605243b142b181b0431040b1b031)) = box19941_25_gram13_run0 := by decide +kernel

private theorem box19941_25_gram13_run : box19941_25_gram11_right.bind (run row19941Orientation.signs 28 0x813080949062609492439043903193b8b9409184906260b184b061b4924364b1b6719041803181b34253605243b142b181b0431040b1b031) = box19941_25_gram13_run0 :=
  box19941_25_gram13_run0_eq

def box19941_25_gram13 : Tree 12 := .close 28 0x813080949062609492439043903193b8b9409184906260b184b061b4924364b1b6719041803181b34253605243b142b181b0431040b1b031
private theorem box19941_25_gram13_checked : box19941_25_gram13.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram11_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram13_run (by decide +kernel)

def box19941_25_gram11 : Tree 12 := .split 37 0x6152b052653263b12153b6526152653263b1b2515021213032102153b6526152653263b1b251213032102153b6526152653263b1b25121306120321042b561532153b65254b153b1b251 3 11 (-151885685685653) box19941_25_gram12 box19941_25_gram13
private theorem box19941_25_gram11_checked : box19941_25_gram11.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram10_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram11_run box19941_25_gram11_left_eq box19941_25_gram11_right_eq box19941_25_gram12_checked box19941_25_gram13_checked

private def box19941_25_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram10_right.bind (run row19941Orientation.signs 17 0x2130321071832153b652605260327081b25150212130321087b381b3215353b1b031))).map Grid.toRows)
private def box19941_25_gram14_run0 : Option (Grid 12) := box19941_25_gram14_run0Rows.map Grid.ofRows
private theorem box19941_25_gram14_run0_eq : (box19941_25_gram10_right.bind (run row19941Orientation.signs 17 0x2130321071832153b652605260327081b25150212130321087b381b3215353b1b031)) = box19941_25_gram14_run0 := by decide +kernel

private theorem box19941_25_gram14_run : box19941_25_gram10_right.bind (run row19941Orientation.signs 17 0x2130321071832153b652605260327081b25150212130321087b381b3215353b1b031) = box19941_25_gram14_run0 :=
  box19941_25_gram14_run0_eq

private def box19941_25_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram14_run0 0 0 3 11 (-151885685685653) false).map Grid.toRows)
private def box19941_25_gram14_left : Option (Grid 12) := box19941_25_gram14_leftRows.map Grid.ofRows
private theorem box19941_25_gram14_left_eq : splitChild? row19941Orientation.signs box19941_25_gram14_run0 0 0 3 11 (-151885685685653) false = box19941_25_gram14_left := by decide +kernel

private def box19941_25_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram14_run0 0 0 3 11 (-151885685685653) true).map Grid.toRows)
private def box19941_25_gram14_right : Option (Grid 12) := box19941_25_gram14_rightRows.map Grid.ofRows
private theorem box19941_25_gram14_right_eq : splitChild? row19941Orientation.signs box19941_25_gram14_run0 0 0 3 11 (-151885685685653) true = box19941_25_gram14_right := by decide +kernel

private def box19941_25_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram14_left.bind (run row19941Orientation.signs 18 0x5031502121303210215353622130321063752153653275b163b153b1b731213061203210))).map Grid.toRows)
private def box19941_25_gram15_run0 : Option (Grid 12) := box19941_25_gram15_run0Rows.map Grid.ofRows
private theorem box19941_25_gram15_run0_eq : (box19941_25_gram14_left.bind (run row19941Orientation.signs 18 0x5031502121303210215353622130321063752153653275b163b153b1b731213061203210)) = box19941_25_gram15_run0 := by decide +kernel

private theorem box19941_25_gram15_run : box19941_25_gram14_left.bind (run row19941Orientation.signs 18 0x5031502121303210215353622130321063752153653275b163b153b1b731213061203210) = box19941_25_gram15_run0 :=
  box19941_25_gram15_run0_eq

def box19941_25_gram15 : Tree 12 := .close 18 0x5031502121303210215353622130321063752153653275b163b153b1b731213061203210
private theorem box19941_25_gram15_checked : box19941_25_gram15.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram14_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram15_run (by decide +kernel)

private def box19941_25_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram14_right.bind (run row19941Orientation.signs 9 0x61207183b073605270b1502181b3b0736032))).map Grid.toRows)
private def box19941_25_gram16_run0 : Option (Grid 12) := box19941_25_gram16_run0Rows.map Grid.ofRows
private theorem box19941_25_gram16_run0_eq : (box19941_25_gram14_right.bind (run row19941Orientation.signs 9 0x61207183b073605270b1502181b3b0736032)) = box19941_25_gram16_run0 := by decide +kernel

private theorem box19941_25_gram16_run : box19941_25_gram14_right.bind (run row19941Orientation.signs 9 0x61207183b073605270b1502181b3b0736032) = box19941_25_gram16_run0 :=
  box19941_25_gram16_run0_eq

private def box19941_25_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram16_run0 0 0 4 11 (38475957199675) false).map Grid.toRows)
private def box19941_25_gram16_left : Option (Grid 12) := box19941_25_gram16_leftRows.map Grid.ofRows
private theorem box19941_25_gram16_left_eq : splitChild? row19941Orientation.signs box19941_25_gram16_run0 0 0 4 11 (38475957199675) false = box19941_25_gram16_left := by decide +kernel

private def box19941_25_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram16_run0 0 0 4 11 (38475957199675) true).map Grid.toRows)
private def box19941_25_gram16_right : Option (Grid 12) := box19941_25_gram16_rightRows.map Grid.ofRows
private theorem box19941_25_gram16_right_eq : splitChild? row19941Orientation.signs box19941_25_gram16_run0 0 0 4 11 (38475957199675) true = box19941_25_gram16_right := by decide +kernel

private theorem box19941_25_gram17_run : box19941_25_gram16_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram16_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram16_left

private def box19941_25_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram16_left 0 0 1 11 (44146443623974) false).map Grid.toRows)
private def box19941_25_gram17_left : Option (Grid 12) := box19941_25_gram17_leftRows.map Grid.ofRows
private theorem box19941_25_gram17_left_eq : splitChild? row19941Orientation.signs box19941_25_gram16_left 0 0 1 11 (44146443623974) false = box19941_25_gram17_left := by decide +kernel

private def box19941_25_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram16_left 0 0 1 11 (44146443623974) true).map Grid.toRows)
private def box19941_25_gram17_right : Option (Grid 12) := box19941_25_gram17_rightRows.map Grid.ofRows
private theorem box19941_25_gram17_right_eq : splitChild? row19941Orientation.signs box19941_25_gram16_left 0 0 1 11 (44146443623974) true = box19941_25_gram17_right := by decide +kernel

private def box19941_25_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram17_left.bind (run row19941Orientation.signs 32 0x5362653263b1536161b0b680321063b861b4869421535362b652b671b251534184b064b061b021304310321021536052653254b163b153b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_25_gram18_run0 : Option (Grid 12) := box19941_25_gram18_run0Rows.map Grid.ofRows
private theorem box19941_25_gram18_run0_eq : (box19941_25_gram17_left.bind (run row19941Orientation.signs 32 0x5362653263b1536161b0b680321063b861b4869421535362b652b671b251534184b064b061b021304310321021536052653254b163b153b150b140b1b671b731b031)) = box19941_25_gram18_run0 := by decide +kernel

private def box19941_25_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram18_run0.bind (run row19941Orientation.signs 1 0x5362))).map Grid.toRows)
private def box19941_25_gram18_run32 : Option (Grid 12) := box19941_25_gram18_run32Rows.map Grid.ofRows
private theorem box19941_25_gram18_run32_eq : (box19941_25_gram18_run0.bind (run row19941Orientation.signs 1 0x5362)) = box19941_25_gram18_run32 := by decide +kernel

private theorem box19941_25_gram18_run : box19941_25_gram17_left.bind (run row19941Orientation.signs 33 0x5362653263b1536161b0b680321063b861b4869421535362b652b671b251534184b064b061b021304310321021536052653254b163b153b150b140b1b671b731b031) = box19941_25_gram18_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x5362653263b1536161b0b680321063b861b4869421535362b652b671b251534184b064b061b021304310321021536052653254b163b153b150b140b1b671b731b031 box19941_25_gram18_run0_eq (box19941_25_gram18_run32_eq)

def box19941_25_gram18 : Tree 12 := .close 33 0x5362653263b1536161b0b680321063b861b4869421535362b652b671b251534184b064b061b021304310321021536052653254b163b153b150b140b1b671b731b031
private theorem box19941_25_gram18_checked : box19941_25_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram17_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram18_run (by decide +kernel)

private def box19941_25_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram17_right.bind (run row19941Orientation.signs 16 0x5362532121303210215353622130321021535362213032102153653263b153b1))).map Grid.toRows)
private def box19941_25_gram19_run0 : Option (Grid 12) := box19941_25_gram19_run0Rows.map Grid.ofRows
private theorem box19941_25_gram19_run0_eq : (box19941_25_gram17_right.bind (run row19941Orientation.signs 16 0x5362532121303210215353622130321021535362213032102153653263b153b1)) = box19941_25_gram19_run0 := by decide +kernel

private theorem box19941_25_gram19_run : box19941_25_gram17_right.bind (run row19941Orientation.signs 16 0x5362532121303210215353622130321021535362213032102153653263b153b1) = box19941_25_gram19_run0 :=
  box19941_25_gram19_run0_eq

def box19941_25_gram19 : Tree 12 := .close 16 0x5362532121303210215353622130321021535362213032102153653263b153b1
private theorem box19941_25_gram19_checked : box19941_25_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram17_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram19_run (by decide +kernel)

def box19941_25_gram17 : Tree 12 := .split 0 0x0 1 11 (44146443623974) box19941_25_gram18 box19941_25_gram19
private theorem box19941_25_gram17_checked : box19941_25_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram16_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram17_run box19941_25_gram17_left_eq box19941_25_gram17_right_eq box19941_25_gram18_checked box19941_25_gram19_checked

private theorem box19941_25_gram20_run : box19941_25_gram16_right.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram16_right :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram16_right

private def box19941_25_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram16_right 0 0 1 11 (44146443623974) false).map Grid.toRows)
private def box19941_25_gram20_left : Option (Grid 12) := box19941_25_gram20_leftRows.map Grid.ofRows
private theorem box19941_25_gram20_left_eq : splitChild? row19941Orientation.signs box19941_25_gram16_right 0 0 1 11 (44146443623974) false = box19941_25_gram20_left := by decide +kernel

private def box19941_25_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram16_right 0 0 1 11 (44146443623974) true).map Grid.toRows)
private def box19941_25_gram20_right : Option (Grid 12) := box19941_25_gram20_rightRows.map Grid.ofRows
private theorem box19941_25_gram20_right_eq : splitChild? row19941Orientation.signs box19941_25_gram16_right 0 0 1 11 (44146443623974) true = box19941_25_gram20_right := by decide +kernel

private def box19941_25_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram20_left.bind (run row19941Orientation.signs 29 0x8094906260b1b68061b486949243b65243b1b67184b064b061b04310321042b5b26521536052653254b163b153b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_25_gram21_run0 : Option (Grid 12) := box19941_25_gram21_run0Rows.map Grid.ofRows
private theorem box19941_25_gram21_run0_eq : (box19941_25_gram20_left.bind (run row19941Orientation.signs 29 0x8094906260b1b68061b486949243b65243b1b67184b064b061b04310321042b5b26521536052653254b163b153b150b140b1b671b251b731b031)) = box19941_25_gram21_run0 := by decide +kernel

private theorem box19941_25_gram21_run : box19941_25_gram20_left.bind (run row19941Orientation.signs 29 0x8094906260b1b68061b486949243b65243b1b67184b064b061b04310321042b5b26521536052653254b163b153b150b140b1b671b251b731b031) = box19941_25_gram21_run0 :=
  box19941_25_gram21_run0_eq

def box19941_25_gram21 : Tree 12 := .close 29 0x8094906260b1b68061b486949243b65243b1b67184b064b061b04310321042b5b26521536052653254b163b153b150b140b1b671b251b731b031
private theorem box19941_25_gram21_checked : box19941_25_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram20_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram21_run (by decide +kernel)

private def box19941_25_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram20_right.bind (run row19941Orientation.signs 16 0x53625321213032102153536221303210215353626532213063203210215353b1))).map Grid.toRows)
private def box19941_25_gram22_run0 : Option (Grid 12) := box19941_25_gram22_run0Rows.map Grid.ofRows
private theorem box19941_25_gram22_run0_eq : (box19941_25_gram20_right.bind (run row19941Orientation.signs 16 0x53625321213032102153536221303210215353626532213063203210215353b1)) = box19941_25_gram22_run0 := by decide +kernel

private theorem box19941_25_gram22_run : box19941_25_gram20_right.bind (run row19941Orientation.signs 16 0x53625321213032102153536221303210215353626532213063203210215353b1) = box19941_25_gram22_run0 :=
  box19941_25_gram22_run0_eq

def box19941_25_gram22 : Tree 12 := .close 16 0x53625321213032102153536221303210215353626532213063203210215353b1
private theorem box19941_25_gram22_checked : box19941_25_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram20_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram22_run (by decide +kernel)

def box19941_25_gram20 : Tree 12 := .split 0 0x0 1 11 (44146443623974) box19941_25_gram21 box19941_25_gram22
private theorem box19941_25_gram20_checked : box19941_25_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram16_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram20_run box19941_25_gram20_left_eq box19941_25_gram20_right_eq box19941_25_gram21_checked box19941_25_gram22_checked

def box19941_25_gram16 : Tree 12 := .split 9 0x61207183b073605270b1502181b3b0736032 4 11 (38475957199675) box19941_25_gram17 box19941_25_gram20
private theorem box19941_25_gram16_checked : box19941_25_gram16.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram14_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram16_run box19941_25_gram16_left_eq box19941_25_gram16_right_eq box19941_25_gram17_checked box19941_25_gram20_checked

def box19941_25_gram14 : Tree 12 := .split 17 0x2130321071832153b652605260327081b25150212130321087b381b3215353b1b031 3 11 (-151885685685653) box19941_25_gram15 box19941_25_gram16
private theorem box19941_25_gram14_checked : box19941_25_gram14.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram10_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram14_run box19941_25_gram14_left_eq box19941_25_gram14_right_eq box19941_25_gram15_checked box19941_25_gram16_checked

def box19941_25_gram10 : Tree 12 := .split 0 0x0 1 11 (38475957199675) box19941_25_gram11 box19941_25_gram14
private theorem box19941_25_gram10_checked : box19941_25_gram10.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram9_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram10_run box19941_25_gram10_left_eq box19941_25_gram10_right_eq box19941_25_gram11_checked box19941_25_gram14_checked

private def box19941_25_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram9_right.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_25_gram23_run0 : Option (Grid 12) := box19941_25_gram23_run0Rows.map Grid.ofRows
private theorem box19941_25_gram23_run0_eq : (box19941_25_gram9_right.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_25_gram23_run0 := by decide +kernel

private theorem box19941_25_gram23_run : box19941_25_gram9_right.bind (run row19941Orientation.signs 1 0x74ba) = box19941_25_gram23_run0 :=
  box19941_25_gram23_run0_eq

private def box19941_25_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram23_run0 0 0 1 11 (38475957199675) false).map Grid.toRows)
private def box19941_25_gram23_left : Option (Grid 12) := box19941_25_gram23_leftRows.map Grid.ofRows
private theorem box19941_25_gram23_left_eq : splitChild? row19941Orientation.signs box19941_25_gram23_run0 0 0 1 11 (38475957199675) false = box19941_25_gram23_left := by decide +kernel

private def box19941_25_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram23_run0 0 0 1 11 (38475957199675) true).map Grid.toRows)
private def box19941_25_gram23_right : Option (Grid 12) := box19941_25_gram23_rightRows.map Grid.ofRows
private theorem box19941_25_gram23_right_eq : splitChild? row19941Orientation.signs box19941_25_gram23_run0 0 0 1 11 (38475957199675) true = box19941_25_gram23_right := by decide +kernel

private def box19941_25_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram23_left.bind (run row19941Orientation.signs 30 0x213032102153b6526152b052653263b1b251213032102153b6526152653263b1b251753121306120321074ba71baa1b42153b65254b153b1b251b731))).map Grid.toRows)
private def box19941_25_gram24_run0 : Option (Grid 12) := box19941_25_gram24_run0Rows.map Grid.ofRows
private theorem box19941_25_gram24_run0_eq : (box19941_25_gram23_left.bind (run row19941Orientation.signs 30 0x213032102153b6526152b052653263b1b251213032102153b6526152653263b1b251753121306120321074ba71baa1b42153b65254b153b1b251b731)) = box19941_25_gram24_run0 := by decide +kernel

private theorem box19941_25_gram24_run : box19941_25_gram23_left.bind (run row19941Orientation.signs 30 0x213032102153b6526152b052653263b1b251213032102153b6526152653263b1b251753121306120321074ba71baa1b42153b65254b153b1b251b731) = box19941_25_gram24_run0 :=
  box19941_25_gram24_run0_eq

private def box19941_25_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram24_run0 0 0 3 11 (-151885685685653) false).map Grid.toRows)
private def box19941_25_gram24_left : Option (Grid 12) := box19941_25_gram24_leftRows.map Grid.ofRows
private theorem box19941_25_gram24_left_eq : splitChild? row19941Orientation.signs box19941_25_gram24_run0 0 0 3 11 (-151885685685653) false = box19941_25_gram24_left := by decide +kernel

private def box19941_25_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram24_run0 0 0 3 11 (-151885685685653) true).map Grid.toRows)
private def box19941_25_gram24_right : Option (Grid 12) := box19941_25_gram24_rightRows.map Grid.ofRows
private theorem box19941_25_gram24_right_eq : splitChild? row19941Orientation.signs box19941_25_gram24_run0 0 0 3 11 (-151885685685653) true = box19941_25_gram24_right := by decide +kernel

private def box19941_25_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram24_left.bind (run row19941Orientation.signs 29 0x61526532613263513251213032106375215353626152653263b175412130321074ba63752153b6526152653275b163b153b1b251b73121303210))).map Grid.toRows)
private def box19941_25_gram25_run0 : Option (Grid 12) := box19941_25_gram25_run0Rows.map Grid.ofRows
private theorem box19941_25_gram25_run0_eq : (box19941_25_gram24_left.bind (run row19941Orientation.signs 29 0x61526532613263513251213032106375215353626152653263b175412130321074ba63752153b6526152653275b163b153b1b251b73121303210)) = box19941_25_gram25_run0 := by decide +kernel

private theorem box19941_25_gram25_run : box19941_25_gram24_left.bind (run row19941Orientation.signs 29 0x61526532613263513251213032106375215353626152653263b175412130321074ba63752153b6526152653275b163b153b1b251b73121303210) = box19941_25_gram25_run0 :=
  box19941_25_gram25_run0_eq

def box19941_25_gram25 : Tree 12 := .close 29 0x61526532613263513251213032106375215353626152653263b175412130321074ba63752153b6526152653275b163b153b1b251b73121303210
private theorem box19941_25_gram25_checked : box19941_25_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram24_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram25_run (by decide +kernel)

private def box19941_25_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram24_right.bind (run row19941Orientation.signs 20 0x6152653263b16152653285b1803181b34253b652605263b143b143b081b040b1b251b03150213210))).map Grid.toRows)
private def box19941_25_gram26_run0 : Option (Grid 12) := box19941_25_gram26_run0Rows.map Grid.ofRows
private theorem box19941_25_gram26_run0_eq : (box19941_25_gram24_right.bind (run row19941Orientation.signs 20 0x6152653263b16152653285b1803181b34253b652605263b143b143b081b040b1b251b03150213210)) = box19941_25_gram26_run0 := by decide +kernel

private theorem box19941_25_gram26_run : box19941_25_gram24_right.bind (run row19941Orientation.signs 20 0x6152653263b16152653285b1803181b34253b652605263b143b143b081b040b1b251b03150213210) = box19941_25_gram26_run0 :=
  box19941_25_gram26_run0_eq

private def box19941_25_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram26_run0 0 0 4 11 (61157902896870) false).map Grid.toRows)
private def box19941_25_gram26_left : Option (Grid 12) := box19941_25_gram26_leftRows.map Grid.ofRows
private theorem box19941_25_gram26_left_eq : splitChild? row19941Orientation.signs box19941_25_gram26_run0 0 0 4 11 (61157902896870) false = box19941_25_gram26_left := by decide +kernel

private def box19941_25_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram26_run0 0 0 4 11 (61157902896870) true).map Grid.toRows)
private def box19941_25_gram26_right : Option (Grid 12) := box19941_25_gram26_rightRows.map Grid.ofRows
private theorem box19941_25_gram26_right_eq : splitChild? row19941Orientation.signs box19941_25_gram26_run0 0 0 4 11 (61157902896870) true = box19941_25_gram26_right := by decide +kernel

private def box19941_25_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram26_left.bind (run row19941Orientation.signs 32 0xb963936263b1b67161b0b980b960b64093b86498849686758694b9746074976487b3b073924390439062653274b163b142b160b140b1b7a1b6719031703184b064b061b075ba74ba71ba93b8b26561b460b4b0739243653263b142b170b1b7a1b67164b0b94071bab265b7a49384906261526532a5b174b163b160b1b671904184b074ba71baa1b461b4b7a491844253615392436152653274b154b163b143b142b140b1b67184b0))).map Grid.toRows)
private def box19941_25_gram27_run0 : Option (Grid 12) := box19941_25_gram27_run0Rows.map Grid.ofRows
private theorem box19941_25_gram27_run0_eq : (box19941_25_gram26_left.bind (run row19941Orientation.signs 32 0xb963936263b1b67161b0b980b960b64093b86498849686758694b9746074976487b3b073924390439062653274b163b142b160b140b1b7a1b6719031703184b064b061b075ba74ba71ba93b8b26561b460b4b0739243653263b142b170b1b7a1b67164b0b94071bab265b7a49384906261526532a5b174b163b160b1b671904184b074ba71baa1b461b4b7a491844253615392436152653274b154b163b143b142b140b1b67184b0)) = box19941_25_gram27_run0 := by decide +kernel

private def box19941_25_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram27_run0.bind (run row19941Orientation.signs 32 0xb963936263b1b67161b0b980b960b64093b86498849686758694b9746074976487b3b073924390439062653274b163b142b160b140b1b7a1b6719031703184b064b061b075ba74ba71ba93b8b26561b460b4b0739243653263b142b170b1b7a1b67164b0b94071ba))).map Grid.toRows)
private def box19941_25_gram27_run32 : Option (Grid 12) := box19941_25_gram27_run32Rows.map Grid.ofRows
private theorem box19941_25_gram27_run32_eq : (box19941_25_gram27_run0.bind (run row19941Orientation.signs 32 0xb963936263b1b67161b0b980b960b64093b86498849686758694b9746074976487b3b073924390439062653274b163b142b160b140b1b7a1b6719031703184b064b061b075ba74ba71ba93b8b26561b460b4b0739243653263b142b170b1b7a1b67164b0b94071ba)) = box19941_25_gram27_run32 := by decide +kernel

private def box19941_25_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram27_run32.bind (run row19941Orientation.signs 20 0xb963936263b1b67161b0b980b960b64093b86498849686758694b9746074976487b3b07392439043))).map Grid.toRows)
private def box19941_25_gram27_run64 : Option (Grid 12) := box19941_25_gram27_run64Rows.map Grid.ofRows
private theorem box19941_25_gram27_run64_eq : (box19941_25_gram27_run32.bind (run row19941Orientation.signs 20 0xb963936263b1b67161b0b980b960b64093b86498849686758694b9746074976487b3b07392439043)) = box19941_25_gram27_run64 := by decide +kernel

private theorem box19941_25_gram27_run : box19941_25_gram26_left.bind (run row19941Orientation.signs 84 0xb963936263b1b67161b0b980b960b64093b86498849686758694b9746074976487b3b073924390439062653274b163b142b160b140b1b7a1b6719031703184b064b061b075ba74ba71ba93b8b26561b460b4b0739243653263b142b170b1b7a1b67164b0b94071bab265b7a49384906261526532a5b174b163b160b1b671904184b074ba71baa1b461b4b7a491844253615392436152653274b154b163b143b142b140b1b67184b0) = box19941_25_gram27_run64 :=
  run_from_eq row19941Orientation.signs 32 52 0xb963936263b1b67161b0b980b960b64093b86498849686758694b9746074976487b3b073924390439062653274b163b142b160b140b1b7a1b6719031703184b064b061b075ba74ba71ba93b8b26561b460b4b0739243653263b142b170b1b7a1b67164b0b94071bab265b7a49384906261526532a5b174b163b160b1b671904184b074ba71baa1b461b4b7a491844253615392436152653274b154b163b143b142b140b1b67184b0 box19941_25_gram27_run0_eq (run_from_eq row19941Orientation.signs 32 20 0xb963936263b1b67161b0b980b960b64093b86498849686758694b9746074976487b3b073924390439062653274b163b142b160b140b1b7a1b6719031703184b064b061b075ba74ba71ba93b8b26561b460b4b0739243653263b142b170b1b7a1b67164b0b94071ba box19941_25_gram27_run32_eq (box19941_25_gram27_run64_eq))

def box19941_25_gram27 : Tree 12 := .close 84 0xb963936263b1b67161b0b980b960b64093b86498849686758694b9746074976487b3b073924390439062653274b163b142b160b140b1b7a1b6719031703184b064b061b075ba74ba71ba93b8b26561b460b4b0739243653263b142b170b1b7a1b67164b0b94071bab265b7a49384906261526532a5b174b163b160b1b671904184b074ba71baa1b461b4b7a491844253615392436152653274b154b163b143b142b140b1b67184b0
private theorem box19941_25_gram27_checked : box19941_25_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram26_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram27_run (by decide +kernel)

private def box19941_25_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram26_right.bind (run row19941Orientation.signs 5 0xb7a1b74174ba71baa1b4))).map Grid.toRows)
private def box19941_25_gram28_run0 : Option (Grid 12) := box19941_25_gram28_run0Rows.map Grid.ofRows
private theorem box19941_25_gram28_run0_eq : (box19941_25_gram26_right.bind (run row19941Orientation.signs 5 0xb7a1b74174ba71baa1b4)) = box19941_25_gram28_run0 := by decide +kernel

private theorem box19941_25_gram28_run : box19941_25_gram26_right.bind (run row19941Orientation.signs 5 0xb7a1b74174ba71baa1b4) = box19941_25_gram28_run0 :=
  box19941_25_gram28_run0_eq

def box19941_25_gram28 : Tree 12 := .close 5 0xb7a1b74174ba71baa1b4
private theorem box19941_25_gram28_checked : box19941_25_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram26_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram28_run (by decide +kernel)

def box19941_25_gram26 : Tree 12 := .split 20 0x6152653263b16152653285b1803181b34253b652605263b143b143b081b040b1b251b03150213210 4 11 (61157902896870) box19941_25_gram27 box19941_25_gram28
private theorem box19941_25_gram26_checked : box19941_25_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram24_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram26_run box19941_25_gram26_left_eq box19941_25_gram26_right_eq box19941_25_gram27_checked box19941_25_gram28_checked

def box19941_25_gram24 : Tree 12 := .split 30 0x213032102153b6526152b052653263b1b251213032102153b6526152653263b1b251753121306120321074ba71baa1b42153b65254b153b1b251b731 3 11 (-151885685685653) box19941_25_gram25 box19941_25_gram26
private theorem box19941_25_gram24_checked : box19941_25_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram23_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram24_run box19941_25_gram24_left_eq box19941_25_gram24_right_eq box19941_25_gram25_checked box19941_25_gram26_checked

private def box19941_25_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram23_right.bind (run row19941Orientation.signs 16 0x21302153b652b2517031321074ba71baa1b470b46153215353b1b051b731b031))).map Grid.toRows)
private def box19941_25_gram29_run0 : Option (Grid 12) := box19941_25_gram29_run0Rows.map Grid.ofRows
private theorem box19941_25_gram29_run0_eq : (box19941_25_gram23_right.bind (run row19941Orientation.signs 16 0x21302153b652b2517031321074ba71baa1b470b46153215353b1b051b731b031)) = box19941_25_gram29_run0 := by decide +kernel

private theorem box19941_25_gram29_run : box19941_25_gram23_right.bind (run row19941Orientation.signs 16 0x21302153b652b2517031321074ba71baa1b470b46153215353b1b051b731b031) = box19941_25_gram29_run0 :=
  box19941_25_gram29_run0_eq

private def box19941_25_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram29_run0 0 0 3 11 (-151885685685653) false).map Grid.toRows)
private def box19941_25_gram29_left : Option (Grid 12) := box19941_25_gram29_leftRows.map Grid.ofRows
private theorem box19941_25_gram29_left_eq : splitChild? row19941Orientation.signs box19941_25_gram29_run0 0 0 3 11 (-151885685685653) false = box19941_25_gram29_left := by decide +kernel

private def box19941_25_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram29_run0 0 0 3 11 (-151885685685653) true).map Grid.toRows)
private def box19941_25_gram29_right : Option (Grid 12) := box19941_25_gram29_rightRows.map Grid.ofRows
private theorem box19941_25_gram29_right_eq : splitChild? row19941Orientation.signs box19941_25_gram29_run0 0 0 3 11 (-151885685685653) true = box19941_25_gram29_right := by decide +kernel

private def box19941_25_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram29_left.bind (run row19941Orientation.signs 14 0x312021535362321063752153653275b163b153b1b731213061203210))).map Grid.toRows)
private def box19941_25_gram30_run0 : Option (Grid 12) := box19941_25_gram30_run0Rows.map Grid.ofRows
private theorem box19941_25_gram30_run0_eq : (box19941_25_gram29_left.bind (run row19941Orientation.signs 14 0x312021535362321063752153653275b163b153b1b731213061203210)) = box19941_25_gram30_run0 := by decide +kernel

private theorem box19941_25_gram30_run : box19941_25_gram29_left.bind (run row19941Orientation.signs 14 0x312021535362321063752153653275b163b153b1b731213061203210) = box19941_25_gram30_run0 :=
  box19941_25_gram30_run0_eq

def box19941_25_gram30 : Tree 12 := .close 14 0x312021535362321063752153653275b163b153b1b731213061203210
private theorem box19941_25_gram30_checked : box19941_25_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram29_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram30_run (by decide +kernel)

private def box19941_25_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram29_right.bind (run row19941Orientation.signs 8 0x21303210b07321536052502121303210))).map Grid.toRows)
private def box19941_25_gram31_run0 : Option (Grid 12) := box19941_25_gram31_run0Rows.map Grid.ofRows
private theorem box19941_25_gram31_run0_eq : (box19941_25_gram29_right.bind (run row19941Orientation.signs 8 0x21303210b07321536052502121303210)) = box19941_25_gram31_run0 := by decide +kernel

private theorem box19941_25_gram31_run : box19941_25_gram29_right.bind (run row19941Orientation.signs 8 0x21303210b07321536052502121303210) = box19941_25_gram31_run0 :=
  box19941_25_gram31_run0_eq

private def box19941_25_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram31_run0 0 0 4 11 (61157902896870) false).map Grid.toRows)
private def box19941_25_gram31_left : Option (Grid 12) := box19941_25_gram31_leftRows.map Grid.ofRows
private theorem box19941_25_gram31_left_eq : splitChild? row19941Orientation.signs box19941_25_gram31_run0 0 0 4 11 (61157902896870) false = box19941_25_gram31_left := by decide +kernel

private def box19941_25_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram31_run0 0 0 4 11 (61157902896870) true).map Grid.toRows)
private def box19941_25_gram31_right : Option (Grid 12) := box19941_25_gram31_rightRows.map Grid.ofRows
private theorem box19941_25_gram31_right_eq : splitChild? row19941Orientation.signs box19941_25_gram31_run0 0 0 4 11 (61157902896870) true = box19941_25_gram31_right := by decide +kernel

private def box19941_25_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram31_left.bind (run row19941Orientation.signs 32 0x61526532637060b1b67161b461526532b67163706152653260b1b671637061b46152653260b1b671637061b46152653260b1b671637061b46152653260b1b67163706152653260b1637061b460b1b671703171baa1b461b464b1b671))).map Grid.toRows)
private def box19941_25_gram32_run0 : Option (Grid 12) := box19941_25_gram32_run0Rows.map Grid.ofRows
private theorem box19941_25_gram32_run0_eq : (box19941_25_gram31_left.bind (run row19941Orientation.signs 32 0x61526532637060b1b67161b461526532b67163706152653260b1b671637061b46152653260b1b671637061b46152653260b1b671637061b46152653260b1b67163706152653260b1637061b460b1b671703171baa1b461b464b1b671)) = box19941_25_gram32_run0 := by decide +kernel

private def box19941_25_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram32_run0.bind (run row19941Orientation.signs 14 0x61526532637060b1b67161b461526532b67163706152653260b1b671))).map Grid.toRows)
private def box19941_25_gram32_run32 : Option (Grid 12) := box19941_25_gram32_run32Rows.map Grid.ofRows
private theorem box19941_25_gram32_run32_eq : (box19941_25_gram32_run0.bind (run row19941Orientation.signs 14 0x61526532637060b1b67161b461526532b67163706152653260b1b671)) = box19941_25_gram32_run32 := by decide +kernel

private theorem box19941_25_gram32_run : box19941_25_gram31_left.bind (run row19941Orientation.signs 46 0x61526532637060b1b67161b461526532b67163706152653260b1b671637061b46152653260b1b671637061b46152653260b1b671637061b46152653260b1b67163706152653260b1637061b460b1b671703171baa1b461b464b1b671) = box19941_25_gram32_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0x61526532637060b1b67161b461526532b67163706152653260b1b671637061b46152653260b1b671637061b46152653260b1b671637061b46152653260b1b67163706152653260b1637061b460b1b671703171baa1b461b464b1b671 box19941_25_gram32_run0_eq (box19941_25_gram32_run32_eq)

private def box19941_25_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram32_run32 0 0 1 11 (44146443623974) false).map Grid.toRows)
private def box19941_25_gram32_left : Option (Grid 12) := box19941_25_gram32_leftRows.map Grid.ofRows
private theorem box19941_25_gram32_left_eq : splitChild? row19941Orientation.signs box19941_25_gram32_run32 0 0 1 11 (44146443623974) false = box19941_25_gram32_left := by decide +kernel

private def box19941_25_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram32_run32 0 0 1 11 (44146443623974) true).map Grid.toRows)
private def box19941_25_gram32_right : Option (Grid 12) := box19941_25_gram32_rightRows.map Grid.ofRows
private theorem box19941_25_gram32_right_eq : splitChild? row19941Orientation.signs box19941_25_gram32_run32 0 0 1 11 (44146443623974) true = box19941_25_gram32_right := by decide +kernel

private def box19941_25_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram32_left.bind (run row19941Orientation.signs 32 0x2153536265326371536161b0b6802130321071ba63b821b5b26561b4b7a486945362b652653274b164b163b1b671b25184b061b02130321071baa1b461b4b7a42153b652605274b153b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_25_gram33_run0 : Option (Grid 12) := box19941_25_gram33_run0Rows.map Grid.ofRows
private theorem box19941_25_gram33_run0_eq : (box19941_25_gram32_left.bind (run row19941Orientation.signs 32 0x2153536265326371536161b0b6802130321071ba63b821b5b26561b4b7a486945362b652653274b164b163b1b671b25184b061b02130321071baa1b461b4b7a42153b652605274b153b150b140b1b671b251b731b031)) = box19941_25_gram33_run0 := by decide +kernel

private def box19941_25_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram33_run0.bind (run row19941Orientation.signs 11 0x2153536265326371536161b0b6802130321071ba63b8))).map Grid.toRows)
private def box19941_25_gram33_run32 : Option (Grid 12) := box19941_25_gram33_run32Rows.map Grid.ofRows
private theorem box19941_25_gram33_run32_eq : (box19941_25_gram33_run0.bind (run row19941Orientation.signs 11 0x2153536265326371536161b0b6802130321071ba63b8)) = box19941_25_gram33_run32 := by decide +kernel

private theorem box19941_25_gram33_run : box19941_25_gram32_left.bind (run row19941Orientation.signs 43 0x2153536265326371536161b0b6802130321071ba63b821b5b26561b4b7a486945362b652653274b164b163b1b671b25184b061b02130321071baa1b461b4b7a42153b652605274b153b150b140b1b671b251b731b031) = box19941_25_gram33_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x2153536265326371536161b0b6802130321071ba63b821b5b26561b4b7a486945362b652653274b164b163b1b671b25184b061b02130321071baa1b461b4b7a42153b652605274b153b150b140b1b671b251b731b031 box19941_25_gram33_run0_eq (box19941_25_gram33_run32_eq)

def box19941_25_gram33 : Tree 12 := .close 43 0x2153536265326371536161b0b6802130321071ba63b821b5b26561b4b7a486945362b652653274b164b163b1b671b25184b061b02130321071baa1b461b4b7a42153b652605274b153b150b140b1b671b251b731b031
private theorem box19941_25_gram33_checked : box19941_25_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram32_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram33_run (by decide +kernel)

private def box19941_25_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram32_right.bind (run row19941Orientation.signs 14 0x536253212130321021535362213032102153536221303210215353b1))).map Grid.toRows)
private def box19941_25_gram34_run0 : Option (Grid 12) := box19941_25_gram34_run0Rows.map Grid.ofRows
private theorem box19941_25_gram34_run0_eq : (box19941_25_gram32_right.bind (run row19941Orientation.signs 14 0x536253212130321021535362213032102153536221303210215353b1)) = box19941_25_gram34_run0 := by decide +kernel

private theorem box19941_25_gram34_run : box19941_25_gram32_right.bind (run row19941Orientation.signs 14 0x536253212130321021535362213032102153536221303210215353b1) = box19941_25_gram34_run0 :=
  box19941_25_gram34_run0_eq

def box19941_25_gram34 : Tree 12 := .close 14 0x536253212130321021535362213032102153536221303210215353b1
private theorem box19941_25_gram34_checked : box19941_25_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram32_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram34_run (by decide +kernel)

def box19941_25_gram32 : Tree 12 := .split 46 0x61526532637060b1b67161b461526532b67163706152653260b1b671637061b46152653260b1b671637061b46152653260b1b671637061b46152653260b1b67163706152653260b1637061b460b1b671703171baa1b461b464b1b671 1 11 (44146443623974) box19941_25_gram33 box19941_25_gram34
private theorem box19941_25_gram32_checked : box19941_25_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram31_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram32_run box19941_25_gram32_left_eq box19941_25_gram32_right_eq box19941_25_gram33_checked box19941_25_gram34_checked

private def box19941_25_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram31_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4))).map Grid.toRows)
private def box19941_25_gram35_run0 : Option (Grid 12) := box19941_25_gram35_run0Rows.map Grid.ofRows
private theorem box19941_25_gram35_run0_eq : (box19941_25_gram31_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4)) = box19941_25_gram35_run0 := by decide +kernel

private theorem box19941_25_gram35_run : box19941_25_gram31_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4) = box19941_25_gram35_run0 :=
  box19941_25_gram35_run0_eq

def box19941_25_gram35 : Tree 12 := .close 2 0xb1a7a1b4
private theorem box19941_25_gram35_checked : box19941_25_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram31_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram35_run (by decide +kernel)

def box19941_25_gram31 : Tree 12 := .split 8 0x21303210b07321536052502121303210 4 11 (61157902896870) box19941_25_gram32 box19941_25_gram35
private theorem box19941_25_gram31_checked : box19941_25_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram29_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram31_run box19941_25_gram31_left_eq box19941_25_gram31_right_eq box19941_25_gram32_checked box19941_25_gram35_checked

def box19941_25_gram29 : Tree 12 := .split 16 0x21302153b652b2517031321074ba71baa1b470b46153215353b1b051b731b031 3 11 (-151885685685653) box19941_25_gram30 box19941_25_gram31
private theorem box19941_25_gram29_checked : box19941_25_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram23_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram29_run box19941_25_gram29_left_eq box19941_25_gram29_right_eq box19941_25_gram30_checked box19941_25_gram31_checked

def box19941_25_gram23 : Tree 12 := .split 1 0x74ba 1 11 (38475957199675) box19941_25_gram24 box19941_25_gram29
private theorem box19941_25_gram23_checked : box19941_25_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram9_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram23_run box19941_25_gram23_left_eq box19941_25_gram23_right_eq box19941_25_gram24_checked box19941_25_gram29_checked

def box19941_25_gram9 : Tree 12 := .split 1 0xb731 4 11 (49816930048273) box19941_25_gram10 box19941_25_gram23
private theorem box19941_25_gram9_checked : box19941_25_gram9.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram8_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram9_run box19941_25_gram9_left_eq box19941_25_gram9_right_eq box19941_25_gram10_checked box19941_25_gram23_checked

private theorem box19941_25_gram36_run : box19941_25_gram8_right.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram8_right :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram8_right

private def box19941_25_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram8_right 0 0 4 11 (49816930048273) false).map Grid.toRows)
private def box19941_25_gram36_left : Option (Grid 12) := box19941_25_gram36_leftRows.map Grid.ofRows
private theorem box19941_25_gram36_left_eq : splitChild? row19941Orientation.signs box19941_25_gram8_right 0 0 4 11 (49816930048273) false = box19941_25_gram36_left := by decide +kernel

private def box19941_25_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram8_right 0 0 4 11 (49816930048273) true).map Grid.toRows)
private def box19941_25_gram36_right : Option (Grid 12) := box19941_25_gram36_rightRows.map Grid.ofRows
private theorem box19941_25_gram36_right_eq : splitChild? row19941Orientation.signs box19941_25_gram8_right 0 0 4 11 (49816930048273) true = box19941_25_gram36_right := by decide +kernel

private theorem box19941_25_gram37_run : box19941_25_gram36_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram36_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram36_left

private def box19941_25_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram36_left 0 0 1 11 (61157902896870) false).map Grid.toRows)
private def box19941_25_gram37_left : Option (Grid 12) := box19941_25_gram37_leftRows.map Grid.ofRows
private theorem box19941_25_gram37_left_eq : splitChild? row19941Orientation.signs box19941_25_gram36_left 0 0 1 11 (61157902896870) false = box19941_25_gram37_left := by decide +kernel

private def box19941_25_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram36_left 0 0 1 11 (61157902896870) true).map Grid.toRows)
private def box19941_25_gram37_right : Option (Grid 12) := box19941_25_gram37_rightRows.map Grid.ofRows
private theorem box19941_25_gram37_right_eq : splitChild? row19941Orientation.signs box19941_25_gram36_left 0 0 1 11 (61157902896870) true = box19941_25_gram37_right := by decide +kernel

private def box19941_25_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram37_left.bind (run row19941Orientation.signs 18 0x1053536250212130321021535362321021535362653232102153213063203210215353b1))).map Grid.toRows)
private def box19941_25_gram38_run0 : Option (Grid 12) := box19941_25_gram38_run0Rows.map Grid.ofRows
private theorem box19941_25_gram38_run0_eq : (box19941_25_gram37_left.bind (run row19941Orientation.signs 18 0x1053536250212130321021535362321021535362653232102153213063203210215353b1)) = box19941_25_gram38_run0 := by decide +kernel

private theorem box19941_25_gram38_run : box19941_25_gram37_left.bind (run row19941Orientation.signs 18 0x1053536250212130321021535362321021535362653232102153213063203210215353b1) = box19941_25_gram38_run0 :=
  box19941_25_gram38_run0_eq

def box19941_25_gram38 : Tree 12 := .close 18 0x1053536250212130321021535362321021535362653232102153213063203210215353b1
private theorem box19941_25_gram38_checked : box19941_25_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram37_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram38_run (by decide +kernel)

private def box19941_25_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram37_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_25_gram39_run0 : Option (Grid 12) := box19941_25_gram39_run0Rows.map Grid.ofRows
private theorem box19941_25_gram39_run0_eq : (box19941_25_gram37_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_25_gram39_run0 := by decide +kernel

private theorem box19941_25_gram39_run : box19941_25_gram37_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_25_gram39_run0 :=
  box19941_25_gram39_run0_eq

def box19941_25_gram39 : Tree 12 := .close 1 0xb031
private theorem box19941_25_gram39_checked : box19941_25_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram37_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram39_run (by decide +kernel)

def box19941_25_gram37 : Tree 12 := .split 0 0x0 1 11 (61157902896870) box19941_25_gram38 box19941_25_gram39
private theorem box19941_25_gram37_checked : box19941_25_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram36_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram37_run box19941_25_gram37_left_eq box19941_25_gram37_right_eq box19941_25_gram38_checked box19941_25_gram39_checked

private theorem box19941_25_gram40_run : box19941_25_gram36_right.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram36_right :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram36_right

private def box19941_25_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram36_right 0 0 1 11 (61157902896870) false).map Grid.toRows)
private def box19941_25_gram40_left : Option (Grid 12) := box19941_25_gram40_leftRows.map Grid.ofRows
private theorem box19941_25_gram40_left_eq : splitChild? row19941Orientation.signs box19941_25_gram36_right 0 0 1 11 (61157902896870) false = box19941_25_gram40_left := by decide +kernel

private def box19941_25_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram36_right 0 0 1 11 (61157902896870) true).map Grid.toRows)
private def box19941_25_gram40_right : Option (Grid 12) := box19941_25_gram40_rightRows.map Grid.ofRows
private theorem box19941_25_gram40_right_eq : splitChild? row19941Orientation.signs box19941_25_gram36_right 0 0 1 11 (61157902896870) true = box19941_25_gram40_right := by decide +kernel

private def box19941_25_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram40_left.bind (run row19941Orientation.signs 18 0x1053536250212130321021535362321021535362653232102153213063203210215353b1))).map Grid.toRows)
private def box19941_25_gram41_run0 : Option (Grid 12) := box19941_25_gram41_run0Rows.map Grid.ofRows
private theorem box19941_25_gram41_run0_eq : (box19941_25_gram40_left.bind (run row19941Orientation.signs 18 0x1053536250212130321021535362321021535362653232102153213063203210215353b1)) = box19941_25_gram41_run0 := by decide +kernel

private theorem box19941_25_gram41_run : box19941_25_gram40_left.bind (run row19941Orientation.signs 18 0x1053536250212130321021535362321021535362653232102153213063203210215353b1) = box19941_25_gram41_run0 :=
  box19941_25_gram41_run0_eq

def box19941_25_gram41 : Tree 12 := .close 18 0x1053536250212130321021535362321021535362653232102153213063203210215353b1
private theorem box19941_25_gram41_checked : box19941_25_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram40_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram41_run (by decide +kernel)

private def box19941_25_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram40_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_25_gram42_run0 : Option (Grid 12) := box19941_25_gram42_run0Rows.map Grid.ofRows
private theorem box19941_25_gram42_run0_eq : (box19941_25_gram40_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_25_gram42_run0 := by decide +kernel

private theorem box19941_25_gram42_run : box19941_25_gram40_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_25_gram42_run0 :=
  box19941_25_gram42_run0_eq

def box19941_25_gram42 : Tree 12 := .close 1 0xb031
private theorem box19941_25_gram42_checked : box19941_25_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram40_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram42_run (by decide +kernel)

def box19941_25_gram40 : Tree 12 := .split 0 0x0 1 11 (61157902896870) box19941_25_gram41 box19941_25_gram42
private theorem box19941_25_gram40_checked : box19941_25_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram36_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram40_run box19941_25_gram40_left_eq box19941_25_gram40_right_eq box19941_25_gram41_checked box19941_25_gram42_checked

def box19941_25_gram36 : Tree 12 := .split 0 0x0 4 11 (49816930048273) box19941_25_gram37 box19941_25_gram40
private theorem box19941_25_gram36_checked : box19941_25_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram8_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram36_run box19941_25_gram36_left_eq box19941_25_gram36_right_eq box19941_25_gram37_checked box19941_25_gram40_checked

def box19941_25_gram8 : Tree 12 := .split 1 0x93b8 1 11 (49816930048273) box19941_25_gram9 box19941_25_gram36
theorem box19941_25_gram8_checked : box19941_25_gram8.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram7_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram8_run box19941_25_gram8_left_eq box19941_25_gram8_right_eq box19941_25_gram9_checked box19941_25_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
