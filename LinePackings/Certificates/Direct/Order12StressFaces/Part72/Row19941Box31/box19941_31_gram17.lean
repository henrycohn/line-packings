module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

/-! # Gram checks for row 19941 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_31_gram17_run : box19941_31_gram16_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram16_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram16_left

private def box19941_31_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram16_left 0 0 1 11 (41630651223080) false).map Grid.toRows)
private def box19941_31_gram17_left : Option (Grid 12) := box19941_31_gram17_leftRows.map Grid.ofRows
private theorem box19941_31_gram17_left_eq : splitChild? row19941Orientation.signs box19941_31_gram16_left 0 0 1 11 (41630651223080) false = box19941_31_gram17_left := by decide +kernel

private def box19941_31_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram16_left 0 0 1 11 (41630651223080) true).map Grid.toRows)
private def box19941_31_gram17_right : Option (Grid 12) := box19941_31_gram17_rightRows.map Grid.ofRows
private theorem box19941_31_gram17_right_eq : splitChild? row19941Orientation.signs box19941_31_gram16_left 0 0 1 11 (41630651223080) true = box19941_31_gram17_right := by decide +kernel

private def box19941_31_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram17_left.bind (run row19941Orientation.signs 9 0x81b0431042b5b65254b140b1b671b731b031))).map Grid.toRows)
private def box19941_31_gram18_run0 : Option (Grid 12) := box19941_31_gram18_run0Rows.map Grid.ofRows
private theorem box19941_31_gram18_run0_eq : (box19941_31_gram17_left.bind (run row19941Orientation.signs 9 0x81b0431042b5b65254b140b1b671b731b031)) = box19941_31_gram18_run0 := by decide +kernel

private theorem box19941_31_gram18_run : box19941_31_gram17_left.bind (run row19941Orientation.signs 9 0x81b0431042b5b65254b140b1b671b731b031) = box19941_31_gram18_run0 :=
  box19941_31_gram18_run0_eq

private def box19941_31_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram18_run0 0 0 3 11 (-131267027983806) false).map Grid.toRows)
private def box19941_31_gram18_left : Option (Grid 12) := box19941_31_gram18_leftRows.map Grid.ofRows
private theorem box19941_31_gram18_left_eq : splitChild? row19941Orientation.signs box19941_31_gram18_run0 0 0 3 11 (-131267027983806) false = box19941_31_gram18_left := by decide +kernel

private def box19941_31_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram18_run0 0 0 3 11 (-131267027983806) true).map Grid.toRows)
private def box19941_31_gram18_right : Option (Grid 12) := box19941_31_gram18_rightRows.map Grid.ofRows
private theorem box19941_31_gram18_right_eq : splitChild? row19941Orientation.signs box19941_31_gram18_run0 0 0 3 11 (-131267027983806) true = box19941_31_gram18_right := by decide +kernel

private def box19941_31_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram18_left.bind (run row19941Orientation.signs 5 0x803181b340b1b731b031))).map Grid.toRows)
private def box19941_31_gram19_run0 : Option (Grid 12) := box19941_31_gram19_run0Rows.map Grid.ofRows
private theorem box19941_31_gram19_run0_eq : (box19941_31_gram18_left.bind (run row19941Orientation.signs 5 0x803181b340b1b731b031)) = box19941_31_gram19_run0 := by decide +kernel

private theorem box19941_31_gram19_run : box19941_31_gram18_left.bind (run row19941Orientation.signs 5 0x803181b340b1b731b031) = box19941_31_gram19_run0 :=
  box19941_31_gram19_run0_eq

private def box19941_31_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram19_run0 0 0 4 11 (41630651223080) false).map Grid.toRows)
private def box19941_31_gram19_left : Option (Grid 12) := box19941_31_gram19_leftRows.map Grid.ofRows
private theorem box19941_31_gram19_left_eq : splitChild? row19941Orientation.signs box19941_31_gram19_run0 0 0 4 11 (41630651223080) false = box19941_31_gram19_left := by decide +kernel

private def box19941_31_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram19_run0 0 0 4 11 (41630651223080) true).map Grid.toRows)
private def box19941_31_gram19_right : Option (Grid 12) := box19941_31_gram19_rightRows.map Grid.ofRows
private theorem box19941_31_gram19_right_eq : splitChild? row19941Orientation.signs box19941_31_gram19_run0 0 0 4 11 (41630651223080) true = box19941_31_gram19_right := by decide +kernel

private def box19941_31_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram19_left.bind (run row19941Orientation.signs 32 0x42532153605261b02130321060b450b421536052653263b1b67164b061b0213032102153b6526052b671b251534161b02130321054ba50b493842153a5b1b671534184b054baa1b5a5b4a1b443b140b1))).map Grid.toRows)
private def box19941_31_gram20_run0 : Option (Grid 12) := box19941_31_gram20_run0Rows.map Grid.ofRows
private theorem box19941_31_gram20_run0_eq : (box19941_31_gram19_left.bind (run row19941Orientation.signs 32 0x42532153605261b02130321060b450b421536052653263b1b67164b061b0213032102153b6526052b671b251534161b02130321054ba50b493842153a5b1b671534184b054baa1b5a5b4a1b443b140b1)) = box19941_31_gram20_run0 := by decide +kernel

private def box19941_31_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram20_run0.bind (run row19941Orientation.signs 8 0x42532153605261b02130321060b450b4))).map Grid.toRows)
private def box19941_31_gram20_run32 : Option (Grid 12) := box19941_31_gram20_run32Rows.map Grid.ofRows
private theorem box19941_31_gram20_run32_eq : (box19941_31_gram20_run0.bind (run row19941Orientation.signs 8 0x42532153605261b02130321060b450b4)) = box19941_31_gram20_run32 := by decide +kernel

private theorem box19941_31_gram20_run : box19941_31_gram19_left.bind (run row19941Orientation.signs 40 0x42532153605261b02130321060b450b421536052653263b1b67164b061b0213032102153b6526052b671b251534161b02130321054ba50b493842153a5b1b671534184b054baa1b5a5b4a1b443b140b1) = box19941_31_gram20_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x42532153605261b02130321060b450b421536052653263b1b67164b061b0213032102153b6526052b671b251534161b02130321054ba50b493842153a5b1b671534184b054baa1b5a5b4a1b443b140b1 box19941_31_gram20_run0_eq (box19941_31_gram20_run32_eq)

private def box19941_31_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram20_run32 0 0 1 11 (36028377675535) false).map Grid.toRows)
private def box19941_31_gram20_left : Option (Grid 12) := box19941_31_gram20_leftRows.map Grid.ofRows
private theorem box19941_31_gram20_left_eq : splitChild? row19941Orientation.signs box19941_31_gram20_run32 0 0 1 11 (36028377675535) false = box19941_31_gram20_left := by decide +kernel

private def box19941_31_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram20_run32 0 0 1 11 (36028377675535) true).map Grid.toRows)
private def box19941_31_gram20_right : Option (Grid 12) := box19941_31_gram20_rightRows.map Grid.ofRows
private theorem box19941_31_gram20_right_eq : splitChild? row19941Orientation.signs box19941_31_gram20_run32 0 0 1 11 (36028377675535) true = box19941_31_gram20_right := by decide +kernel

private def box19941_31_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram20_left.bind (run row19941Orientation.signs 22 0x80949062605260b15031615392435362534190418031321093b821b5918484b381b34253b94354b163b143b1))).map Grid.toRows)
private def box19941_31_gram21_run0 : Option (Grid 12) := box19941_31_gram21_run0Rows.map Grid.ofRows
private theorem box19941_31_gram21_run0_eq : (box19941_31_gram20_left.bind (run row19941Orientation.signs 22 0x80949062605260b15031615392435362534190418031321093b821b5918484b381b34253b94354b163b143b1)) = box19941_31_gram21_run0 := by decide +kernel

private theorem box19941_31_gram21_run : box19941_31_gram20_left.bind (run row19941Orientation.signs 22 0x80949062605260b15031615392435362534190418031321093b821b5918484b381b34253b94354b163b143b1) = box19941_31_gram21_run0 :=
  box19941_31_gram21_run0_eq

def box19941_31_gram21 : Tree 12 := .close 22 0x80949062605260b15031615392435362534190418031321093b821b5918484b381b34253b94354b163b143b1
private theorem box19941_31_gram21_checked : box19941_31_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram20_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram21_run (by decide +kernel)

private def box19941_31_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram20_right.bind (run row19941Orientation.signs 32 0x84908430809490626052653263b160b150b1b6719041803184b061b0321061b460b450b4918481b321539243b65254b153b143b142b140b1b671b251b731b03121303210))).map Grid.toRows)
private def box19941_31_gram22_run0 : Option (Grid 12) := box19941_31_gram22_run0Rows.map Grid.ofRows
private theorem box19941_31_gram22_run0_eq : (box19941_31_gram20_right.bind (run row19941Orientation.signs 32 0x84908430809490626052653263b160b150b1b6719041803184b061b0321061b460b450b4918481b321539243b65254b153b143b142b140b1b671b251b731b03121303210)) = box19941_31_gram22_run0 := by decide +kernel

private def box19941_31_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram22_run0.bind (run row19941Orientation.signs 2 0x84908430))).map Grid.toRows)
private def box19941_31_gram22_run32 : Option (Grid 12) := box19941_31_gram22_run32Rows.map Grid.ofRows
private theorem box19941_31_gram22_run32_eq : (box19941_31_gram22_run0.bind (run row19941Orientation.signs 2 0x84908430)) = box19941_31_gram22_run32 := by decide +kernel

private theorem box19941_31_gram22_run : box19941_31_gram20_right.bind (run row19941Orientation.signs 34 0x84908430809490626052653263b160b150b1b6719041803184b061b0321061b460b450b4918481b321539243b65254b153b143b142b140b1b671b251b731b03121303210) = box19941_31_gram22_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x84908430809490626052653263b160b150b1b6719041803184b061b0321061b460b450b4918481b321539243b65254b153b143b142b140b1b671b251b731b03121303210 box19941_31_gram22_run0_eq (box19941_31_gram22_run32_eq)

def box19941_31_gram22 : Tree 12 := .close 34 0x84908430809490626052653263b160b150b1b6719041803184b061b0321061b460b450b4918481b321539243b65254b153b143b142b140b1b671b251b731b03121303210
private theorem box19941_31_gram22_checked : box19941_31_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram20_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram22_run (by decide +kernel)

def box19941_31_gram20 : Tree 12 := .split 40 0x42532153605261b02130321060b450b421536052653263b1b67164b061b0213032102153b6526052b671b251534161b02130321054ba50b493842153a5b1b671534184b054baa1b5a5b4a1b443b140b1 1 11 (36028377675535) box19941_31_gram21 box19941_31_gram22
private theorem box19941_31_gram20_checked : box19941_31_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram19_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram20_run box19941_31_gram20_left_eq box19941_31_gram20_right_eq box19941_31_gram21_checked box19941_31_gram22_checked

private theorem box19941_31_gram23_run : box19941_31_gram19_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram19_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram19_right

private def box19941_31_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram19_right 0 0 4 11 (47232924770625) false).map Grid.toRows)
private def box19941_31_gram23_left : Option (Grid 12) := box19941_31_gram23_leftRows.map Grid.ofRows
private theorem box19941_31_gram23_left_eq : splitChild? row19941Orientation.signs box19941_31_gram19_right 0 0 4 11 (47232924770625) false = box19941_31_gram23_left := by decide +kernel

private def box19941_31_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram19_right 0 0 4 11 (47232924770625) true).map Grid.toRows)
private def box19941_31_gram23_right : Option (Grid 12) := box19941_31_gram23_rightRows.map Grid.ofRows
private theorem box19941_31_gram23_right_eq : splitChild? row19941Orientation.signs box19941_31_gram19_right 0 0 4 11 (47232924770625) true = box19941_31_gram23_right := by decide +kernel

private def box19941_31_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram23_left.bind (run row19941Orientation.signs 32 0x934093b89062b940609492439043906293b86094b943924390439062605242b160b1b251903164b093b861b4b9439243b67161b0324093b84253b94350b49384918484b354b143b142b140b184b064b0))).map Grid.toRows)
private def box19941_31_gram24_run0 : Option (Grid 12) := box19941_31_gram24_run0Rows.map Grid.ofRows
private theorem box19941_31_gram24_run0_eq : (box19941_31_gram23_left.bind (run row19941Orientation.signs 32 0x934093b89062b940609492439043906293b86094b943924390439062605242b160b1b251903164b093b861b4b9439243b67161b0324093b84253b94350b49384918484b354b143b142b140b184b064b0)) = box19941_31_gram24_run0 := by decide +kernel

private def box19941_31_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram24_run0.bind (run row19941Orientation.signs 8 0x934093b89062b9406094924390439062))).map Grid.toRows)
private def box19941_31_gram24_run32 : Option (Grid 12) := box19941_31_gram24_run32Rows.map Grid.ofRows
private theorem box19941_31_gram24_run32_eq : (box19941_31_gram24_run0.bind (run row19941Orientation.signs 8 0x934093b89062b9406094924390439062)) = box19941_31_gram24_run32 := by decide +kernel

private theorem box19941_31_gram24_run : box19941_31_gram23_left.bind (run row19941Orientation.signs 40 0x934093b89062b940609492439043906293b86094b943924390439062605242b160b1b251903164b093b861b4b9439243b67161b0324093b84253b94350b49384918484b354b143b142b140b184b064b0) = box19941_31_gram24_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x934093b89062b940609492439043906293b86094b943924390439062605242b160b1b251903164b093b861b4b9439243b67161b0324093b84253b94350b49384918484b354b143b142b140b184b064b0 box19941_31_gram24_run0_eq (box19941_31_gram24_run32_eq)

def box19941_31_gram24 : Tree 12 := .close 40 0x934093b89062b940609492439043906293b86094b943924390439062605242b160b1b251903164b093b861b4b9439243b67161b0324093b84253b94350b49384918484b354b143b142b140b184b064b0
private theorem box19941_31_gram24_checked : box19941_31_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram23_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram24_run (by decide +kernel)

private def box19941_31_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram23_right.bind (run row19941Orientation.signs 11 0x3240605242b1b67150b4938484b3425354b143b184b0))).map Grid.toRows)
private def box19941_31_gram25_run0 : Option (Grid 12) := box19941_31_gram25_run0Rows.map Grid.ofRows
private theorem box19941_31_gram25_run0_eq : (box19941_31_gram23_right.bind (run row19941Orientation.signs 11 0x3240605242b1b67150b4938484b3425354b143b184b0)) = box19941_31_gram25_run0 := by decide +kernel

private theorem box19941_31_gram25_run : box19941_31_gram23_right.bind (run row19941Orientation.signs 11 0x3240605242b1b67150b4938484b3425354b143b184b0) = box19941_31_gram25_run0 :=
  box19941_31_gram25_run0_eq

private def box19941_31_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram25_run0 0 0 1 11 (36028377675535) false).map Grid.toRows)
private def box19941_31_gram25_left : Option (Grid 12) := box19941_31_gram25_leftRows.map Grid.ofRows
private theorem box19941_31_gram25_left_eq : splitChild? row19941Orientation.signs box19941_31_gram25_run0 0 0 1 11 (36028377675535) false = box19941_31_gram25_left := by decide +kernel

private def box19941_31_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram25_run0 0 0 1 11 (36028377675535) true).map Grid.toRows)
private def box19941_31_gram25_right : Option (Grid 12) := box19941_31_gram25_rightRows.map Grid.ofRows
private theorem box19941_31_gram25_right_eq : splitChild? row19941Orientation.signs box19941_31_gram25_run0 0 0 1 11 (36028377675535) true = box19941_31_gram25_right := by decide +kernel

private def box19941_31_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram25_left.bind (run row19941Orientation.signs 22 0x2153536221303210215353626532635132402130321021b5425354b153b143b142b140b1b251b03161b02130))).map Grid.toRows)
private def box19941_31_gram26_run0 : Option (Grid 12) := box19941_31_gram26_run0Rows.map Grid.ofRows
private theorem box19941_31_gram26_run0_eq : (box19941_31_gram25_left.bind (run row19941Orientation.signs 22 0x2153536221303210215353626532635132402130321021b5425354b153b143b142b140b1b251b03161b02130)) = box19941_31_gram26_run0 := by decide +kernel

private theorem box19941_31_gram26_run : box19941_31_gram25_left.bind (run row19941Orientation.signs 22 0x2153536221303210215353626532635132402130321021b5425354b153b143b142b140b1b251b03161b02130) = box19941_31_gram26_run0 :=
  box19941_31_gram26_run0_eq

def box19941_31_gram26 : Tree 12 := .close 22 0x2153536221303210215353626532635132402130321021b5425354b153b143b142b140b1b251b03161b02130
private theorem box19941_31_gram26_checked : box19941_31_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram25_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram26_run (by decide +kernel)

private def box19941_31_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram25_right.bind (run row19941Orientation.signs 32 0x849084308094908490626052653263b160b150b1b6719031803184b061b0324071ba42b5a1b461b460b450b49384918484b381b39243b652605254b143b142b140b1b671b251b731b031502164b061b02130))).map Grid.toRows)
private def box19941_31_gram27_run0 : Option (Grid 12) := box19941_31_gram27_run0Rows.map Grid.ofRows
private theorem box19941_31_gram27_run0_eq : (box19941_31_gram25_right.bind (run row19941Orientation.signs 32 0x849084308094908490626052653263b160b150b1b6719031803184b061b0324071ba42b5a1b461b460b450b49384918484b381b39243b652605254b143b142b140b1b671b251b731b031502164b061b02130)) = box19941_31_gram27_run0 := by decide +kernel

private def box19941_31_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram27_run0.bind (run row19941Orientation.signs 9 0x849084308094908490626052653263b160b1))).map Grid.toRows)
private def box19941_31_gram27_run32 : Option (Grid 12) := box19941_31_gram27_run32Rows.map Grid.ofRows
private theorem box19941_31_gram27_run32_eq : (box19941_31_gram27_run0.bind (run row19941Orientation.signs 9 0x849084308094908490626052653263b160b1)) = box19941_31_gram27_run32 := by decide +kernel

private theorem box19941_31_gram27_run : box19941_31_gram25_right.bind (run row19941Orientation.signs 41 0x849084308094908490626052653263b160b150b1b6719031803184b061b0324071ba42b5a1b461b460b450b49384918484b381b39243b652605254b143b142b140b1b671b251b731b031502164b061b02130) = box19941_31_gram27_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x849084308094908490626052653263b160b150b1b6719031803184b061b0324071ba42b5a1b461b460b450b49384918484b381b39243b652605254b143b142b140b1b671b251b731b031502164b061b02130 box19941_31_gram27_run0_eq (box19941_31_gram27_run32_eq)

def box19941_31_gram27 : Tree 12 := .close 41 0x849084308094908490626052653263b160b150b1b6719031803184b061b0324071ba42b5a1b461b460b450b49384918484b381b39243b652605254b143b142b140b1b671b251b731b031502164b061b02130
private theorem box19941_31_gram27_checked : box19941_31_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram25_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram27_run (by decide +kernel)

def box19941_31_gram25 : Tree 12 := .split 11 0x3240605242b1b67150b4938484b3425354b143b184b0 1 11 (36028377675535) box19941_31_gram26 box19941_31_gram27
private theorem box19941_31_gram25_checked : box19941_31_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram23_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram25_run box19941_31_gram25_left_eq box19941_31_gram25_right_eq box19941_31_gram26_checked box19941_31_gram27_checked

def box19941_31_gram23 : Tree 12 := .split 0 0x0 4 11 (47232924770625) box19941_31_gram24 box19941_31_gram25
private theorem box19941_31_gram23_checked : box19941_31_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram19_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram23_run box19941_31_gram23_left_eq box19941_31_gram23_right_eq box19941_31_gram24_checked box19941_31_gram25_checked

def box19941_31_gram19 : Tree 12 := .split 5 0x803181b340b1b731b031 4 11 (41630651223080) box19941_31_gram20 box19941_31_gram23
private theorem box19941_31_gram19_checked : box19941_31_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram18_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram19_run box19941_31_gram19_left_eq box19941_31_gram19_right_eq box19941_31_gram20_checked box19941_31_gram23_checked

private def box19941_31_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram18_right.bind (run row19941Orientation.signs 5 0x6571803161b081b3b031))).map Grid.toRows)
private def box19941_31_gram28_run0 : Option (Grid 12) := box19941_31_gram28_run0Rows.map Grid.ofRows
private theorem box19941_31_gram28_run0_eq : (box19941_31_gram18_right.bind (run row19941Orientation.signs 5 0x6571803161b081b3b031)) = box19941_31_gram28_run0 := by decide +kernel

private theorem box19941_31_gram28_run : box19941_31_gram18_right.bind (run row19941Orientation.signs 5 0x6571803161b081b3b031) = box19941_31_gram28_run0 :=
  box19941_31_gram28_run0_eq

private def box19941_31_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram28_run0 0 0 4 11 (41630651223080) false).map Grid.toRows)
private def box19941_31_gram28_left : Option (Grid 12) := box19941_31_gram28_leftRows.map Grid.ofRows
private theorem box19941_31_gram28_left_eq : splitChild? row19941Orientation.signs box19941_31_gram28_run0 0 0 4 11 (41630651223080) false = box19941_31_gram28_left := by decide +kernel

private def box19941_31_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram28_run0 0 0 4 11 (41630651223080) true).map Grid.toRows)
private def box19941_31_gram28_right : Option (Grid 12) := box19941_31_gram28_rightRows.map Grid.ofRows
private theorem box19941_31_gram28_right_eq : splitChild? row19941Orientation.signs box19941_31_gram28_run0 0 0 4 11 (41630651223080) true = box19941_31_gram28_right := by decide +kernel

private def box19941_31_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram28_left.bind (run row19941Orientation.signs 32 0x81308094906260949243904390626052653260329031503164b06320321093b82153b94392436052534154baa5b450b49384918484b3425354b143b142b140b1))).map Grid.toRows)
private def box19941_31_gram29_run0 : Option (Grid 12) := box19941_31_gram29_run0Rows.map Grid.ofRows
private theorem box19941_31_gram29_run0_eq : (box19941_31_gram28_left.bind (run row19941Orientation.signs 32 0x81308094906260949243904390626052653260329031503164b06320321093b82153b94392436052534154baa5b450b49384918484b3425354b143b142b140b1)) = box19941_31_gram29_run0 := by decide +kernel

private theorem box19941_31_gram29_run : box19941_31_gram28_left.bind (run row19941Orientation.signs 32 0x81308094906260949243904390626052653260329031503164b06320321093b82153b94392436052534154baa5b450b49384918484b3425354b143b142b140b1) = box19941_31_gram29_run0 :=
  box19941_31_gram29_run0_eq

def box19941_31_gram29 : Tree 12 := .close 32 0x81308094906260949243904390626052653260329031503164b06320321093b82153b94392436052534154baa5b450b49384918484b3425354b143b142b140b1
private theorem box19941_31_gram29_checked : box19941_31_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram28_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram29_run (by decide +kernel)

private def box19941_31_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram28_right.bind (run row19941Orientation.signs 32 0xb4838490439093b89062b940609492439043906242b164b0213093b86094908490834253b9439243906264b093b8b94392436032b67161b0324093b8b943b65242b1b671b25161b093b84253b943605250b4938484b354b143b1))).map Grid.toRows)
private def box19941_31_gram30_run0 : Option (Grid 12) := box19941_31_gram30_run0Rows.map Grid.ofRows
private theorem box19941_31_gram30_run0_eq : (box19941_31_gram28_right.bind (run row19941Orientation.signs 32 0xb4838490439093b89062b940609492439043906242b164b0213093b86094908490834253b9439243906264b093b8b94392436032b67161b0324093b8b943b65242b1b671b25161b093b84253b943605250b4938484b354b143b1)) = box19941_31_gram30_run0 := by decide +kernel

private def box19941_31_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram30_run0.bind (run row19941Orientation.signs 13 0xb4838490439093b89062b940609492439043906242b164b02130))).map Grid.toRows)
private def box19941_31_gram30_run32 : Option (Grid 12) := box19941_31_gram30_run32Rows.map Grid.ofRows
private theorem box19941_31_gram30_run32_eq : (box19941_31_gram30_run0.bind (run row19941Orientation.signs 13 0xb4838490439093b89062b940609492439043906242b164b02130)) = box19941_31_gram30_run32 := by decide +kernel

private theorem box19941_31_gram30_run : box19941_31_gram28_right.bind (run row19941Orientation.signs 45 0xb4838490439093b89062b940609492439043906242b164b0213093b86094908490834253b9439243906264b093b8b94392436032b67161b0324093b8b943b65242b1b671b25161b093b84253b943605250b4938484b354b143b1) = box19941_31_gram30_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0xb4838490439093b89062b940609492439043906242b164b0213093b86094908490834253b9439243906264b093b8b94392436032b67161b0324093b8b943b65242b1b671b25161b093b84253b943605250b4938484b354b143b1 box19941_31_gram30_run0_eq (box19941_31_gram30_run32_eq)

def box19941_31_gram30 : Tree 12 := .close 45 0xb4838490439093b89062b940609492439043906242b164b0213093b86094908490834253b9439243906264b093b8b94392436032b67161b0324093b8b943b65242b1b671b25161b093b84253b943605250b4938484b354b143b1
private theorem box19941_31_gram30_checked : box19941_31_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram28_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram30_run (by decide +kernel)

def box19941_31_gram28 : Tree 12 := .split 5 0x6571803161b081b3b031 4 11 (41630651223080) box19941_31_gram29 box19941_31_gram30
private theorem box19941_31_gram28_checked : box19941_31_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram18_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram28_run box19941_31_gram28_left_eq box19941_31_gram28_right_eq box19941_31_gram29_checked box19941_31_gram30_checked

def box19941_31_gram18 : Tree 12 := .split 9 0x81b0431042b5b65254b140b1b671b731b031 3 11 (-131267027983806) box19941_31_gram19 box19941_31_gram28
private theorem box19941_31_gram18_checked : box19941_31_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram17_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram18_run box19941_31_gram18_left_eq box19941_31_gram18_right_eq box19941_31_gram19_checked box19941_31_gram28_checked

private def box19941_31_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram17_right.bind (run row19941Orientation.signs 5 0x4351b65254b1b051b731))).map Grid.toRows)
private def box19941_31_gram31_run0 : Option (Grid 12) := box19941_31_gram31_run0Rows.map Grid.ofRows
private theorem box19941_31_gram31_run0_eq : (box19941_31_gram17_right.bind (run row19941Orientation.signs 5 0x4351b65254b1b051b731)) = box19941_31_gram31_run0 := by decide +kernel

private theorem box19941_31_gram31_run : box19941_31_gram17_right.bind (run row19941Orientation.signs 5 0x4351b65254b1b051b731) = box19941_31_gram31_run0 :=
  box19941_31_gram31_run0_eq

private def box19941_31_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram31_run0 0 0 3 11 (-131267027983806) false).map Grid.toRows)
private def box19941_31_gram31_left : Option (Grid 12) := box19941_31_gram31_leftRows.map Grid.ofRows
private theorem box19941_31_gram31_left_eq : splitChild? row19941Orientation.signs box19941_31_gram31_run0 0 0 3 11 (-131267027983806) false = box19941_31_gram31_left := by decide +kernel

private def box19941_31_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram31_run0 0 0 3 11 (-131267027983806) true).map Grid.toRows)
private def box19941_31_gram31_right : Option (Grid 12) := box19941_31_gram31_rightRows.map Grid.ofRows
private theorem box19941_31_gram31_right_eq : splitChild? row19941Orientation.signs box19941_31_gram31_run0 0 0 3 11 (-131267027983806) true = box19941_31_gram31_right := by decide +kernel

private def box19941_31_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram31_left.bind (run row19941Orientation.signs 15 0x431040b1b031b07370b1b07365b27081b6717183817387b381b3b731b031))).map Grid.toRows)
private def box19941_31_gram32_run0 : Option (Grid 12) := box19941_31_gram32_run0Rows.map Grid.ofRows
private theorem box19941_31_gram32_run0_eq : (box19941_31_gram31_left.bind (run row19941Orientation.signs 15 0x431040b1b031b07370b1b07365b27081b6717183817387b381b3b731b031)) = box19941_31_gram32_run0 := by decide +kernel

private theorem box19941_31_gram32_run : box19941_31_gram31_left.bind (run row19941Orientation.signs 15 0x431040b1b031b07370b1b07365b27081b6717183817387b381b3b731b031) = box19941_31_gram32_run0 :=
  box19941_31_gram32_run0_eq

private def box19941_31_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram32_run0 0 0 4 11 (41630651223080) false).map Grid.toRows)
private def box19941_31_gram32_left : Option (Grid 12) := box19941_31_gram32_leftRows.map Grid.ofRows
private theorem box19941_31_gram32_left_eq : splitChild? row19941Orientation.signs box19941_31_gram32_run0 0 0 4 11 (41630651223080) false = box19941_31_gram32_left := by decide +kernel

private def box19941_31_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram32_run0 0 0 4 11 (41630651223080) true).map Grid.toRows)
private def box19941_31_gram32_right : Option (Grid 12) := box19941_31_gram32_rightRows.map Grid.ofRows
private theorem box19941_31_gram32_right_eq : splitChild? row19941Orientation.signs box19941_31_gram32_run0 0 0 4 11 (41630651223080) true = box19941_31_gram32_right := by decide +kernel

private def box19941_31_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram32_left.bind (run row19941Orientation.signs 9 0x61b0b67161b0605284b074ba50b454b140b1))).map Grid.toRows)
private def box19941_31_gram33_run0 : Option (Grid 12) := box19941_31_gram33_run0Rows.map Grid.ofRows
private theorem box19941_31_gram33_run0_eq : (box19941_31_gram32_left.bind (run row19941Orientation.signs 9 0x61b0b67161b0605284b074ba50b454b140b1)) = box19941_31_gram33_run0 := by decide +kernel

private theorem box19941_31_gram33_run : box19941_31_gram32_left.bind (run row19941Orientation.signs 9 0x61b0b67161b0605284b074ba50b454b140b1) = box19941_31_gram33_run0 :=
  box19941_31_gram33_run0_eq

private def box19941_31_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram33_run0 0 0 1 11 (47232924770625) false).map Grid.toRows)
private def box19941_31_gram33_left : Option (Grid 12) := box19941_31_gram33_leftRows.map Grid.ofRows
private theorem box19941_31_gram33_left_eq : splitChild? row19941Orientation.signs box19941_31_gram33_run0 0 0 1 11 (47232924770625) false = box19941_31_gram33_left := by decide +kernel

private def box19941_31_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram33_run0 0 0 1 11 (47232924770625) true).map Grid.toRows)
private def box19941_31_gram33_right : Option (Grid 12) := box19941_31_gram33_rightRows.map Grid.ofRows
private theorem box19941_31_gram33_right_eq : splitChild? row19941Orientation.signs box19941_31_gram33_run0 0 0 1 11 (47232924770625) true = box19941_31_gram33_right := by decide +kernel

private def box19941_31_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram33_left.bind (run row19941Orientation.signs 22 0xb68363b161b0b680b6408694b652605265326351b25184b064b061b06052653263b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_31_gram34_run0 : Option (Grid 12) := box19941_31_gram34_run0Rows.map Grid.ofRows
private theorem box19941_31_gram34_run0_eq : (box19941_31_gram33_left.bind (run row19941Orientation.signs 22 0xb68363b161b0b680b6408694b652605265326351b25184b064b061b06052653263b150b140b1b671b731b031)) = box19941_31_gram34_run0 := by decide +kernel

private theorem box19941_31_gram34_run : box19941_31_gram33_left.bind (run row19941Orientation.signs 22 0xb68363b161b0b680b6408694b652605265326351b25184b064b061b06052653263b150b140b1b671b731b031) = box19941_31_gram34_run0 :=
  box19941_31_gram34_run0_eq

def box19941_31_gram34 : Tree 12 := .close 22 0xb68363b161b0b680b6408694b652605265326351b25184b064b061b06052653263b150b140b1b671b731b031
private theorem box19941_31_gram34_checked : box19941_31_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram33_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram34_run (by decide +kernel)

private def box19941_31_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram33_right.bind (run row19941Orientation.signs 32 0x8094906260526532923163502130321093b821b5b26560b450626532635161b0b680b94021303210907660b48694918490849764215360526532b67163515341904184b064b081b061b0743021303210918484b381b32153b6526052653254b163b153b143b170b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_31_gram35_run0 : Option (Grid 12) := box19941_31_gram35_run0Rows.map Grid.ofRows
private theorem box19941_31_gram35_run0_eq : (box19941_31_gram33_right.bind (run row19941Orientation.signs 32 0x8094906260526532923163502130321093b821b5b26560b450626532635161b0b680b94021303210907660b48694918490849764215360526532b67163515341904184b064b081b061b0743021303210918484b381b32153b6526052653254b163b153b143b170b150b140b1b671b251b731b031)) = box19941_31_gram35_run0 := by decide +kernel

private def box19941_31_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram35_run0.bind (run row19941Orientation.signs 26 0x8094906260526532923163502130321093b821b5b26560b450626532635161b0b680b94021303210907660b48694918490849764))).map Grid.toRows)
private def box19941_31_gram35_run32 : Option (Grid 12) := box19941_31_gram35_run32Rows.map Grid.ofRows
private theorem box19941_31_gram35_run32_eq : (box19941_31_gram35_run0.bind (run row19941Orientation.signs 26 0x8094906260526532923163502130321093b821b5b26560b450626532635161b0b680b94021303210907660b48694918490849764)) = box19941_31_gram35_run32 := by decide +kernel

private theorem box19941_31_gram35_run : box19941_31_gram33_right.bind (run row19941Orientation.signs 58 0x8094906260526532923163502130321093b821b5b26560b450626532635161b0b680b94021303210907660b48694918490849764215360526532b67163515341904184b064b081b061b0743021303210918484b381b32153b6526052653254b163b153b143b170b150b140b1b671b251b731b031) = box19941_31_gram35_run32 :=
  run_from_eq row19941Orientation.signs 32 26 0x8094906260526532923163502130321093b821b5b26560b450626532635161b0b680b94021303210907660b48694918490849764215360526532b67163515341904184b064b081b061b0743021303210918484b381b32153b6526052653254b163b153b143b170b150b140b1b671b251b731b031 box19941_31_gram35_run0_eq (box19941_31_gram35_run32_eq)

def box19941_31_gram35 : Tree 12 := .close 58 0x8094906260526532923163502130321093b821b5b26560b450626532635161b0b680b94021303210907660b48694918490849764215360526532b67163515341904184b064b081b061b0743021303210918484b381b32153b6526052653254b163b153b143b170b150b140b1b671b251b731b031
private theorem box19941_31_gram35_checked : box19941_31_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram33_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram35_run (by decide +kernel)

def box19941_31_gram33 : Tree 12 := .split 9 0x61b0b67161b0605284b074ba50b454b140b1 1 11 (47232924770625) box19941_31_gram34 box19941_31_gram35
private theorem box19941_31_gram33_checked : box19941_31_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram32_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram33_run box19941_31_gram33_left_eq box19941_31_gram33_right_eq box19941_31_gram34_checked box19941_31_gram35_checked

private def box19941_31_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram32_right.bind (run row19941Orientation.signs 9 0x21536052534184b061b050b443b1b67161b0))).map Grid.toRows)
private def box19941_31_gram36_run0 : Option (Grid 12) := box19941_31_gram36_run0Rows.map Grid.ofRows
private theorem box19941_31_gram36_run0_eq : (box19941_31_gram32_right.bind (run row19941Orientation.signs 9 0x21536052534184b061b050b443b1b67161b0)) = box19941_31_gram36_run0 := by decide +kernel

private theorem box19941_31_gram36_run : box19941_31_gram32_right.bind (run row19941Orientation.signs 9 0x21536052534184b061b050b443b1b67161b0) = box19941_31_gram36_run0 :=
  box19941_31_gram36_run0_eq

private def box19941_31_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram36_run0 0 0 1 11 (47232924770625) false).map Grid.toRows)
private def box19941_31_gram36_left : Option (Grid 12) := box19941_31_gram36_leftRows.map Grid.ofRows
private theorem box19941_31_gram36_left_eq : splitChild? row19941Orientation.signs box19941_31_gram36_run0 0 0 1 11 (47232924770625) false = box19941_31_gram36_left := by decide +kernel

private def box19941_31_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram36_run0 0 0 1 11 (47232924770625) true).map Grid.toRows)
private def box19941_31_gram36_right : Option (Grid 12) := box19941_31_gram36_rightRows.map Grid.ofRows
private theorem box19941_31_gram36_right_eq : splitChild? row19941Orientation.signs box19941_31_gram36_run0 0 0 1 11 (47232924770625) true = box19941_31_gram36_right := by decide +kernel

private def box19941_31_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram36_left.bind (run row19941Orientation.signs 32 0x9086869480946094908486b3b68390626052653263b160b1803184b064b061b0b680b640321061b460b4869481b3215392438043b65260526532b6716351904184b064b081b061b0321042b560b49384918484b321536052653254b163b153b143b150b140b1b671b251b731b03161b021303210))).map Grid.toRows)
private def box19941_31_gram37_run0 : Option (Grid 12) := box19941_31_gram37_run0Rows.map Grid.ofRows
private theorem box19941_31_gram37_run0_eq : (box19941_31_gram36_left.bind (run row19941Orientation.signs 32 0x9086869480946094908486b3b68390626052653263b160b1803184b064b061b0b680b640321061b460b4869481b3215392438043b65260526532b6716351904184b064b081b061b0321042b560b49384918484b321536052653254b163b153b143b150b140b1b671b251b731b03161b021303210)) = box19941_31_gram37_run0 := by decide +kernel

private def box19941_31_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram37_run0.bind (run row19941Orientation.signs 26 0x9086869480946094908486b3b68390626052653263b160b1803184b064b061b0b680b640321061b460b4869481b3215392438043))).map Grid.toRows)
private def box19941_31_gram37_run32 : Option (Grid 12) := box19941_31_gram37_run32Rows.map Grid.ofRows
private theorem box19941_31_gram37_run32_eq : (box19941_31_gram37_run0.bind (run row19941Orientation.signs 26 0x9086869480946094908486b3b68390626052653263b160b1803184b064b061b0b680b640321061b460b4869481b3215392438043)) = box19941_31_gram37_run32 := by decide +kernel

private theorem box19941_31_gram37_run : box19941_31_gram36_left.bind (run row19941Orientation.signs 58 0x9086869480946094908486b3b68390626052653263b160b1803184b064b061b0b680b640321061b460b4869481b3215392438043b65260526532b6716351904184b064b081b061b0321042b560b49384918484b321536052653254b163b153b143b150b140b1b671b251b731b03161b021303210) = box19941_31_gram37_run32 :=
  run_from_eq row19941Orientation.signs 32 26 0x9086869480946094908486b3b68390626052653263b160b1803184b064b061b0b680b640321061b460b4869481b3215392438043b65260526532b6716351904184b064b081b061b0321042b560b49384918484b321536052653254b163b153b143b150b140b1b671b251b731b03161b021303210 box19941_31_gram37_run0_eq (box19941_31_gram37_run32_eq)

def box19941_31_gram37 : Tree 12 := .close 58 0x9086869480946094908486b3b68390626052653263b160b1803184b064b061b0b680b640321061b460b4869481b3215392438043b65260526532b6716351904184b064b081b061b0321042b560b49384918484b321536052653254b163b153b143b150b140b1b671b251b731b03161b021303210
private theorem box19941_31_gram37_checked : box19941_31_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram36_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram37_run (by decide +kernel)

private def box19941_31_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram36_right.bind (run row19941Orientation.signs 32 0xb84181b084908130809490626052653260b1635161b0b68061b486949243b652b251904164b0b6802130321042b5b2658694938491842153b65260526532b6716351b251534184b064b061b02130321081b321536052653254b163b153b143b150b140b1b671b731b03121303210))).map Grid.toRows)
private def box19941_31_gram38_run0 : Option (Grid 12) := box19941_31_gram38_run0Rows.map Grid.ofRows
private theorem box19941_31_gram38_run0_eq : (box19941_31_gram36_right.bind (run row19941Orientation.signs 32 0xb84181b084908130809490626052653260b1635161b0b68061b486949243b652b251904164b0b6802130321042b5b2658694938491842153b65260526532b6716351b251534184b064b061b02130321081b321536052653254b163b153b143b150b140b1b671b731b03121303210)) = box19941_31_gram38_run0 := by decide +kernel

private def box19941_31_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram38_run0.bind (run row19941Orientation.signs 23 0xb84181b084908130809490626052653260b1635161b0b68061b486949243b652b251904164b0b6802130321042b5))).map Grid.toRows)
private def box19941_31_gram38_run32 : Option (Grid 12) := box19941_31_gram38_run32Rows.map Grid.ofRows
private theorem box19941_31_gram38_run32_eq : (box19941_31_gram38_run0.bind (run row19941Orientation.signs 23 0xb84181b084908130809490626052653260b1635161b0b68061b486949243b652b251904164b0b6802130321042b5)) = box19941_31_gram38_run32 := by decide +kernel

private theorem box19941_31_gram38_run : box19941_31_gram36_right.bind (run row19941Orientation.signs 55 0xb84181b084908130809490626052653260b1635161b0b68061b486949243b652b251904164b0b6802130321042b5b2658694938491842153b65260526532b6716351b251534184b064b061b02130321081b321536052653254b163b153b143b150b140b1b671b731b03121303210) = box19941_31_gram38_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0xb84181b084908130809490626052653260b1635161b0b68061b486949243b652b251904164b0b6802130321042b5b2658694938491842153b65260526532b6716351b251534184b064b061b02130321081b321536052653254b163b153b143b150b140b1b671b731b03121303210 box19941_31_gram38_run0_eq (box19941_31_gram38_run32_eq)

def box19941_31_gram38 : Tree 12 := .close 55 0xb84181b084908130809490626052653260b1635161b0b68061b486949243b652b251904164b0b6802130321042b5b2658694938491842153b65260526532b6716351b251534184b064b061b02130321081b321536052653254b163b153b143b150b140b1b671b731b03121303210
private theorem box19941_31_gram38_checked : box19941_31_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram36_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram38_run (by decide +kernel)

def box19941_31_gram36 : Tree 12 := .split 9 0x21536052534184b061b050b443b1b67161b0 1 11 (47232924770625) box19941_31_gram37 box19941_31_gram38
private theorem box19941_31_gram36_checked : box19941_31_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram32_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram36_run box19941_31_gram36_left_eq box19941_31_gram36_right_eq box19941_31_gram37_checked box19941_31_gram38_checked

def box19941_31_gram32 : Tree 12 := .split 15 0x431040b1b031b07370b1b07365b27081b6717183817387b381b3b731b031 4 11 (41630651223080) box19941_31_gram33 box19941_31_gram36
private theorem box19941_31_gram32_checked : box19941_31_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram31_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram32_run box19941_31_gram32_left_eq box19941_31_gram32_right_eq box19941_31_gram33_checked box19941_31_gram36_checked

private def box19941_31_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram31_right.bind (run row19941Orientation.signs 32 0x61b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b6802130321061b4869421536052653264b160b1b651635161b0b6802130321061b486942153b6526052653260b16351b25164b061b0b6802130321061b48694b6526052653260b16351b25164b061b0b68021303210869461532153b6526052653260b1b6716351b25164b061b021303210615321536052653260b1b671635161b02130321061532153b65260526532b6716351b25184b061b021303210215360526532b671635153416531803161b084b381b3605243b150b1b67181b0431050b440b1b031))).map Grid.toRows)
private def box19941_31_gram39_run0 : Option (Grid 12) := box19941_31_gram39_run0Rows.map Grid.ofRows
private theorem box19941_31_gram39_run0_eq : (box19941_31_gram31_right.bind (run row19941Orientation.signs 32 0x61b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b6802130321061b4869421536052653264b160b1b651635161b0b6802130321061b486942153b6526052653260b16351b25164b061b0b6802130321061b48694b6526052653260b16351b25164b061b0b68021303210869461532153b6526052653260b1b6716351b25164b061b021303210615321536052653260b1b671635161b02130321061532153b65260526532b6716351b25184b061b021303210215360526532b671635153416531803161b084b381b3605243b150b1b67181b0431050b440b1b031)) = box19941_31_gram39_run0 := by decide +kernel

private def box19941_31_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram39_run0.bind (run row19941Orientation.signs 32 0x61b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b6802130321061b4869421536052653264b160b1b651635161b0b6802130321061b486942153b6526052653260b16351b25164b061b0b6802130321061b48694b6526052653260b16351b25164b061b0b68021303210869461532153b6526052653260b1b6716351b25164b061b021303210615321536052653260b1b671635161b021303210))).map Grid.toRows)
private def box19941_31_gram39_run32 : Option (Grid 12) := box19941_31_gram39_run32Rows.map Grid.ofRows
private theorem box19941_31_gram39_run32_eq : (box19941_31_gram39_run0.bind (run row19941Orientation.signs 32 0x61b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b6802130321061b4869421536052653264b160b1b651635161b0b6802130321061b486942153b6526052653260b16351b25164b061b0b6802130321061b48694b6526052653260b16351b25164b061b0b68021303210869461532153b6526052653260b1b6716351b25164b061b021303210615321536052653260b1b671635161b021303210)) = box19941_31_gram39_run32 := by decide +kernel

private def box19941_31_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram39_run32.bind (run row19941Orientation.signs 32 0x61b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b6802130321061b4869421536052653264b160b1b651635161b0b6802130321061b486942153b6526052653260b16351b25164b061b0b6802130321061b48694b65260526532))).map Grid.toRows)
private def box19941_31_gram39_run64 : Option (Grid 12) := box19941_31_gram39_run64Rows.map Grid.ofRows
private theorem box19941_31_gram39_run64_eq : (box19941_31_gram39_run32.bind (run row19941Orientation.signs 32 0x61b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b6802130321061b4869421536052653264b160b1b651635161b0b6802130321061b486942153b6526052653260b16351b25164b061b0b6802130321061b48694b65260526532)) = box19941_31_gram39_run64 := by decide +kernel

private def box19941_31_gram39_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram39_run64.bind (run row19941Orientation.signs 32 0x61b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b68021303210))).map Grid.toRows)
private def box19941_31_gram39_run96 : Option (Grid 12) := box19941_31_gram39_run96Rows.map Grid.ofRows
private theorem box19941_31_gram39_run96_eq : (box19941_31_gram39_run64.bind (run row19941Orientation.signs 32 0x61b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b68021303210)) = box19941_31_gram39_run96 := by decide +kernel

private def box19941_31_gram39_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram39_run96.bind (run row19941Orientation.signs 5 0x61b48694215360526532))).map Grid.toRows)
private def box19941_31_gram39_run128 : Option (Grid 12) := box19941_31_gram39_run128Rows.map Grid.ofRows
private theorem box19941_31_gram39_run128_eq : (box19941_31_gram39_run96.bind (run row19941Orientation.signs 5 0x61b48694215360526532)) = box19941_31_gram39_run128 := by decide +kernel

private theorem box19941_31_gram39_run : box19941_31_gram31_right.bind (run row19941Orientation.signs 133 0x61b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b6802130321061b4869421536052653264b160b1b651635161b0b6802130321061b486942153b6526052653260b16351b25164b061b0b6802130321061b48694b6526052653260b16351b25164b061b0b68021303210869461532153b6526052653260b1b6716351b25164b061b021303210615321536052653260b1b671635161b02130321061532153b65260526532b6716351b25184b061b021303210215360526532b671635153416531803161b084b381b3605243b150b1b67181b0431050b440b1b031) = box19941_31_gram39_run128 :=
  run_from_eq row19941Orientation.signs 32 101 0x61b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b6802130321061b4869421536052653264b160b1b651635161b0b6802130321061b486942153b6526052653260b16351b25164b061b0b6802130321061b48694b6526052653260b16351b25164b061b0b68021303210869461532153b6526052653260b1b6716351b25164b061b021303210615321536052653260b1b671635161b02130321061532153b65260526532b6716351b25184b061b021303210215360526532b671635153416531803161b084b381b3605243b150b1b67181b0431050b440b1b031 box19941_31_gram39_run0_eq (run_from_eq row19941Orientation.signs 32 69 0x61b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b6802130321061b4869421536052653264b160b1b651635161b0b6802130321061b486942153b6526052653260b16351b25164b061b0b6802130321061b48694b6526052653260b16351b25164b061b0b68021303210869461532153b6526052653260b1b6716351b25164b061b021303210615321536052653260b1b671635161b021303210 box19941_31_gram39_run32_eq (run_from_eq row19941Orientation.signs 32 37 0x61b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b6802130321061b4869421536052653264b160b1b651635161b0b6802130321061b486942153b6526052653260b16351b25164b061b0b6802130321061b48694b65260526532 box19941_31_gram39_run64_eq (run_from_eq row19941Orientation.signs 32 5 0x61b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b68021303210 box19941_31_gram39_run96_eq (box19941_31_gram39_run128_eq))))

private def box19941_31_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram39_run128 0 0 4 11 (41630651223080) false).map Grid.toRows)
private def box19941_31_gram39_left : Option (Grid 12) := box19941_31_gram39_leftRows.map Grid.ofRows
private theorem box19941_31_gram39_left_eq : splitChild? row19941Orientation.signs box19941_31_gram39_run128 0 0 4 11 (41630651223080) false = box19941_31_gram39_left := by decide +kernel

private def box19941_31_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram39_run128 0 0 4 11 (41630651223080) true).map Grid.toRows)
private def box19941_31_gram39_right : Option (Grid 12) := box19941_31_gram39_rightRows.map Grid.ofRows
private theorem box19941_31_gram39_right_eq : splitChild? row19941Orientation.signs box19941_31_gram39_run128 0 0 4 11 (41630651223080) true = box19941_31_gram39_right := by decide +kernel

private def box19941_31_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram39_left.bind (run row19941Orientation.signs 17 0xb680b6408694b054506264b160b140b1b65161b0b68061b4869484b364b154b143b1))).map Grid.toRows)
private def box19941_31_gram40_run0 : Option (Grid 12) := box19941_31_gram40_run0Rows.map Grid.ofRows
private theorem box19941_31_gram40_run0_eq : (box19941_31_gram39_left.bind (run row19941Orientation.signs 17 0xb680b6408694b054506264b160b140b1b65161b0b68061b4869484b364b154b143b1)) = box19941_31_gram40_run0 := by decide +kernel

private theorem box19941_31_gram40_run : box19941_31_gram39_left.bind (run row19941Orientation.signs 17 0xb680b6408694b054506264b160b140b1b65161b0b68061b4869484b364b154b143b1) = box19941_31_gram40_run0 :=
  box19941_31_gram40_run0_eq

def box19941_31_gram40 : Tree 12 := .close 17 0xb680b6408694b054506264b160b140b1b65161b0b68061b4869484b364b154b143b1
private theorem box19941_31_gram40_checked : box19941_31_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram39_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram40_run (by decide +kernel)

private def box19941_31_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram39_right.bind (run row19941Orientation.signs 32 0x6530531050626052653260b150b1b651b051b6806350321061b48694215350626052653264b160b150b1b6516351b051534161b0b6802130321061b4869484b350626052653264b143b160b1b651635184b061b0b68021303210))).map Grid.toRows)
private def box19941_31_gram41_run0 : Option (Grid 12) := box19941_31_gram41_run0Rows.map Grid.ofRows
private theorem box19941_31_gram41_run0_eq : (box19941_31_gram39_right.bind (run row19941Orientation.signs 32 0x6530531050626052653260b150b1b651b051b6806350321061b48694215350626052653264b160b150b1b6516351b051534161b0b6802130321061b4869484b350626052653264b143b160b1b651635184b061b0b68021303210)) = box19941_31_gram41_run0 := by decide +kernel

private def box19941_31_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram41_run0.bind (run row19941Orientation.signs 13 0x6530531050626052653260b150b1b651b051b6806350321061b4))).map Grid.toRows)
private def box19941_31_gram41_run32 : Option (Grid 12) := box19941_31_gram41_run32Rows.map Grid.ofRows
private theorem box19941_31_gram41_run32_eq : (box19941_31_gram41_run0.bind (run row19941Orientation.signs 13 0x6530531050626052653260b150b1b651b051b6806350321061b4)) = box19941_31_gram41_run32 := by decide +kernel

private theorem box19941_31_gram41_run : box19941_31_gram39_right.bind (run row19941Orientation.signs 45 0x6530531050626052653260b150b1b651b051b6806350321061b48694215350626052653264b160b150b1b6516351b051534161b0b6802130321061b4869484b350626052653264b143b160b1b651635184b061b0b68021303210) = box19941_31_gram41_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x6530531050626052653260b150b1b651b051b6806350321061b48694215350626052653264b160b150b1b6516351b051534161b0b6802130321061b4869484b350626052653264b143b160b1b651635184b061b0b68021303210 box19941_31_gram41_run0_eq (box19941_31_gram41_run32_eq)

def box19941_31_gram41 : Tree 12 := .close 45 0x6530531050626052653260b150b1b651b051b6806350321061b48694215350626052653264b160b150b1b6516351b051534161b0b6802130321061b4869484b350626052653264b143b160b1b651635184b061b0b68021303210
private theorem box19941_31_gram41_checked : box19941_31_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram39_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram41_run (by decide +kernel)

def box19941_31_gram39 : Tree 12 := .split 133 0x61b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b680321061b4869421536052653264b160b1b651635161b0b6802130321061b4869421536052653264b160b1b651635161b0b6802130321061b486942153b6526052653260b16351b25164b061b0b6802130321061b48694b6526052653260b16351b25164b061b0b68021303210869461532153b6526052653260b1b6716351b25164b061b021303210615321536052653260b1b671635161b02130321061532153b65260526532b6716351b25184b061b021303210215360526532b671635153416531803161b084b381b3605243b150b1b67181b0431050b440b1b031 4 11 (41630651223080) box19941_31_gram40 box19941_31_gram41
private theorem box19941_31_gram39_checked : box19941_31_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram31_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram39_run box19941_31_gram39_left_eq box19941_31_gram39_right_eq box19941_31_gram40_checked box19941_31_gram41_checked

def box19941_31_gram31 : Tree 12 := .split 5 0x4351b65254b1b051b731 3 11 (-131267027983806) box19941_31_gram32 box19941_31_gram39
private theorem box19941_31_gram31_checked : box19941_31_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram17_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram31_run box19941_31_gram31_left_eq box19941_31_gram31_right_eq box19941_31_gram32_checked box19941_31_gram39_checked

def box19941_31_gram17 : Tree 12 := .split 0 0x0 1 11 (41630651223080) box19941_31_gram18 box19941_31_gram31
theorem box19941_31_gram17_checked : box19941_31_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram16_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram17_run box19941_31_gram17_left_eq box19941_31_gram17_right_eq box19941_31_gram18_checked box19941_31_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
