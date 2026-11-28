module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box06.Bounds

/-! # Gram checks for row 19941 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_6_gram17_run : box19941_6_gram16_left.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram16_left :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram16_left

private def box19941_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram16_left 0 0 1 11 (40359845613659) false).map Grid.toRows)
private def box19941_6_gram17_left : Option (Grid 12) := box19941_6_gram17_leftRows.map Grid.ofRows
private theorem box19941_6_gram17_left_eq : splitChild? row19941Orientation.signs box19941_6_gram16_left 0 0 1 11 (40359845613659) false = box19941_6_gram17_left := by decide +kernel

private def box19941_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram16_left 0 0 1 11 (40359845613659) true).map Grid.toRows)
private def box19941_6_gram17_right : Option (Grid 12) := box19941_6_gram17_rightRows.map Grid.ofRows
private theorem box19941_6_gram17_right_eq : splitChild? row19941Orientation.signs box19941_6_gram16_left 0 0 1 11 (40359845613659) true = box19941_6_gram17_right := by decide +kernel

private def box19941_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram17_left.bind (run row19941Orientation.signs 3 0xb652b052b251))).map Grid.toRows)
private def box19941_6_gram18_run0 : Option (Grid 12) := box19941_6_gram18_run0Rows.map Grid.ofRows
private theorem box19941_6_gram18_run0_eq : (box19941_6_gram17_left.bind (run row19941Orientation.signs 3 0xb652b052b251)) = box19941_6_gram18_run0 := by decide +kernel

private theorem box19941_6_gram18_run : box19941_6_gram17_left.bind (run row19941Orientation.signs 3 0xb652b052b251) = box19941_6_gram18_run0 :=
  box19941_6_gram18_run0_eq

private def box19941_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram18_run0 0 0 3 11 (-134486167441727) false).map Grid.toRows)
private def box19941_6_gram18_left : Option (Grid 12) := box19941_6_gram18_leftRows.map Grid.ofRows
private theorem box19941_6_gram18_left_eq : splitChild? row19941Orientation.signs box19941_6_gram18_run0 0 0 3 11 (-134486167441727) false = box19941_6_gram18_left := by decide +kernel

private def box19941_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram18_run0 0 0 3 11 (-134486167441727) true).map Grid.toRows)
private def box19941_6_gram18_right : Option (Grid 12) := box19941_6_gram18_rightRows.map Grid.ofRows
private theorem box19941_6_gram18_right_eq : splitChild? row19941Orientation.signs box19941_6_gram18_run0 0 0 3 11 (-134486167441727) true = box19941_6_gram18_right := by decide +kernel

private def box19941_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram18_left.bind (run row19941Orientation.signs 7 0x85b17083817393b887b3b731b031))).map Grid.toRows)
private def box19941_6_gram19_run0 : Option (Grid 12) := box19941_6_gram19_run0Rows.map Grid.ofRows
private theorem box19941_6_gram19_run0_eq : (box19941_6_gram18_left.bind (run row19941Orientation.signs 7 0x85b17083817393b887b3b731b031)) = box19941_6_gram19_run0 := by decide +kernel

private theorem box19941_6_gram19_run : box19941_6_gram18_left.bind (run row19941Orientation.signs 7 0x85b17083817393b887b3b731b031) = box19941_6_gram19_run0 :=
  box19941_6_gram19_run0_eq

private def box19941_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram19_run0 0 0 4 11 (40359845613659) false).map Grid.toRows)
private def box19941_6_gram19_left : Option (Grid 12) := box19941_6_gram19_leftRows.map Grid.ofRows
private theorem box19941_6_gram19_left_eq : splitChild? row19941Orientation.signs box19941_6_gram19_run0 0 0 4 11 (40359845613659) false = box19941_6_gram19_left := by decide +kernel

private def box19941_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram19_run0 0 0 4 11 (40359845613659) true).map Grid.toRows)
private def box19941_6_gram19_right : Option (Grid 12) := box19941_6_gram19_rightRows.map Grid.ofRows
private theorem box19941_6_gram19_right_eq : splitChild? row19941Orientation.signs box19941_6_gram19_run0 0 0 4 11 (40359845613659) true = box19941_6_gram19_right := by decide +kernel

private theorem box19941_6_gram20_run : box19941_6_gram19_left.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram19_left :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram19_left

private def box19941_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram19_left 0 0 1 11 (28594055385150) false).map Grid.toRows)
private def box19941_6_gram20_left : Option (Grid 12) := box19941_6_gram20_leftRows.map Grid.ofRows
private theorem box19941_6_gram20_left_eq : splitChild? row19941Orientation.signs box19941_6_gram19_left 0 0 1 11 (28594055385150) false = box19941_6_gram20_left := by decide +kernel

private def box19941_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram19_left 0 0 1 11 (28594055385150) true).map Grid.toRows)
private def box19941_6_gram20_right : Option (Grid 12) := box19941_6_gram20_rightRows.map Grid.ofRows
private theorem box19941_6_gram20_right_eq : splitChild? row19941Orientation.signs box19941_6_gram19_left 0 0 1 11 (28594055385150) true = box19941_6_gram20_right := by decide +kernel

private def box19941_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram20_left.bind (run row19941Orientation.signs 20 0x439093b890b89062b94090839243906293b8b943924393b84253b94343b1431054b142b140b1b031))).map Grid.toRows)
private def box19941_6_gram21_run0 : Option (Grid 12) := box19941_6_gram21_run0Rows.map Grid.ofRows
private theorem box19941_6_gram21_run0_eq : (box19941_6_gram20_left.bind (run row19941Orientation.signs 20 0x439093b890b89062b94090839243906293b8b943924393b84253b94343b1431054b142b140b1b031)) = box19941_6_gram21_run0 := by decide +kernel

private theorem box19941_6_gram21_run : box19941_6_gram20_left.bind (run row19941Orientation.signs 20 0x439093b890b89062b94090839243906293b8b943924393b84253b94343b1431054b142b140b1b031) = box19941_6_gram21_run0 :=
  box19941_6_gram21_run0_eq

def box19941_6_gram21 : Tree 12 := .close 20 0x439093b890b89062b94090839243906293b8b943924393b84253b94343b1431054b142b140b1b031
private theorem box19941_6_gram21_checked : box19941_6_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram21_run (by decide +kernel)

private def box19941_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram20_right.bind (run row19941Orientation.signs 14 0x6052b67184b050b440b143714351b031b07374b154b170b1b051b731))).map Grid.toRows)
private def box19941_6_gram22_run0 : Option (Grid 12) := box19941_6_gram22_run0Rows.map Grid.ofRows
private theorem box19941_6_gram22_run0_eq : (box19941_6_gram20_right.bind (run row19941Orientation.signs 14 0x6052b67184b050b440b143714351b031b07374b154b170b1b051b731)) = box19941_6_gram22_run0 := by decide +kernel

private theorem box19941_6_gram22_run : box19941_6_gram20_right.bind (run row19941Orientation.signs 14 0x6052b67184b050b440b143714351b031b07374b154b170b1b051b731) = box19941_6_gram22_run0 :=
  box19941_6_gram22_run0_eq

private def box19941_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram22_run0 0 0 3 11 (-146251957670236) false).map Grid.toRows)
private def box19941_6_gram22_left : Option (Grid 12) := box19941_6_gram22_leftRows.map Grid.ofRows
private theorem box19941_6_gram22_left_eq : splitChild? row19941Orientation.signs box19941_6_gram22_run0 0 0 3 11 (-146251957670236) false = box19941_6_gram22_left := by decide +kernel

private def box19941_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram22_run0 0 0 3 11 (-146251957670236) true).map Grid.toRows)
private def box19941_6_gram22_right : Option (Grid 12) := box19941_6_gram22_rightRows.map Grid.ofRows
private theorem box19941_6_gram22_right_eq : splitChild? row19941Orientation.signs box19941_6_gram22_run0 0 0 3 11 (-146251957670236) true = box19941_6_gram22_right := by decide +kernel

private def box19941_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram22_left.bind (run row19941Orientation.signs 32 0x90439062605250b14381b05192318490813093b8809490849062506290419231b940907660b49184976481b36052b671904184b064b081b07430612093b860b450b4918481b343b170b140b1b671b731b0316120))).map Grid.toRows)
private def box19941_6_gram23_run0 : Option (Grid 12) := box19941_6_gram23_run0Rows.map Grid.ofRows
private theorem box19941_6_gram23_run0_eq : (box19941_6_gram22_left.bind (run row19941Orientation.signs 32 0x90439062605250b14381b05192318490813093b8809490849062506290419231b940907660b49184976481b36052b671904184b064b081b07430612093b860b450b4918481b343b170b140b1b671b731b0316120)) = box19941_6_gram23_run0 := by decide +kernel

private def box19941_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram23_run0.bind (run row19941Orientation.signs 10 0x90439062605250b14381b05192318490813093b8))).map Grid.toRows)
private def box19941_6_gram23_run32 : Option (Grid 12) := box19941_6_gram23_run32Rows.map Grid.ofRows
private theorem box19941_6_gram23_run32_eq : (box19941_6_gram23_run0.bind (run row19941Orientation.signs 10 0x90439062605250b14381b05192318490813093b8)) = box19941_6_gram23_run32 := by decide +kernel

private theorem box19941_6_gram23_run : box19941_6_gram22_left.bind (run row19941Orientation.signs 42 0x90439062605250b14381b05192318490813093b8809490849062506290419231b940907660b49184976481b36052b671904184b064b081b07430612093b860b450b4918481b343b170b140b1b671b731b0316120) = box19941_6_gram23_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x90439062605250b14381b05192318490813093b8809490849062506290419231b940907660b49184976481b36052b671904184b064b081b07430612093b860b450b4918481b343b170b140b1b671b731b0316120 box19941_6_gram23_run0_eq (box19941_6_gram23_run32_eq)

def box19941_6_gram23 : Tree 12 := .close 42 0x90439062605250b14381b05192318490813093b8809490849062506290419231b940907660b49184976481b36052b671904184b064b081b07430612093b860b450b4918481b343b170b140b1b671b731b0316120
private theorem box19941_6_gram23_checked : box19941_6_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram23_run (by decide +kernel)

private def box19941_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram22_right.bind (run row19941Orientation.signs 24 0x209660949243904390626052653260b150b163519231903161b093b861b450b4918481b34253b94343b140b1b03164b0))).map Grid.toRows)
private def box19941_6_gram24_run0 : Option (Grid 12) := box19941_6_gram24_run0Rows.map Grid.ofRows
private theorem box19941_6_gram24_run0_eq : (box19941_6_gram22_right.bind (run row19941Orientation.signs 24 0x209660949243904390626052653260b150b163519231903161b093b861b450b4918481b34253b94343b140b1b03164b0)) = box19941_6_gram24_run0 := by decide +kernel

private theorem box19941_6_gram24_run : box19941_6_gram22_right.bind (run row19941Orientation.signs 24 0x209660949243904390626052653260b150b163519231903161b093b861b450b4918481b34253b94343b140b1b03164b0) = box19941_6_gram24_run0 :=
  box19941_6_gram24_run0_eq

def box19941_6_gram24 : Tree 12 := .close 24 0x209660949243904390626052653260b150b163519231903161b093b861b450b4918481b34253b94343b140b1b03164b0
private theorem box19941_6_gram24_checked : box19941_6_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram24_run (by decide +kernel)

def box19941_6_gram22 : Tree 12 := .split 14 0x6052b67184b050b440b143714351b031b07374b154b170b1b051b731 3 11 (-146251957670236) box19941_6_gram23 box19941_6_gram24
private theorem box19941_6_gram22_checked : box19941_6_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram22_run box19941_6_gram22_left_eq box19941_6_gram22_right_eq box19941_6_gram23_checked box19941_6_gram24_checked

def box19941_6_gram20 : Tree 12 := .split 0 0x0 1 11 (28594055385150) box19941_6_gram21 box19941_6_gram22
private theorem box19941_6_gram20_checked : box19941_6_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram20_run box19941_6_gram20_left_eq box19941_6_gram20_right_eq box19941_6_gram21_checked box19941_6_gram22_checked

private def box19941_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram19_right.bind (run row19941Orientation.signs 32 0x634263b14361b6416498849642768675637561b486946152653264b142b1b67164988496867563758694725361536152653264b1b67185b763756153615265326375653284b0637543b140b175ba43b787b3b07374b170b1b7a1b7a4b073a5b174baa1b4b7a474b1))).map Grid.toRows)
private def box19941_6_gram25_run0 : Option (Grid 12) := box19941_6_gram25_run0Rows.map Grid.ofRows
private theorem box19941_6_gram25_run0_eq : (box19941_6_gram19_right.bind (run row19941Orientation.signs 32 0x634263b14361b6416498849642768675637561b486946152653264b142b1b67164988496867563758694725361536152653264b1b67185b763756153615265326375653284b0637543b140b175ba43b787b3b07374b170b1b7a1b7a4b073a5b174baa1b4b7a474b1)) = box19941_6_gram25_run0 := by decide +kernel

private def box19941_6_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram25_run0.bind (run row19941Orientation.signs 20 0x634263b14361b6416498849642768675637561b486946152653264b142b1b6716498849686756375))).map Grid.toRows)
private def box19941_6_gram25_run32 : Option (Grid 12) := box19941_6_gram25_run32Rows.map Grid.ofRows
private theorem box19941_6_gram25_run32_eq : (box19941_6_gram25_run0.bind (run row19941Orientation.signs 20 0x634263b14361b6416498849642768675637561b486946152653264b142b1b6716498849686756375)) = box19941_6_gram25_run32 := by decide +kernel

private theorem box19941_6_gram25_run : box19941_6_gram19_right.bind (run row19941Orientation.signs 52 0x634263b14361b6416498849642768675637561b486946152653264b142b1b67164988496867563758694725361536152653264b1b67185b763756153615265326375653284b0637543b140b175ba43b787b3b07374b170b1b7a1b7a4b073a5b174baa1b4b7a474b1) = box19941_6_gram25_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x634263b14361b6416498849642768675637561b486946152653264b142b1b67164988496867563758694725361536152653264b1b67185b763756153615265326375653284b0637543b140b175ba43b787b3b07374b170b1b7a1b7a4b073a5b174baa1b4b7a474b1 box19941_6_gram25_run0_eq (box19941_6_gram25_run32_eq)

def box19941_6_gram25 : Tree 12 := .close 52 0x634263b14361b6416498849642768675637561b486946152653264b142b1b67164988496867563758694725361536152653264b1b67185b763756153615265326375653284b0637543b140b175ba43b787b3b07374b170b1b7a1b7a4b073a5b174baa1b4b7a474b1
private theorem box19941_6_gram25_checked : box19941_6_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram25_run (by decide +kernel)

def box19941_6_gram19 : Tree 12 := .split 7 0x85b17083817393b887b3b731b031 4 11 (40359845613659) box19941_6_gram20 box19941_6_gram25
private theorem box19941_6_gram19_checked : box19941_6_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram19_run box19941_6_gram19_left_eq box19941_6_gram19_right_eq box19941_6_gram20_checked box19941_6_gram25_checked

private def box19941_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram18_right.bind (run row19941Orientation.signs 2 0x81b0b031))).map Grid.toRows)
private def box19941_6_gram26_run0 : Option (Grid 12) := box19941_6_gram26_run0Rows.map Grid.ofRows
private theorem box19941_6_gram26_run0_eq : (box19941_6_gram18_right.bind (run row19941Orientation.signs 2 0x81b0b031)) = box19941_6_gram26_run0 := by decide +kernel

private theorem box19941_6_gram26_run : box19941_6_gram18_right.bind (run row19941Orientation.signs 2 0x81b0b031) = box19941_6_gram26_run0 :=
  box19941_6_gram26_run0_eq

private def box19941_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram26_run0 0 0 4 11 (40359845613659) false).map Grid.toRows)
private def box19941_6_gram26_left : Option (Grid 12) := box19941_6_gram26_leftRows.map Grid.ofRows
private theorem box19941_6_gram26_left_eq : splitChild? row19941Orientation.signs box19941_6_gram26_run0 0 0 4 11 (40359845613659) false = box19941_6_gram26_left := by decide +kernel

private def box19941_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram26_run0 0 0 4 11 (40359845613659) true).map Grid.toRows)
private def box19941_6_gram26_right : Option (Grid 12) := box19941_6_gram26_rightRows.map Grid.ofRows
private theorem box19941_6_gram26_right_eq : splitChild? row19941Orientation.signs box19941_6_gram26_run0 0 0 4 11 (40359845613659) true = box19941_6_gram26_right := by decide +kernel

private theorem box19941_6_gram27_run : box19941_6_gram26_left.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram26_left :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram26_left

private def box19941_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram26_left 0 0 1 11 (28594055385150) false).map Grid.toRows)
private def box19941_6_gram27_left : Option (Grid 12) := box19941_6_gram27_leftRows.map Grid.ofRows
private theorem box19941_6_gram27_left_eq : splitChild? row19941Orientation.signs box19941_6_gram26_left 0 0 1 11 (28594055385150) false = box19941_6_gram27_left := by decide +kernel

private def box19941_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram26_left 0 0 1 11 (28594055385150) true).map Grid.toRows)
private def box19941_6_gram27_right : Option (Grid 12) := box19941_6_gram27_rightRows.map Grid.ofRows
private theorem box19941_6_gram27_right_eq : splitChild? row19941Orientation.signs box19941_6_gram26_left 0 0 1 11 (28594055385150) true = box19941_6_gram27_right := by decide +kernel

private def box19941_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram27_left.bind (run row19941Orientation.signs 32 0x904390626052603240b1502121b04390321093b890b890832153b94392439062b05260526032321093b850b4b253b943924342b021b0b21093b84253b943b05254b143b140b1b941b031b210))).map Grid.toRows)
private def box19941_6_gram28_run0 : Option (Grid 12) := box19941_6_gram28_run0Rows.map Grid.ofRows
private theorem box19941_6_gram28_run0_eq : (box19941_6_gram27_left.bind (run row19941Orientation.signs 32 0x904390626052603240b1502121b04390321093b890b890832153b94392439062b05260526032321093b850b4b253b943924342b021b0b21093b84253b943b05254b143b140b1b941b031b210)) = box19941_6_gram28_run0 := by decide +kernel

private def box19941_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram28_run0.bind (run row19941Orientation.signs 6 0x904390626052603240b15021))).map Grid.toRows)
private def box19941_6_gram28_run32 : Option (Grid 12) := box19941_6_gram28_run32Rows.map Grid.ofRows
private theorem box19941_6_gram28_run32_eq : (box19941_6_gram28_run0.bind (run row19941Orientation.signs 6 0x904390626052603240b15021)) = box19941_6_gram28_run32 := by decide +kernel

private theorem box19941_6_gram28_run : box19941_6_gram27_left.bind (run row19941Orientation.signs 38 0x904390626052603240b1502121b04390321093b890b890832153b94392439062b05260526032321093b850b4b253b943924342b021b0b21093b84253b943b05254b143b140b1b941b031b210) = box19941_6_gram28_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x904390626052603240b1502121b04390321093b890b890832153b94392439062b05260526032321093b850b4b253b943924342b021b0b21093b84253b943b05254b143b140b1b941b031b210 box19941_6_gram28_run0_eq (box19941_6_gram28_run32_eq)

def box19941_6_gram28 : Tree 12 := .close 38 0x904390626052603240b1502121b04390321093b890b890832153b94392439062b05260526032321093b850b4b253b943924342b021b0b21093b84253b943b05254b143b140b1b941b031b210
private theorem box19941_6_gram28_checked : box19941_6_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram28_run (by decide +kernel)

private def box19941_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram27_right.bind (run row19941Orientation.signs 19 0x86b0b680b640869480b3605250b1b671b73184b064b0b31050b454b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_6_gram29_run0 : Option (Grid 12) := box19941_6_gram29_run0Rows.map Grid.ofRows
private theorem box19941_6_gram29_run0_eq : (box19941_6_gram27_right.bind (run row19941Orientation.signs 19 0x86b0b680b640869480b3605250b1b671b73184b064b0b31050b454b140b1b671b051b731b031)) = box19941_6_gram29_run0 := by decide +kernel

private theorem box19941_6_gram29_run : box19941_6_gram27_right.bind (run row19941Orientation.signs 19 0x86b0b680b640869480b3605250b1b671b73184b064b0b31050b454b140b1b671b051b731b031) = box19941_6_gram29_run0 :=
  box19941_6_gram29_run0_eq

def box19941_6_gram29 : Tree 12 := .close 19 0x86b0b680b640869480b3605250b1b671b73184b064b0b31050b454b140b1b671b051b731b031
private theorem box19941_6_gram29_checked : box19941_6_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram29_run (by decide +kernel)

def box19941_6_gram27 : Tree 12 := .split 0 0x0 1 11 (28594055385150) box19941_6_gram28 box19941_6_gram29
private theorem box19941_6_gram27_checked : box19941_6_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram26_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram27_run box19941_6_gram27_left_eq box19941_6_gram27_right_eq box19941_6_gram28_checked box19941_6_gram29_checked

private def box19941_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram26_right.bind (run row19941Orientation.signs 8 0xb7a474b1b7a474b1a1b4b7a474b143b0))).map Grid.toRows)
private def box19941_6_gram30_run0 : Option (Grid 12) := box19941_6_gram30_run0Rows.map Grid.ofRows
private theorem box19941_6_gram30_run0_eq : (box19941_6_gram26_right.bind (run row19941Orientation.signs 8 0xb7a474b1b7a474b1a1b4b7a474b143b0)) = box19941_6_gram30_run0 := by decide +kernel

private theorem box19941_6_gram30_run : box19941_6_gram26_right.bind (run row19941Orientation.signs 8 0xb7a474b1b7a474b1a1b4b7a474b143b0) = box19941_6_gram30_run0 :=
  box19941_6_gram30_run0_eq

private def box19941_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram30_run0 0 0 1 11 (28594055385150) false).map Grid.toRows)
private def box19941_6_gram30_left : Option (Grid 12) := box19941_6_gram30_leftRows.map Grid.ofRows
private theorem box19941_6_gram30_left_eq : splitChild? row19941Orientation.signs box19941_6_gram30_run0 0 0 1 11 (28594055385150) false = box19941_6_gram30_left := by decide +kernel

private def box19941_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram30_run0 0 0 1 11 (28594055385150) true).map Grid.toRows)
private def box19941_6_gram30_right : Option (Grid 12) := box19941_6_gram30_rightRows.map Grid.ofRows
private theorem box19941_6_gram30_right_eq : splitChild? row19941Orientation.signs box19941_6_gram30_run0 0 0 1 11 (28594055385150) true = box19941_6_gram30_right := by decide +kernel

private def box19941_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram30_left.bind (run row19941Orientation.signs 32 0xb2532153b6526152653263203210b253215321b032102153b0526052502121b0b25332102153b05221b0b253b0523210b253b7a121b0b210a1b4b052a5b1b031b210))).map Grid.toRows)
private def box19941_6_gram31_run0 : Option (Grid 12) := box19941_6_gram31_run0Rows.map Grid.ofRows
private theorem box19941_6_gram31_run0_eq : (box19941_6_gram30_left.bind (run row19941Orientation.signs 32 0xb2532153b6526152653263203210b253215321b032102153b0526052502121b0b25332102153b05221b0b253b0523210b253b7a121b0b210a1b4b052a5b1b031b210)) = box19941_6_gram31_run0 := by decide +kernel

private def box19941_6_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram31_run0.bind (run row19941Orientation.signs 1 0xb253))).map Grid.toRows)
private def box19941_6_gram31_run32 : Option (Grid 12) := box19941_6_gram31_run32Rows.map Grid.ofRows
private theorem box19941_6_gram31_run32_eq : (box19941_6_gram31_run0.bind (run row19941Orientation.signs 1 0xb253)) = box19941_6_gram31_run32 := by decide +kernel

private theorem box19941_6_gram31_run : box19941_6_gram30_left.bind (run row19941Orientation.signs 33 0xb2532153b6526152653263203210b253215321b032102153b0526052502121b0b25332102153b05221b0b253b0523210b253b7a121b0b210a1b4b052a5b1b031b210) = box19941_6_gram31_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0xb2532153b6526152653263203210b253215321b032102153b0526052502121b0b25332102153b05221b0b253b0523210b253b7a121b0b210a1b4b052a5b1b031b210 box19941_6_gram31_run0_eq (box19941_6_gram31_run32_eq)

private def box19941_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram31_run32 0 0 3 11 (-122720377213219) false).map Grid.toRows)
private def box19941_6_gram31_left : Option (Grid 12) := box19941_6_gram31_leftRows.map Grid.ofRows
private theorem box19941_6_gram31_left_eq : splitChild? row19941Orientation.signs box19941_6_gram31_run32 0 0 3 11 (-122720377213219) false = box19941_6_gram31_left := by decide +kernel

private def box19941_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram31_run32 0 0 3 11 (-122720377213219) true).map Grid.toRows)
private def box19941_6_gram31_right : Option (Grid 12) := box19941_6_gram31_rightRows.map Grid.ofRows
private theorem box19941_6_gram31_right_eq : splitChild? row19941Orientation.signs box19941_6_gram31_run32 0 0 3 11 (-122720377213219) true = box19941_6_gram31_right := by decide +kernel

private def box19941_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram31_left.bind (run row19941Orientation.signs 32 0x4360634064988496608586756375869487b36052653285b163b140b1b7a18031502121b0643075ba84b381b371b3b6526152b05260526532603263b143b140b1b731502121b03210))).map Grid.toRows)
private def box19941_6_gram32_run0 : Option (Grid 12) := box19941_6_gram32_run0Rows.map Grid.ofRows
private theorem box19941_6_gram32_run0_eq : (box19941_6_gram31_left.bind (run row19941Orientation.signs 32 0x4360634064988496608586756375869487b36052653285b163b140b1b7a18031502121b0643075ba84b381b371b3b6526152b05260526532603263b143b140b1b731502121b03210)) = box19941_6_gram32_run0 := by decide +kernel

private def box19941_6_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram32_run0.bind (run row19941Orientation.signs 4 0x4360634064988496))).map Grid.toRows)
private def box19941_6_gram32_run32 : Option (Grid 12) := box19941_6_gram32_run32Rows.map Grid.ofRows
private theorem box19941_6_gram32_run32_eq : (box19941_6_gram32_run0.bind (run row19941Orientation.signs 4 0x4360634064988496)) = box19941_6_gram32_run32 := by decide +kernel

private theorem box19941_6_gram32_run : box19941_6_gram31_left.bind (run row19941Orientation.signs 36 0x4360634064988496608586756375869487b36052653285b163b140b1b7a18031502121b0643075ba84b381b371b3b6526152b05260526532603263b143b140b1b731502121b03210) = box19941_6_gram32_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x4360634064988496608586756375869487b36052653285b163b140b1b7a18031502121b0643075ba84b381b371b3b6526152b05260526532603263b143b140b1b731502121b03210 box19941_6_gram32_run0_eq (box19941_6_gram32_run32_eq)

def box19941_6_gram32 : Tree 12 := .close 36 0x4360634064988496608586756375869487b36052653285b163b140b1b7a18031502121b0643075ba84b381b371b3b6526152b05260526532603263b143b140b1b731502121b03210
private theorem box19941_6_gram32_checked : box19941_6_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram32_run (by decide +kernel)

private def box19941_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram31_right.bind (run row19941Orientation.signs 12 0x1053536232515321502121b0b2532153b05253b1b0313210))).map Grid.toRows)
private def box19941_6_gram33_run0 : Option (Grid 12) := box19941_6_gram33_run0Rows.map Grid.ofRows
private theorem box19941_6_gram33_run0_eq : (box19941_6_gram31_right.bind (run row19941Orientation.signs 12 0x1053536232515321502121b0b2532153b05253b1b0313210)) = box19941_6_gram33_run0 := by decide +kernel

private theorem box19941_6_gram33_run : box19941_6_gram31_right.bind (run row19941Orientation.signs 12 0x1053536232515321502121b0b2532153b05253b1b0313210) = box19941_6_gram33_run0 :=
  box19941_6_gram33_run0_eq

def box19941_6_gram33 : Tree 12 := .close 12 0x1053536232515321502121b0b2532153b05253b1b0313210
private theorem box19941_6_gram33_checked : box19941_6_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram33_run (by decide +kernel)

def box19941_6_gram31 : Tree 12 := .split 33 0xb2532153b6526152653263203210b253215321b032102153b0526052502121b0b25332102153b05221b0b253b0523210b253b7a121b0b210a1b4b052a5b1b031b210 3 11 (-122720377213219) box19941_6_gram32 box19941_6_gram33
private theorem box19941_6_gram31_checked : box19941_6_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram31_run box19941_6_gram31_left_eq box19941_6_gram31_right_eq box19941_6_gram32_checked box19941_6_gram33_checked

private def box19941_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram30_right.bind (run row19941Orientation.signs 32 0x9064406364539043604390626052653254b163b153b140b153419231903161b02150b64043b59384918484b381b3b453605243b150b1b671435184b0b730b310531050b470b354b170b140b1b7a1b051b731b031))).map Grid.toRows)
private def box19941_6_gram34_run0 : Option (Grid 12) := box19941_6_gram34_run0Rows.map Grid.ofRows
private theorem box19941_6_gram34_run0_eq : (box19941_6_gram30_right.bind (run row19941Orientation.signs 32 0x9064406364539043604390626052653254b163b153b140b153419231903161b02150b64043b59384918484b381b3b453605243b150b1b671435184b0b730b310531050b470b354b170b140b1b7a1b051b731b031)) = box19941_6_gram34_run0 := by decide +kernel

private def box19941_6_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram34_run0.bind (run row19941Orientation.signs 10 0x9064406364539043604390626052653254b163b1))).map Grid.toRows)
private def box19941_6_gram34_run32 : Option (Grid 12) := box19941_6_gram34_run32Rows.map Grid.ofRows
private theorem box19941_6_gram34_run32_eq : (box19941_6_gram34_run0.bind (run row19941Orientation.signs 10 0x9064406364539043604390626052653254b163b1)) = box19941_6_gram34_run32 := by decide +kernel

private theorem box19941_6_gram34_run : box19941_6_gram30_right.bind (run row19941Orientation.signs 42 0x9064406364539043604390626052653254b163b153b140b153419231903161b02150b64043b59384918484b381b3b453605243b150b1b671435184b0b730b310531050b470b354b170b140b1b7a1b051b731b031) = box19941_6_gram34_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x9064406364539043604390626052653254b163b153b140b153419231903161b02150b64043b59384918484b381b3b453605243b150b1b671435184b0b730b310531050b470b354b170b140b1b7a1b051b731b031 box19941_6_gram34_run0_eq (box19941_6_gram34_run32_eq)

def box19941_6_gram34 : Tree 12 := .close 42 0x9064406364539043604390626052653254b163b153b140b153419231903161b02150b64043b59384918484b381b3b453605243b150b1b671435184b0b730b310531050b470b354b170b140b1b7a1b051b731b031
private theorem box19941_6_gram34_checked : box19941_6_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram34_run (by decide +kernel)

def box19941_6_gram30 : Tree 12 := .split 8 0xb7a474b1b7a474b1a1b4b7a474b143b0 1 11 (28594055385150) box19941_6_gram31 box19941_6_gram34
private theorem box19941_6_gram30_checked : box19941_6_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram26_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram30_run box19941_6_gram30_left_eq box19941_6_gram30_right_eq box19941_6_gram31_checked box19941_6_gram34_checked

def box19941_6_gram26 : Tree 12 := .split 2 0x81b0b031 4 11 (40359845613659) box19941_6_gram27 box19941_6_gram30
private theorem box19941_6_gram26_checked : box19941_6_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram26_run box19941_6_gram26_left_eq box19941_6_gram26_right_eq box19941_6_gram27_checked box19941_6_gram30_checked

def box19941_6_gram18 : Tree 12 := .split 3 0xb652b052b251 3 11 (-134486167441727) box19941_6_gram19 box19941_6_gram26
private theorem box19941_6_gram18_checked : box19941_6_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram18_run box19941_6_gram18_left_eq box19941_6_gram18_right_eq box19941_6_gram19_checked box19941_6_gram26_checked

private def box19941_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram17_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_6_gram35_run0 : Option (Grid 12) := box19941_6_gram35_run0Rows.map Grid.ofRows
private theorem box19941_6_gram35_run0_eq : (box19941_6_gram17_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_6_gram35_run0 := by decide +kernel

private theorem box19941_6_gram35_run : box19941_6_gram17_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_6_gram35_run0 :=
  box19941_6_gram35_run0_eq

private def box19941_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram35_run0 0 0 3 11 (-134486167441727) false).map Grid.toRows)
private def box19941_6_gram35_left : Option (Grid 12) := box19941_6_gram35_leftRows.map Grid.ofRows
private theorem box19941_6_gram35_left_eq : splitChild? row19941Orientation.signs box19941_6_gram35_run0 0 0 3 11 (-134486167441727) false = box19941_6_gram35_left := by decide +kernel

private def box19941_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram35_run0 0 0 3 11 (-134486167441727) true).map Grid.toRows)
private def box19941_6_gram35_right : Option (Grid 12) := box19941_6_gram35_rightRows.map Grid.ofRows
private theorem box19941_6_gram35_right_eq : splitChild? row19941Orientation.signs box19941_6_gram35_run0 0 0 3 11 (-134486167441727) true = box19941_6_gram35_right := by decide +kernel

private def box19941_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram35_left.bind (run row19941Orientation.signs 4 0x817393b887b3b731))).map Grid.toRows)
private def box19941_6_gram36_run0 : Option (Grid 12) := box19941_6_gram36_run0Rows.map Grid.ofRows
private theorem box19941_6_gram36_run0_eq : (box19941_6_gram35_left.bind (run row19941Orientation.signs 4 0x817393b887b3b731)) = box19941_6_gram36_run0 := by decide +kernel

private theorem box19941_6_gram36_run : box19941_6_gram35_left.bind (run row19941Orientation.signs 4 0x817393b887b3b731) = box19941_6_gram36_run0 :=
  box19941_6_gram36_run0_eq

private def box19941_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram36_run0 0 0 4 11 (40359845613659) false).map Grid.toRows)
private def box19941_6_gram36_left : Option (Grid 12) := box19941_6_gram36_leftRows.map Grid.ofRows
private theorem box19941_6_gram36_left_eq : splitChild? row19941Orientation.signs box19941_6_gram36_run0 0 0 4 11 (40359845613659) false = box19941_6_gram36_left := by decide +kernel

private def box19941_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram36_run0 0 0 4 11 (40359845613659) true).map Grid.toRows)
private def box19941_6_gram36_right : Option (Grid 12) := box19941_6_gram36_rightRows.map Grid.ofRows
private theorem box19941_6_gram36_right_eq : splitChild? row19941Orientation.signs box19941_6_gram36_run0 0 0 4 11 (40359845613659) true = box19941_6_gram36_right := by decide +kernel

private def box19941_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram36_left.bind (run row19941Orientation.signs 5 0xb073705175baa5b454b1))).map Grid.toRows)
private def box19941_6_gram37_run0 : Option (Grid 12) := box19941_6_gram37_run0Rows.map Grid.ofRows
private theorem box19941_6_gram37_run0_eq : (box19941_6_gram36_left.bind (run row19941Orientation.signs 5 0xb073705175baa5b454b1)) = box19941_6_gram37_run0 := by decide +kernel

private theorem box19941_6_gram37_run : box19941_6_gram36_left.bind (run row19941Orientation.signs 5 0xb073705175baa5b454b1) = box19941_6_gram37_run0 :=
  box19941_6_gram37_run0_eq

private def box19941_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram37_run0 0 0 1 11 (52125635842167) false).map Grid.toRows)
private def box19941_6_gram37_left : Option (Grid 12) := box19941_6_gram37_leftRows.map Grid.ofRows
private theorem box19941_6_gram37_left_eq : splitChild? row19941Orientation.signs box19941_6_gram37_run0 0 0 1 11 (52125635842167) false = box19941_6_gram37_left := by decide +kernel

private def box19941_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram37_run0 0 0 1 11 (52125635842167) true).map Grid.toRows)
private def box19941_6_gram37_right : Option (Grid 12) := box19941_6_gram37_rightRows.map Grid.ofRows
private theorem box19941_6_gram37_right_eq : splitChild? row19941Orientation.signs box19941_6_gram37_run0 0 0 1 11 (52125635842167) true = box19941_6_gram37_right := by decide +kernel

private def box19941_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram37_left.bind (run row19941Orientation.signs 8 0x40b1b073b65254b170b1b671b251b051))).map Grid.toRows)
private def box19941_6_gram38_run0 : Option (Grid 12) := box19941_6_gram38_run0Rows.map Grid.ofRows
private theorem box19941_6_gram38_run0_eq : (box19941_6_gram37_left.bind (run row19941Orientation.signs 8 0x40b1b073b65254b170b1b671b251b051)) = box19941_6_gram38_run0 := by decide +kernel

private theorem box19941_6_gram38_run : box19941_6_gram37_left.bind (run row19941Orientation.signs 8 0x40b1b073b65254b170b1b671b251b051) = box19941_6_gram38_run0 :=
  box19941_6_gram38_run0_eq

private def box19941_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram38_run0 0 0 3 11 (-146251957670236) false).map Grid.toRows)
private def box19941_6_gram38_left : Option (Grid 12) := box19941_6_gram38_leftRows.map Grid.ofRows
private theorem box19941_6_gram38_left_eq : splitChild? row19941Orientation.signs box19941_6_gram38_run0 0 0 3 11 (-146251957670236) false = box19941_6_gram38_left := by decide +kernel

private def box19941_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram38_run0 0 0 3 11 (-146251957670236) true).map Grid.toRows)
private def box19941_6_gram38_right : Option (Grid 12) := box19941_6_gram38_rightRows.map Grid.ofRows
private theorem box19941_6_gram38_right_eq : splitChild? row19941Orientation.signs box19941_6_gram38_run0 0 0 3 11 (-146251957670236) true = box19941_6_gram38_right := by decide +kernel

private def box19941_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram38_left.bind (run row19941Orientation.signs 31 0x4098849686948094906286719231903184b064b061b0b68061b460b48694918471838173605250b140b184b064b093b887b381b3b07370b1b671b731b031))).map Grid.toRows)
private def box19941_6_gram39_run0 : Option (Grid 12) := box19941_6_gram39_run0Rows.map Grid.ofRows
private theorem box19941_6_gram39_run0_eq : (box19941_6_gram38_left.bind (run row19941Orientation.signs 31 0x4098849686948094906286719231903184b064b061b0b68061b460b48694918471838173605250b140b184b064b093b887b381b3b07370b1b671b731b031)) = box19941_6_gram39_run0 := by decide +kernel

private theorem box19941_6_gram39_run : box19941_6_gram38_left.bind (run row19941Orientation.signs 31 0x4098849686948094906286719231903184b064b061b0b68061b460b48694918471838173605250b140b184b064b093b887b381b3b07370b1b671b731b031) = box19941_6_gram39_run0 :=
  box19941_6_gram39_run0_eq

def box19941_6_gram39 : Tree 12 := .close 31 0x4098849686948094906286719231903184b064b061b0b68061b460b48694918471838173605250b140b184b064b093b887b381b3b07370b1b671b731b031
private theorem box19941_6_gram39_checked : box19941_6_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram39_run (by decide +kernel)

private def box19941_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram38_right.bind (run row19941Orientation.signs 19 0xb651b64161b0b6808640654060b4869460526532b671635184b064b061b0605250b140b1b031))).map Grid.toRows)
private def box19941_6_gram40_run0 : Option (Grid 12) := box19941_6_gram40_run0Rows.map Grid.ofRows
private theorem box19941_6_gram40_run0_eq : (box19941_6_gram38_right.bind (run row19941Orientation.signs 19 0xb651b64161b0b6808640654060b4869460526532b671635184b064b061b0605250b140b1b031)) = box19941_6_gram40_run0 := by decide +kernel

private theorem box19941_6_gram40_run : box19941_6_gram38_right.bind (run row19941Orientation.signs 19 0xb651b64161b0b6808640654060b4869460526532b671635184b064b061b0605250b140b1b031) = box19941_6_gram40_run0 :=
  box19941_6_gram40_run0_eq

def box19941_6_gram40 : Tree 12 := .close 19 0xb651b64161b0b6808640654060b4869460526532b671635184b064b061b0605250b140b1b031
private theorem box19941_6_gram40_checked : box19941_6_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram40_run (by decide +kernel)

def box19941_6_gram38 : Tree 12 := .split 8 0x40b1b073b65254b170b1b671b251b051 3 11 (-146251957670236) box19941_6_gram39 box19941_6_gram40
private theorem box19941_6_gram38_checked : box19941_6_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram37_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram38_run box19941_6_gram38_left_eq box19941_6_gram38_right_eq box19941_6_gram39_checked box19941_6_gram40_checked

private def box19941_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram37_right.bind (run row19941Orientation.signs 27 0x61b464b1b671612061b460b464b1b671612061b484b064b060b4605250b140b17183b07370b17081b67181b3b65254b1b251b051b731))).map Grid.toRows)
private def box19941_6_gram41_run0 : Option (Grid 12) := box19941_6_gram41_run0Rows.map Grid.ofRows
private theorem box19941_6_gram41_run0_eq : (box19941_6_gram37_right.bind (run row19941Orientation.signs 27 0x61b464b1b671612061b460b464b1b671612061b484b064b060b4605250b140b17183b07370b17081b67181b3b65254b1b251b051b731)) = box19941_6_gram41_run0 := by decide +kernel

private theorem box19941_6_gram41_run : box19941_6_gram37_right.bind (run row19941Orientation.signs 27 0x61b464b1b671612061b460b464b1b671612061b484b064b060b4605250b140b17183b07370b17081b67181b3b65254b1b251b051b731) = box19941_6_gram41_run0 :=
  box19941_6_gram41_run0_eq

private def box19941_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram41_run0 0 0 3 11 (-146251957670236) false).map Grid.toRows)
private def box19941_6_gram41_left : Option (Grid 12) := box19941_6_gram41_leftRows.map Grid.ofRows
private theorem box19941_6_gram41_left_eq : splitChild? row19941Orientation.signs box19941_6_gram41_run0 0 0 3 11 (-146251957670236) false = box19941_6_gram41_left := by decide +kernel

private def box19941_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram41_run0 0 0 3 11 (-146251957670236) true).map Grid.toRows)
private def box19941_6_gram41_right : Option (Grid 12) := box19941_6_gram41_rightRows.map Grid.ofRows
private theorem box19941_6_gram41_right_eq : splitChild? row19941Orientation.signs box19941_6_gram41_run0 0 0 3 11 (-146251957670236) true = box19941_6_gram41_right := by decide +kernel

private def box19941_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram41_left.bind (run row19941Orientation.signs 28 0x40988496869480949062605250b140b186719231903184b064b021306120321093b860b4918487b381b380b3b073215353b1b671b731b031))).map Grid.toRows)
private def box19941_6_gram42_run0 : Option (Grid 12) := box19941_6_gram42_run0Rows.map Grid.ofRows
private theorem box19941_6_gram42_run0_eq : (box19941_6_gram41_left.bind (run row19941Orientation.signs 28 0x40988496869480949062605250b140b186719231903184b064b021306120321093b860b4918487b381b380b3b073215353b1b671b731b031)) = box19941_6_gram42_run0 := by decide +kernel

private theorem box19941_6_gram42_run : box19941_6_gram41_left.bind (run row19941Orientation.signs 28 0x40988496869480949062605250b140b186719231903184b064b021306120321093b860b4918487b381b380b3b073215353b1b671b731b031) = box19941_6_gram42_run0 :=
  box19941_6_gram42_run0_eq

def box19941_6_gram42 : Tree 12 := .close 28 0x40988496869480949062605250b140b186719231903184b064b021306120321093b860b4918487b381b380b3b073215353b1b671b731b031
private theorem box19941_6_gram42_checked : box19941_6_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram41_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram42_run (by decide +kernel)

private def box19941_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram41_right.bind (run row19941Orientation.signs 32 0x30b8b0988094b05490625062923184b0b94060b49184b05490625062b6719231903184b064b0b68061b460b4869491848173605264b150b140b1b67184b0612060b487b381b3b073))).map Grid.toRows)
private def box19941_6_gram43_run0 : Option (Grid 12) := box19941_6_gram43_run0Rows.map Grid.ofRows
private theorem box19941_6_gram43_run0_eq : (box19941_6_gram41_right.bind (run row19941Orientation.signs 32 0x30b8b0988094b05490625062923184b0b94060b49184b05490625062b6719231903184b064b0b68061b460b4869491848173605264b150b140b1b67184b0612060b487b381b3b073)) = box19941_6_gram43_run0 := by decide +kernel

private def box19941_6_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram43_run0.bind (run row19941Orientation.signs 4 0x30b8b0988094b054))).map Grid.toRows)
private def box19941_6_gram43_run32 : Option (Grid 12) := box19941_6_gram43_run32Rows.map Grid.ofRows
private theorem box19941_6_gram43_run32_eq : (box19941_6_gram43_run0.bind (run row19941Orientation.signs 4 0x30b8b0988094b054)) = box19941_6_gram43_run32 := by decide +kernel

private theorem box19941_6_gram43_run : box19941_6_gram41_right.bind (run row19941Orientation.signs 36 0x30b8b0988094b05490625062923184b0b94060b49184b05490625062b6719231903184b064b0b68061b460b4869491848173605264b150b140b1b67184b0612060b487b381b3b073) = box19941_6_gram43_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x30b8b0988094b05490625062923184b0b94060b49184b05490625062b6719231903184b064b0b68061b460b4869491848173605264b150b140b1b67184b0612060b487b381b3b073 box19941_6_gram43_run0_eq (box19941_6_gram43_run32_eq)

def box19941_6_gram43 : Tree 12 := .close 36 0x30b8b0988094b05490625062923184b0b94060b49184b05490625062b6719231903184b064b0b68061b460b4869491848173605264b150b140b1b67184b0612060b487b381b3b073
private theorem box19941_6_gram43_checked : box19941_6_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram43_run (by decide +kernel)

def box19941_6_gram41 : Tree 12 := .split 27 0x61b464b1b671612061b460b464b1b671612061b484b064b060b4605250b140b17183b07370b17081b67181b3b65254b1b251b051b731 3 11 (-146251957670236) box19941_6_gram42 box19941_6_gram43
private theorem box19941_6_gram41_checked : box19941_6_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram37_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram41_run box19941_6_gram41_left_eq box19941_6_gram41_right_eq box19941_6_gram42_checked box19941_6_gram43_checked

def box19941_6_gram37 : Tree 12 := .split 5 0xb073705175baa5b454b1 1 11 (52125635842167) box19941_6_gram38 box19941_6_gram41
private theorem box19941_6_gram37_checked : box19941_6_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram36_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram37_run box19941_6_gram37_left_eq box19941_6_gram37_right_eq box19941_6_gram38_checked box19941_6_gram41_checked

private def box19941_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram36_right.bind (run row19941Orientation.signs 23 0xb7a1b74174bab1a7b7a474b1b74174ba71bab7a474b1b74174bab7a474b1b74174bab7a474b1b7a474baa1b474b1))).map Grid.toRows)
private def box19941_6_gram44_run0 : Option (Grid 12) := box19941_6_gram44_run0Rows.map Grid.ofRows
private theorem box19941_6_gram44_run0_eq : (box19941_6_gram36_right.bind (run row19941Orientation.signs 23 0xb7a1b74174bab1a7b7a474b1b74174ba71bab7a474b1b74174bab7a474b1b74174bab7a474b1b7a474baa1b474b1)) = box19941_6_gram44_run0 := by decide +kernel

private theorem box19941_6_gram44_run : box19941_6_gram36_right.bind (run row19941Orientation.signs 23 0xb7a1b74174bab1a7b7a474b1b74174ba71bab7a474b1b74174bab7a474b1b74174bab7a474b1b7a474baa1b474b1) = box19941_6_gram44_run0 :=
  box19941_6_gram44_run0_eq

def box19941_6_gram44 : Tree 12 := .close 23 0xb7a1b74174bab1a7b7a474b1b74174ba71bab7a474b1b74174bab7a474b1b74174bab7a474b1b7a474baa1b474b1
private theorem box19941_6_gram44_checked : box19941_6_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram36_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram44_run (by decide +kernel)

def box19941_6_gram36 : Tree 12 := .split 4 0x817393b887b3b731 4 11 (40359845613659) box19941_6_gram37 box19941_6_gram44
private theorem box19941_6_gram36_checked : box19941_6_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram35_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram36_run box19941_6_gram36_left_eq box19941_6_gram36_right_eq box19941_6_gram37_checked box19941_6_gram44_checked

private def box19941_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram35_right.bind (run row19941Orientation.signs 3 0xb073708387b3))).map Grid.toRows)
private def box19941_6_gram45_run0 : Option (Grid 12) := box19941_6_gram45_run0Rows.map Grid.ofRows
private theorem box19941_6_gram45_run0_eq : (box19941_6_gram35_right.bind (run row19941Orientation.signs 3 0xb073708387b3)) = box19941_6_gram45_run0 := by decide +kernel

private theorem box19941_6_gram45_run : box19941_6_gram35_right.bind (run row19941Orientation.signs 3 0xb073708387b3) = box19941_6_gram45_run0 :=
  box19941_6_gram45_run0_eq

private def box19941_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram45_run0 0 0 4 11 (40359845613659) false).map Grid.toRows)
private def box19941_6_gram45_left : Option (Grid 12) := box19941_6_gram45_leftRows.map Grid.ofRows
private theorem box19941_6_gram45_left_eq : splitChild? row19941Orientation.signs box19941_6_gram45_run0 0 0 4 11 (40359845613659) false = box19941_6_gram45_left := by decide +kernel

private def box19941_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram45_run0 0 0 4 11 (40359845613659) true).map Grid.toRows)
private def box19941_6_gram45_right : Option (Grid 12) := box19941_6_gram45_rightRows.map Grid.ofRows
private theorem box19941_6_gram45_right_eq : splitChild? row19941Orientation.signs box19941_6_gram45_run0 0 0 4 11 (40359845613659) true = box19941_6_gram45_right := by decide +kernel

private theorem box19941_6_gram46_run : box19941_6_gram45_left.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram45_left :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram45_left

private def box19941_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram45_left 0 0 1 11 (52125635842167) false).map Grid.toRows)
private def box19941_6_gram46_left : Option (Grid 12) := box19941_6_gram46_leftRows.map Grid.ofRows
private theorem box19941_6_gram46_left_eq : splitChild? row19941Orientation.signs box19941_6_gram45_left 0 0 1 11 (52125635842167) false = box19941_6_gram46_left := by decide +kernel

private def box19941_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram45_left 0 0 1 11 (52125635842167) true).map Grid.toRows)
private def box19941_6_gram46_right : Option (Grid 12) := box19941_6_gram46_rightRows.map Grid.ofRows
private theorem box19941_6_gram46_right_eq : splitChild? row19941Orientation.signs box19941_6_gram45_left 0 0 1 11 (52125635842167) true = box19941_6_gram46_right := by decide +kernel

private def box19941_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram46_left.bind (run row19941Orientation.signs 7 0xb15353b1b310531050b1b051b031))).map Grid.toRows)
private def box19941_6_gram47_run0 : Option (Grid 12) := box19941_6_gram47_run0Rows.map Grid.ofRows
private theorem box19941_6_gram47_run0_eq : (box19941_6_gram46_left.bind (run row19941Orientation.signs 7 0xb15353b1b310531050b1b051b031)) = box19941_6_gram47_run0 := by decide +kernel

private theorem box19941_6_gram47_run : box19941_6_gram46_left.bind (run row19941Orientation.signs 7 0xb15353b1b310531050b1b051b031) = box19941_6_gram47_run0 :=
  box19941_6_gram47_run0_eq

def box19941_6_gram47 : Tree 12 := .close 7 0xb15353b1b310531050b1b051b031
private theorem box19941_6_gram47_checked : box19941_6_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram46_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram47_run (by decide +kernel)

private def box19941_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram46_right.bind (run row19941Orientation.signs 11 0xb0734351705175baa5b4b65274b154b1b251b051b731))).map Grid.toRows)
private def box19941_6_gram48_run0 : Option (Grid 12) := box19941_6_gram48_run0Rows.map Grid.ofRows
private theorem box19941_6_gram48_run0_eq : (box19941_6_gram46_right.bind (run row19941Orientation.signs 11 0xb0734351705175baa5b4b65274b154b1b251b051b731)) = box19941_6_gram48_run0 := by decide +kernel

private theorem box19941_6_gram48_run : box19941_6_gram46_right.bind (run row19941Orientation.signs 11 0xb0734351705175baa5b4b65274b154b1b251b051b731) = box19941_6_gram48_run0 :=
  box19941_6_gram48_run0_eq

private def box19941_6_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram48_run0 0 0 3 11 (-122720377213219) false).map Grid.toRows)
private def box19941_6_gram48_left : Option (Grid 12) := box19941_6_gram48_leftRows.map Grid.ofRows
private theorem box19941_6_gram48_left_eq : splitChild? row19941Orientation.signs box19941_6_gram48_run0 0 0 3 11 (-122720377213219) false = box19941_6_gram48_left := by decide +kernel

private def box19941_6_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram48_run0 0 0 3 11 (-122720377213219) true).map Grid.toRows)
private def box19941_6_gram48_right : Option (Grid 12) := box19941_6_gram48_rightRows.map Grid.ofRows
private theorem box19941_6_gram48_right_eq : splitChild? row19941Orientation.signs box19941_6_gram48_run0 0 0 3 11 (-122720377213219) true = box19941_6_gram48_right := by decide +kernel

private def box19941_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram48_left.bind (run row19941Orientation.signs 32 0x43104096907660b490849764b652605243b1b671b251904184b064b061b02150b73074306520431060b4918480b3605250b140b1b671b03184b0b73070b38173b07370b1708187b381b3b073b731))).map Grid.toRows)
private def box19941_6_gram49_run0 : Option (Grid 12) := box19941_6_gram49_run0Rows.map Grid.ofRows
private theorem box19941_6_gram49_run0_eq : (box19941_6_gram48_left.bind (run row19941Orientation.signs 32 0x43104096907660b490849764b652605243b1b671b251904184b064b061b02150b73074306520431060b4918480b3605250b140b1b671b03184b0b73070b38173b07370b1708187b381b3b073b731)) = box19941_6_gram49_run0 := by decide +kernel

private def box19941_6_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram49_run0.bind (run row19941Orientation.signs 7 0x43104096907660b490849764b652))).map Grid.toRows)
private def box19941_6_gram49_run32 : Option (Grid 12) := box19941_6_gram49_run32Rows.map Grid.ofRows
private theorem box19941_6_gram49_run32_eq : (box19941_6_gram49_run0.bind (run row19941Orientation.signs 7 0x43104096907660b490849764b652)) = box19941_6_gram49_run32 := by decide +kernel

private theorem box19941_6_gram49_run : box19941_6_gram48_left.bind (run row19941Orientation.signs 39 0x43104096907660b490849764b652605243b1b671b251904184b064b061b02150b73074306520431060b4918480b3605250b140b1b671b03184b0b73070b38173b07370b1708187b381b3b073b731) = box19941_6_gram49_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x43104096907660b490849764b652605243b1b671b251904184b064b061b02150b73074306520431060b4918480b3605250b140b1b671b03184b0b73070b38173b07370b1708187b381b3b073b731 box19941_6_gram49_run0_eq (box19941_6_gram49_run32_eq)

def box19941_6_gram49 : Tree 12 := .close 39 0x43104096907660b490849764b652605243b1b671b251904184b064b061b02150b73074306520431060b4918480b3605250b140b1b671b03184b0b73070b38173b07370b1708187b381b3b073b731
private theorem box19941_6_gram49_checked : box19941_6_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram48_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram49_run (by decide +kernel)

private def box19941_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram48_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_6_gram50_run0 : Option (Grid 12) := box19941_6_gram50_run0Rows.map Grid.ofRows
private theorem box19941_6_gram50_run0_eq : (box19941_6_gram48_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_6_gram50_run0 := by decide +kernel

private theorem box19941_6_gram50_run : box19941_6_gram48_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_6_gram50_run0 :=
  box19941_6_gram50_run0_eq

def box19941_6_gram50 : Tree 12 := .close 1 0xb031
private theorem box19941_6_gram50_checked : box19941_6_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram48_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram50_run (by decide +kernel)

def box19941_6_gram48 : Tree 12 := .split 11 0xb0734351705175baa5b4b65274b154b1b251b051b731 3 11 (-122720377213219) box19941_6_gram49 box19941_6_gram50
private theorem box19941_6_gram48_checked : box19941_6_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram46_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram48_run box19941_6_gram48_left_eq box19941_6_gram48_right_eq box19941_6_gram49_checked box19941_6_gram50_checked

def box19941_6_gram46 : Tree 12 := .split 0 0x0 1 11 (52125635842167) box19941_6_gram47 box19941_6_gram48
private theorem box19941_6_gram46_checked : box19941_6_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram45_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram46_run box19941_6_gram46_left_eq box19941_6_gram46_right_eq box19941_6_gram47_checked box19941_6_gram48_checked

private theorem box19941_6_gram51_run : box19941_6_gram45_right.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram45_right :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram45_right

private def box19941_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram45_right 0 0 1 11 (52125635842167) false).map Grid.toRows)
private def box19941_6_gram51_left : Option (Grid 12) := box19941_6_gram51_leftRows.map Grid.ofRows
private theorem box19941_6_gram51_left_eq : splitChild? row19941Orientation.signs box19941_6_gram45_right 0 0 1 11 (52125635842167) false = box19941_6_gram51_left := by decide +kernel

private def box19941_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram45_right 0 0 1 11 (52125635842167) true).map Grid.toRows)
private def box19941_6_gram51_right : Option (Grid 12) := box19941_6_gram51_rightRows.map Grid.ofRows
private theorem box19941_6_gram51_right_eq : splitChild? row19941Orientation.signs box19941_6_gram45_right 0 0 1 11 (52125635842167) true = box19941_6_gram51_right := by decide +kernel

private def box19941_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram51_left.bind (run row19941Orientation.signs 7 0xb15353b1b310531050b1b051b031))).map Grid.toRows)
private def box19941_6_gram52_run0 : Option (Grid 12) := box19941_6_gram52_run0Rows.map Grid.ofRows
private theorem box19941_6_gram52_run0_eq : (box19941_6_gram51_left.bind (run row19941Orientation.signs 7 0xb15353b1b310531050b1b051b031)) = box19941_6_gram52_run0 := by decide +kernel

private theorem box19941_6_gram52_run : box19941_6_gram51_left.bind (run row19941Orientation.signs 7 0xb15353b1b310531050b1b051b031) = box19941_6_gram52_run0 :=
  box19941_6_gram52_run0_eq

def box19941_6_gram52 : Tree 12 := .close 7 0xb15353b1b310531050b1b051b031
private theorem box19941_6_gram52_checked : box19941_6_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram51_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram52_run (by decide +kernel)

private def box19941_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram51_right.bind (run row19941Orientation.signs 30 0x6540652060b460526532b67164b061b0b7306320605250b140b1b671b031703171bab754b073705175ba74baa5b4a1b4b65274b154b1b251b051b731))).map Grid.toRows)
private def box19941_6_gram53_run0 : Option (Grid 12) := box19941_6_gram53_run0Rows.map Grid.ofRows
private theorem box19941_6_gram53_run0_eq : (box19941_6_gram51_right.bind (run row19941Orientation.signs 30 0x6540652060b460526532b67164b061b0b7306320605250b140b1b671b031703171bab754b073705175ba74baa5b4a1b4b65274b154b1b251b051b731)) = box19941_6_gram53_run0 := by decide +kernel

private theorem box19941_6_gram53_run : box19941_6_gram51_right.bind (run row19941Orientation.signs 30 0x6540652060b460526532b67164b061b0b7306320605250b140b1b671b031703171bab754b073705175ba74baa5b4a1b4b65274b154b1b251b051b731) = box19941_6_gram53_run0 :=
  box19941_6_gram53_run0_eq

def box19941_6_gram53 : Tree 12 := .close 30 0x6540652060b460526532b67164b061b0b7306320605250b140b1b671b031703171bab754b073705175ba74baa5b4a1b4b65274b154b1b251b051b731
private theorem box19941_6_gram53_checked : box19941_6_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram51_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram53_run (by decide +kernel)

def box19941_6_gram51 : Tree 12 := .split 0 0x0 1 11 (52125635842167) box19941_6_gram52 box19941_6_gram53
private theorem box19941_6_gram51_checked : box19941_6_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram45_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram51_run box19941_6_gram51_left_eq box19941_6_gram51_right_eq box19941_6_gram52_checked box19941_6_gram53_checked

def box19941_6_gram45 : Tree 12 := .split 3 0xb073708387b3 4 11 (40359845613659) box19941_6_gram46 box19941_6_gram51
private theorem box19941_6_gram45_checked : box19941_6_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram35_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram45_run box19941_6_gram45_left_eq box19941_6_gram45_right_eq box19941_6_gram46_checked box19941_6_gram51_checked

def box19941_6_gram35 : Tree 12 := .split 1 0xb731 3 11 (-134486167441727) box19941_6_gram36 box19941_6_gram45
private theorem box19941_6_gram35_checked : box19941_6_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram35_run box19941_6_gram35_left_eq box19941_6_gram35_right_eq box19941_6_gram36_checked box19941_6_gram45_checked

def box19941_6_gram17 : Tree 12 := .split 0 0x0 1 11 (40359845613659) box19941_6_gram18 box19941_6_gram35
theorem box19941_6_gram17_checked : box19941_6_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram17_run box19941_6_gram17_left_eq box19941_6_gram17_right_eq box19941_6_gram18_checked box19941_6_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
