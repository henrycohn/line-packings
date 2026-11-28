module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box03.Bounds

/-! # Gram checks for row 19941 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_3_gram18_run : box19941_3_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_3_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_3_gram4_right

private def box19941_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram4_right 0 0 4 11 (62544355963930) false).map Grid.toRows)
private def box19941_3_gram18_left : Option (Grid 12) := box19941_3_gram18_leftRows.map Grid.ofRows
private theorem box19941_3_gram18_left_eq : splitChild? row19941Orientation.signs box19941_3_gram4_right 0 0 4 11 (62544355963930) false = box19941_3_gram18_left := by decide +kernel

private def box19941_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram4_right 0 0 4 11 (62544355963930) true).map Grid.toRows)
private def box19941_3_gram18_right : Option (Grid 12) := box19941_3_gram18_rightRows.map Grid.ofRows
private theorem box19941_3_gram18_right_eq : splitChild? row19941Orientation.signs box19941_3_gram4_right 0 0 4 11 (62544355963930) true = box19941_3_gram18_right := by decide +kernel

private theorem box19941_3_gram19_run : box19941_3_gram18_left.bind (run row19941Orientation.signs 0 0x0) = box19941_3_gram18_left :=
  run_from_zero row19941Orientation.signs 0 box19941_3_gram18_left

private def box19941_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram18_left 0 0 3 11 (-133535555458156) false).map Grid.toRows)
private def box19941_3_gram19_left : Option (Grid 12) := box19941_3_gram19_leftRows.map Grid.ofRows
private theorem box19941_3_gram19_left_eq : splitChild? row19941Orientation.signs box19941_3_gram18_left 0 0 3 11 (-133535555458156) false = box19941_3_gram19_left := by decide +kernel

private def box19941_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram18_left 0 0 3 11 (-133535555458156) true).map Grid.toRows)
private def box19941_3_gram19_right : Option (Grid 12) := box19941_3_gram19_rightRows.map Grid.ofRows
private theorem box19941_3_gram19_right_eq : splitChild? row19941Orientation.signs box19941_3_gram18_left 0 0 3 11 (-133535555458156) true = box19941_3_gram19_right := by decide +kernel

private def box19941_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram19_left.bind (run row19941Orientation.signs 6 0xb0737083817393b887b3b731))).map Grid.toRows)
private def box19941_3_gram20_run0 : Option (Grid 12) := box19941_3_gram20_run0Rows.map Grid.ofRows
private theorem box19941_3_gram20_run0_eq : (box19941_3_gram19_left.bind (run row19941Orientation.signs 6 0xb0737083817393b887b3b731)) = box19941_3_gram20_run0 := by decide +kernel

private theorem box19941_3_gram20_run : box19941_3_gram19_left.bind (run row19941Orientation.signs 6 0xb0737083817393b887b3b731) = box19941_3_gram20_run0 :=
  box19941_3_gram20_run0_eq

private def box19941_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram20_run0 0 0 1 11 (38880622799189) false).map Grid.toRows)
private def box19941_3_gram20_left : Option (Grid 12) := box19941_3_gram20_leftRows.map Grid.ofRows
private theorem box19941_3_gram20_left_eq : splitChild? row19941Orientation.signs box19941_3_gram20_run0 0 0 1 11 (38880622799189) false = box19941_3_gram20_left := by decide +kernel

private def box19941_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram20_run0 0 0 1 11 (38880622799189) true).map Grid.toRows)
private def box19941_3_gram20_right : Option (Grid 12) := box19941_3_gram20_rightRows.map Grid.ofRows
private theorem box19941_3_gram20_right_eq : splitChild? row19941Orientation.signs box19941_3_gram20_run0 0 0 1 11 (38880622799189) true = box19941_3_gram20_right := by decide +kernel

private def box19941_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram20_left.bind (run row19941Orientation.signs 5 0xb65285b1b251b731b031))).map Grid.toRows)
private def box19941_3_gram21_run0 : Option (Grid 12) := box19941_3_gram21_run0Rows.map Grid.ofRows
private theorem box19941_3_gram21_run0_eq : (box19941_3_gram20_left.bind (run row19941Orientation.signs 5 0xb65285b1b251b731b031)) = box19941_3_gram21_run0 := by decide +kernel

private theorem box19941_3_gram21_run : box19941_3_gram20_left.bind (run row19941Orientation.signs 5 0xb65285b1b251b731b031) = box19941_3_gram21_run0 :=
  box19941_3_gram21_run0_eq

private def box19941_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram21_run0 0 0 4 11 (38880622799189) false).map Grid.toRows)
private def box19941_3_gram21_left : Option (Grid 12) := box19941_3_gram21_leftRows.map Grid.ofRows
private theorem box19941_3_gram21_left_eq : splitChild? row19941Orientation.signs box19941_3_gram21_run0 0 0 4 11 (38880622799189) false = box19941_3_gram21_left := by decide +kernel

private def box19941_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram21_run0 0 0 4 11 (38880622799189) true).map Grid.toRows)
private def box19941_3_gram21_right : Option (Grid 12) := box19941_3_gram21_rightRows.map Grid.ofRows
private theorem box19941_3_gram21_right_eq : splitChild? row19941Orientation.signs box19941_3_gram21_run0 0 0 4 11 (38880622799189) true = box19941_3_gram21_right := by decide +kernel

private def box19941_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram21_left.bind (run row19941Orientation.signs 2 0x437174b1))).map Grid.toRows)
private def box19941_3_gram22_run0 : Option (Grid 12) := box19941_3_gram22_run0Rows.map Grid.ofRows
private theorem box19941_3_gram22_run0_eq : (box19941_3_gram21_left.bind (run row19941Orientation.signs 2 0x437174b1)) = box19941_3_gram22_run0 := by decide +kernel

private theorem box19941_3_gram22_run : box19941_3_gram21_left.bind (run row19941Orientation.signs 2 0x437174b1) = box19941_3_gram22_run0 :=
  box19941_3_gram22_run0_eq

private def box19941_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram22_run0 0 0 1 11 (27048756216818) false).map Grid.toRows)
private def box19941_3_gram22_left : Option (Grid 12) := box19941_3_gram22_leftRows.map Grid.ofRows
private theorem box19941_3_gram22_left_eq : splitChild? row19941Orientation.signs box19941_3_gram22_run0 0 0 1 11 (27048756216818) false = box19941_3_gram22_left := by decide +kernel

private def box19941_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram22_run0 0 0 1 11 (27048756216818) true).map Grid.toRows)
private def box19941_3_gram22_right : Option (Grid 12) := box19941_3_gram22_rightRows.map Grid.ofRows
private theorem box19941_3_gram22_right_eq : splitChild? row19941Orientation.signs box19941_3_gram22_run0 0 0 1 11 (27048756216818) true = box19941_3_gram22_right := by decide +kernel

private def box19941_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram22_left.bind (run row19941Orientation.signs 22 0x849084308094908390626032324093b84296b943924384b064b093b84253b94354b143b142b140b1b671b031))).map Grid.toRows)
private def box19941_3_gram23_run0 : Option (Grid 12) := box19941_3_gram23_run0Rows.map Grid.ofRows
private theorem box19941_3_gram23_run0_eq : (box19941_3_gram22_left.bind (run row19941Orientation.signs 22 0x849084308094908390626032324093b84296b943924384b064b093b84253b94354b143b142b140b1b671b031)) = box19941_3_gram23_run0 := by decide +kernel

private theorem box19941_3_gram23_run : box19941_3_gram22_left.bind (run row19941Orientation.signs 22 0x849084308094908390626032324093b84296b943924384b064b093b84253b94354b143b142b140b1b671b031) = box19941_3_gram23_run0 :=
  box19941_3_gram23_run0_eq

def box19941_3_gram23 : Tree 12 := .close 22 0x849084308094908390626032324093b84296b943924384b064b093b84253b94354b143b142b140b1b671b031
private theorem box19941_3_gram23_checked : box19941_3_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram23_run (by decide +kernel)

private def box19941_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram22_right.bind (run row19941Orientation.signs 16 0x5341605243b1b671435184b06120431060b450b454b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_3_gram24_run0 : Option (Grid 12) := box19941_3_gram24_run0Rows.map Grid.ofRows
private theorem box19941_3_gram24_run0_eq : (box19941_3_gram22_right.bind (run row19941Orientation.signs 16 0x5341605243b1b671435184b06120431060b450b454b140b1b671b051b731b031)) = box19941_3_gram24_run0 := by decide +kernel

private theorem box19941_3_gram24_run : box19941_3_gram22_right.bind (run row19941Orientation.signs 16 0x5341605243b1b671435184b06120431060b450b454b140b1b671b051b731b031) = box19941_3_gram24_run0 :=
  box19941_3_gram24_run0_eq

private def box19941_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram24_run0 0 0 3 11 (-145367422040527) false).map Grid.toRows)
private def box19941_3_gram24_left : Option (Grid 12) := box19941_3_gram24_leftRows.map Grid.ofRows
private theorem box19941_3_gram24_left_eq : splitChild? row19941Orientation.signs box19941_3_gram24_run0 0 0 3 11 (-145367422040527) false = box19941_3_gram24_left := by decide +kernel

private def box19941_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram24_run0 0 0 3 11 (-145367422040527) true).map Grid.toRows)
private def box19941_3_gram24_right : Option (Grid 12) := box19941_3_gram24_rightRows.map Grid.ofRows
private theorem box19941_3_gram24_right_eq : splitChild? row19941Orientation.signs box19941_3_gram24_run0 0 0 3 11 (-145367422040527) true = box19941_3_gram24_right := by decide +kernel

private def box19941_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram24_left.bind (run row19941Orientation.signs 11 0xb680b64060b48694605250b1b671b731b03164b06120))).map Grid.toRows)
private def box19941_3_gram25_run0 : Option (Grid 12) := box19941_3_gram25_run0Rows.map Grid.ofRows
private theorem box19941_3_gram25_run0_eq : (box19941_3_gram24_left.bind (run row19941Orientation.signs 11 0xb680b64060b48694605250b1b671b731b03164b06120)) = box19941_3_gram25_run0 := by decide +kernel

private theorem box19941_3_gram25_run : box19941_3_gram24_left.bind (run row19941Orientation.signs 11 0xb680b64060b48694605250b1b671b731b03164b06120) = box19941_3_gram25_run0 :=
  box19941_3_gram25_run0_eq

def box19941_3_gram25 : Tree 12 := .close 11 0xb680b64060b48694605250b1b671b731b03164b06120
private theorem box19941_3_gram25_checked : box19941_3_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram25_run (by decide +kernel)

private def box19941_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram24_right.bind (run row19941Orientation.signs 28 0x409390626052653260b150b1b67163519231903161b02130321093b861b450b4918481b32153b943b65243b140b1b671b251b03164b06120))).map Grid.toRows)
private def box19941_3_gram26_run0 : Option (Grid 12) := box19941_3_gram26_run0Rows.map Grid.ofRows
private theorem box19941_3_gram26_run0_eq : (box19941_3_gram24_right.bind (run row19941Orientation.signs 28 0x409390626052653260b150b1b67163519231903161b02130321093b861b450b4918481b32153b943b65243b140b1b671b251b03164b06120)) = box19941_3_gram26_run0 := by decide +kernel

private theorem box19941_3_gram26_run : box19941_3_gram24_right.bind (run row19941Orientation.signs 28 0x409390626052653260b150b1b67163519231903161b02130321093b861b450b4918481b32153b943b65243b140b1b671b251b03164b06120) = box19941_3_gram26_run0 :=
  box19941_3_gram26_run0_eq

def box19941_3_gram26 : Tree 12 := .close 28 0x409390626052653260b150b1b67163519231903161b02130321093b861b450b4918481b32153b943b65243b140b1b671b251b03164b06120
private theorem box19941_3_gram26_checked : box19941_3_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram26_run (by decide +kernel)

def box19941_3_gram24 : Tree 12 := .split 16 0x5341605243b1b671435184b06120431060b450b454b140b1b671b051b731b031 3 11 (-145367422040527) box19941_3_gram25 box19941_3_gram26
private theorem box19941_3_gram24_checked : box19941_3_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram22_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram24_run box19941_3_gram24_left_eq box19941_3_gram24_right_eq box19941_3_gram25_checked box19941_3_gram26_checked

def box19941_3_gram22 : Tree 12 := .split 2 0x437174b1 1 11 (27048756216818) box19941_3_gram23 box19941_3_gram24
private theorem box19941_3_gram22_checked : box19941_3_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram21_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram22_run box19941_3_gram22_left_eq box19941_3_gram22_right_eq box19941_3_gram23_checked box19941_3_gram24_checked

private def box19941_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram21_right.bind (run row19941Orientation.signs 32 0x43b88496869464b1b6716498849686758694645361536152653284b085b7637587b3b0736532637543b170b140b175ba43b7b073a5b174b1b7a1a1b4b7a474b154b1))).map Grid.toRows)
private def box19941_3_gram27_run0 : Option (Grid 12) := box19941_3_gram27_run0Rows.map Grid.ofRows
private theorem box19941_3_gram27_run0_eq : (box19941_3_gram21_right.bind (run row19941Orientation.signs 32 0x43b88496869464b1b6716498849686758694645361536152653284b085b7637587b3b0736532637543b170b140b175ba43b7b073a5b174b1b7a1a1b4b7a474b154b1)) = box19941_3_gram27_run0 := by decide +kernel

private def box19941_3_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram27_run0.bind (run row19941Orientation.signs 1 0x43b8))).map Grid.toRows)
private def box19941_3_gram27_run32 : Option (Grid 12) := box19941_3_gram27_run32Rows.map Grid.ofRows
private theorem box19941_3_gram27_run32_eq : (box19941_3_gram27_run0.bind (run row19941Orientation.signs 1 0x43b8)) = box19941_3_gram27_run32 := by decide +kernel

private theorem box19941_3_gram27_run : box19941_3_gram21_right.bind (run row19941Orientation.signs 33 0x43b88496869464b1b6716498849686758694645361536152653284b085b7637587b3b0736532637543b170b140b175ba43b7b073a5b174b1b7a1a1b4b7a474b154b1) = box19941_3_gram27_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x43b88496869464b1b6716498849686758694645361536152653284b085b7637587b3b0736532637543b170b140b175ba43b7b073a5b174b1b7a1a1b4b7a474b154b1 box19941_3_gram27_run0_eq (box19941_3_gram27_run32_eq)

def box19941_3_gram27 : Tree 12 := .close 33 0x43b88496869464b1b6716498849686758694645361536152653284b085b7637587b3b0736532637543b170b140b175ba43b7b073a5b174b1b7a1a1b4b7a474b154b1
private theorem box19941_3_gram27_checked : box19941_3_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram27_run (by decide +kernel)

def box19941_3_gram21 : Tree 12 := .split 5 0xb65285b1b251b731b031 4 11 (38880622799189) box19941_3_gram22 box19941_3_gram27
private theorem box19941_3_gram21_checked : box19941_3_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram21_run box19941_3_gram21_left_eq box19941_3_gram21_right_eq box19941_3_gram22_checked box19941_3_gram27_checked

private def box19941_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram20_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_3_gram28_run0 : Option (Grid 12) := box19941_3_gram28_run0Rows.map Grid.ofRows
private theorem box19941_3_gram28_run0_eq : (box19941_3_gram20_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_3_gram28_run0 := by decide +kernel

private theorem box19941_3_gram28_run : box19941_3_gram20_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_3_gram28_run0 :=
  box19941_3_gram28_run0_eq

private def box19941_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram28_run0 0 0 4 11 (38880622799189) false).map Grid.toRows)
private def box19941_3_gram28_left : Option (Grid 12) := box19941_3_gram28_leftRows.map Grid.ofRows
private theorem box19941_3_gram28_left_eq : splitChild? row19941Orientation.signs box19941_3_gram28_run0 0 0 4 11 (38880622799189) false = box19941_3_gram28_left := by decide +kernel

private def box19941_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram28_run0 0 0 4 11 (38880622799189) true).map Grid.toRows)
private def box19941_3_gram28_right : Option (Grid 12) := box19941_3_gram28_rightRows.map Grid.ofRows
private theorem box19941_3_gram28_right_eq : splitChild? row19941Orientation.signs box19941_3_gram28_run0 0 0 4 11 (38880622799189) true = box19941_3_gram28_right := by decide +kernel

private def box19941_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram28_left.bind (run row19941Orientation.signs 5 0xb073705175baa5b454b1))).map Grid.toRows)
private def box19941_3_gram29_run0 : Option (Grid 12) := box19941_3_gram29_run0Rows.map Grid.ofRows
private theorem box19941_3_gram29_run0_eq : (box19941_3_gram28_left.bind (run row19941Orientation.signs 5 0xb073705175baa5b454b1)) = box19941_3_gram29_run0 := by decide +kernel

private theorem box19941_3_gram29_run : box19941_3_gram28_left.bind (run row19941Orientation.signs 5 0xb073705175baa5b454b1) = box19941_3_gram29_run0 :=
  box19941_3_gram29_run0_eq

private def box19941_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram29_run0 0 0 1 11 (50712489381559) false).map Grid.toRows)
private def box19941_3_gram29_left : Option (Grid 12) := box19941_3_gram29_leftRows.map Grid.ofRows
private theorem box19941_3_gram29_left_eq : splitChild? row19941Orientation.signs box19941_3_gram29_run0 0 0 1 11 (50712489381559) false = box19941_3_gram29_left := by decide +kernel

private def box19941_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram29_run0 0 0 1 11 (50712489381559) true).map Grid.toRows)
private def box19941_3_gram29_right : Option (Grid 12) := box19941_3_gram29_rightRows.map Grid.ofRows
private theorem box19941_3_gram29_right_eq : splitChild? row19941Orientation.signs box19941_3_gram29_run0 0 0 1 11 (50712489381559) true = box19941_3_gram29_right := by decide +kernel

private def box19941_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram29_left.bind (run row19941Orientation.signs 22 0x869464b161b4b671612060b464b16532b67184b063206120605250b140b1b073b65254b170b1b251b051b731))).map Grid.toRows)
private def box19941_3_gram30_run0 : Option (Grid 12) := box19941_3_gram30_run0Rows.map Grid.ofRows
private theorem box19941_3_gram30_run0_eq : (box19941_3_gram29_left.bind (run row19941Orientation.signs 22 0x869464b161b4b671612060b464b16532b67184b063206120605250b140b1b073b65254b170b1b251b051b731)) = box19941_3_gram30_run0 := by decide +kernel

private theorem box19941_3_gram30_run : box19941_3_gram29_left.bind (run row19941Orientation.signs 22 0x869464b161b4b671612060b464b16532b67184b063206120605250b140b1b073b65254b170b1b251b051b731) = box19941_3_gram30_run0 :=
  box19941_3_gram30_run0_eq

private def box19941_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram30_run0 0 0 3 11 (-145367422040527) false).map Grid.toRows)
private def box19941_3_gram30_left : Option (Grid 12) := box19941_3_gram30_leftRows.map Grid.ofRows
private theorem box19941_3_gram30_left_eq : splitChild? row19941Orientation.signs box19941_3_gram30_run0 0 0 3 11 (-145367422040527) false = box19941_3_gram30_left := by decide +kernel

private def box19941_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram30_run0 0 0 3 11 (-145367422040527) true).map Grid.toRows)
private def box19941_3_gram30_right : Option (Grid 12) := box19941_3_gram30_rightRows.map Grid.ofRows
private theorem box19941_3_gram30_right_eq : splitChild? row19941Orientation.signs box19941_3_gram30_run0 0 0 3 11 (-145367422040527) true = box19941_3_gram30_right := by decide +kernel

private def box19941_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram30_left.bind (run row19941Orientation.signs 21 0x8094906260b1b67192319031b68091848173605250b140b184b093b861b487b381b3b073b671b731b031))).map Grid.toRows)
private def box19941_3_gram31_run0 : Option (Grid 12) := box19941_3_gram31_run0Rows.map Grid.ofRows
private theorem box19941_3_gram31_run0_eq : (box19941_3_gram30_left.bind (run row19941Orientation.signs 21 0x8094906260b1b67192319031b68091848173605250b140b184b093b861b487b381b3b073b671b731b031)) = box19941_3_gram31_run0 := by decide +kernel

private theorem box19941_3_gram31_run : box19941_3_gram30_left.bind (run row19941Orientation.signs 21 0x8094906260b1b67192319031b68091848173605250b140b184b093b861b487b381b3b073b671b731b031) = box19941_3_gram31_run0 :=
  box19941_3_gram31_run0_eq

def box19941_3_gram31 : Tree 12 := .close 21 0x8094906260b1b67192319031b68091848173605250b140b184b093b861b487b381b3b073b671b731b031
private theorem box19941_3_gram31_checked : box19941_3_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram30_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram31_run (by decide +kernel)

private def box19941_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram30_right.bind (run row19941Orientation.signs 10 0x6532635161b0b680654060b4605250b140b1b031))).map Grid.toRows)
private def box19941_3_gram32_run0 : Option (Grid 12) := box19941_3_gram32_run0Rows.map Grid.ofRows
private theorem box19941_3_gram32_run0_eq : (box19941_3_gram30_right.bind (run row19941Orientation.signs 10 0x6532635161b0b680654060b4605250b140b1b031)) = box19941_3_gram32_run0 := by decide +kernel

private theorem box19941_3_gram32_run : box19941_3_gram30_right.bind (run row19941Orientation.signs 10 0x6532635161b0b680654060b4605250b140b1b031) = box19941_3_gram32_run0 :=
  box19941_3_gram32_run0_eq

def box19941_3_gram32 : Tree 12 := .close 10 0x6532635161b0b680654060b4605250b140b1b031
private theorem box19941_3_gram32_checked : box19941_3_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram30_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram32_run (by decide +kernel)

def box19941_3_gram30 : Tree 12 := .split 22 0x869464b161b4b671612060b464b16532b67184b063206120605250b140b1b073b65254b170b1b251b051b731 3 11 (-145367422040527) box19941_3_gram31 box19941_3_gram32
private theorem box19941_3_gram30_checked : box19941_3_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram29_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram30_run box19941_3_gram30_left_eq box19941_3_gram30_right_eq box19941_3_gram31_checked box19941_3_gram32_checked

private def box19941_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram29_right.bind (run row19941Orientation.signs 23 0x869464b1b67161b4612060b4b671612061b460b464b1605250b140b184b0b073b65270b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_3_gram33_run0 : Option (Grid 12) := box19941_3_gram33_run0Rows.map Grid.ofRows
private theorem box19941_3_gram33_run0_eq : (box19941_3_gram29_right.bind (run row19941Orientation.signs 23 0x869464b1b67161b4612060b4b671612061b460b464b1605250b140b184b0b073b65270b140b1b671b251b051b731)) = box19941_3_gram33_run0 := by decide +kernel

private theorem box19941_3_gram33_run : box19941_3_gram29_right.bind (run row19941Orientation.signs 23 0x869464b1b67161b4612060b4b671612061b460b464b1605250b140b184b0b073b65270b140b1b671b251b051b731) = box19941_3_gram33_run0 :=
  box19941_3_gram33_run0_eq

private def box19941_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram33_run0 0 0 3 11 (-145367422040527) false).map Grid.toRows)
private def box19941_3_gram33_left : Option (Grid 12) := box19941_3_gram33_leftRows.map Grid.ofRows
private theorem box19941_3_gram33_left_eq : splitChild? row19941Orientation.signs box19941_3_gram33_run0 0 0 3 11 (-145367422040527) false = box19941_3_gram33_left := by decide +kernel

private def box19941_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram33_run0 0 0 3 11 (-145367422040527) true).map Grid.toRows)
private def box19941_3_gram33_right : Option (Grid 12) := box19941_3_gram33_rightRows.map Grid.ofRows
private theorem box19941_3_gram33_right_eq : splitChild? row19941Orientation.signs box19941_3_gram33_run0 0 0 3 11 (-145367422040527) true = box19941_3_gram33_right := by decide +kernel

private def box19941_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram33_left.bind (run row19941Orientation.signs 23 0x40988496869480949062605250b140b186719231903184b064b093b861b460b4918487b381b3b073b671b731b031))).map Grid.toRows)
private def box19941_3_gram34_run0 : Option (Grid 12) := box19941_3_gram34_run0Rows.map Grid.ofRows
private theorem box19941_3_gram34_run0_eq : (box19941_3_gram33_left.bind (run row19941Orientation.signs 23 0x40988496869480949062605250b140b186719231903184b064b093b861b460b4918487b381b3b073b671b731b031)) = box19941_3_gram34_run0 := by decide +kernel

private theorem box19941_3_gram34_run : box19941_3_gram33_left.bind (run row19941Orientation.signs 23 0x40988496869480949062605250b140b186719231903184b064b093b861b460b4918487b381b3b073b671b731b031) = box19941_3_gram34_run0 :=
  box19941_3_gram34_run0_eq

def box19941_3_gram34 : Tree 12 := .close 23 0x40988496869480949062605250b140b186719231903184b064b093b861b460b4918487b381b3b073b671b731b031
private theorem box19941_3_gram34_checked : box19941_3_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram33_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram34_run (by decide +kernel)

private def box19941_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram33_right.bind (run row19941Orientation.signs 28 0x4098849686948094906286719231903184b064b061b0b68061b460b48694918471838173605250b140b184b064b0b68060b487b381b3b073))).map Grid.toRows)
private def box19941_3_gram35_run0 : Option (Grid 12) := box19941_3_gram35_run0Rows.map Grid.ofRows
private theorem box19941_3_gram35_run0_eq : (box19941_3_gram33_right.bind (run row19941Orientation.signs 28 0x4098849686948094906286719231903184b064b061b0b68061b460b48694918471838173605250b140b184b064b0b68060b487b381b3b073)) = box19941_3_gram35_run0 := by decide +kernel

private theorem box19941_3_gram35_run : box19941_3_gram33_right.bind (run row19941Orientation.signs 28 0x4098849686948094906286719231903184b064b061b0b68061b460b48694918471838173605250b140b184b064b0b68060b487b381b3b073) = box19941_3_gram35_run0 :=
  box19941_3_gram35_run0_eq

def box19941_3_gram35 : Tree 12 := .close 28 0x4098849686948094906286719231903184b064b061b0b68061b460b48694918471838173605250b140b184b064b0b68060b487b381b3b073
private theorem box19941_3_gram35_checked : box19941_3_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram35_run (by decide +kernel)

def box19941_3_gram33 : Tree 12 := .split 23 0x869464b1b67161b4612060b4b671612061b460b464b1605250b140b184b0b073b65270b140b1b671b251b051b731 3 11 (-145367422040527) box19941_3_gram34 box19941_3_gram35
private theorem box19941_3_gram33_checked : box19941_3_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram29_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram33_run box19941_3_gram33_left_eq box19941_3_gram33_right_eq box19941_3_gram34_checked box19941_3_gram35_checked

def box19941_3_gram29 : Tree 12 := .split 5 0xb073705175baa5b454b1 1 11 (50712489381559) box19941_3_gram30 box19941_3_gram33
private theorem box19941_3_gram29_checked : box19941_3_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram28_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram29_run box19941_3_gram29_left_eq box19941_3_gram29_right_eq box19941_3_gram30_checked box19941_3_gram33_checked

private def box19941_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram28_right.bind (run row19941Orientation.signs 17 0xb47174bab1a7b7a474b1b74174ba71bab7a474b1b74174bab7a4b74174baa1b474b1))).map Grid.toRows)
private def box19941_3_gram36_run0 : Option (Grid 12) := box19941_3_gram36_run0Rows.map Grid.ofRows
private theorem box19941_3_gram36_run0_eq : (box19941_3_gram28_right.bind (run row19941Orientation.signs 17 0xb47174bab1a7b7a474b1b74174ba71bab7a474b1b74174bab7a4b74174baa1b474b1)) = box19941_3_gram36_run0 := by decide +kernel

private theorem box19941_3_gram36_run : box19941_3_gram28_right.bind (run row19941Orientation.signs 17 0xb47174bab1a7b7a474b1b74174ba71bab7a474b1b74174bab7a4b74174baa1b474b1) = box19941_3_gram36_run0 :=
  box19941_3_gram36_run0_eq

def box19941_3_gram36 : Tree 12 := .close 17 0xb47174bab1a7b7a474b1b74174ba71bab7a474b1b74174bab7a4b74174baa1b474b1
private theorem box19941_3_gram36_checked : box19941_3_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram36_run (by decide +kernel)

def box19941_3_gram28 : Tree 12 := .split 1 0xb731 4 11 (38880622799189) box19941_3_gram29 box19941_3_gram36
private theorem box19941_3_gram28_checked : box19941_3_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram20_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram28_run box19941_3_gram28_left_eq box19941_3_gram28_right_eq box19941_3_gram29_checked box19941_3_gram36_checked

def box19941_3_gram20 : Tree 12 := .split 6 0xb0737083817393b887b3b731 1 11 (38880622799189) box19941_3_gram21 box19941_3_gram28
private theorem box19941_3_gram20_checked : box19941_3_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram20_run box19941_3_gram20_left_eq box19941_3_gram20_right_eq box19941_3_gram21_checked box19941_3_gram28_checked

private def box19941_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram19_right.bind (run row19941Orientation.signs 3 0xb073708387b3))).map Grid.toRows)
private def box19941_3_gram37_run0 : Option (Grid 12) := box19941_3_gram37_run0Rows.map Grid.ofRows
private theorem box19941_3_gram37_run0_eq : (box19941_3_gram19_right.bind (run row19941Orientation.signs 3 0xb073708387b3)) = box19941_3_gram37_run0 := by decide +kernel

private theorem box19941_3_gram37_run : box19941_3_gram19_right.bind (run row19941Orientation.signs 3 0xb073708387b3) = box19941_3_gram37_run0 :=
  box19941_3_gram37_run0_eq

private def box19941_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram37_run0 0 0 1 11 (38880622799189) false).map Grid.toRows)
private def box19941_3_gram37_left : Option (Grid 12) := box19941_3_gram37_leftRows.map Grid.ofRows
private theorem box19941_3_gram37_left_eq : splitChild? row19941Orientation.signs box19941_3_gram37_run0 0 0 1 11 (38880622799189) false = box19941_3_gram37_left := by decide +kernel

private def box19941_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram37_run0 0 0 1 11 (38880622799189) true).map Grid.toRows)
private def box19941_3_gram37_right : Option (Grid 12) := box19941_3_gram37_rightRows.map Grid.ofRows
private theorem box19941_3_gram37_right_eq : splitChild? row19941Orientation.signs box19941_3_gram37_run0 0 0 1 11 (38880622799189) true = box19941_3_gram37_right := by decide +kernel

private def box19941_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram37_left.bind (run row19941Orientation.signs 15 0x40b1b652b052b210b05242b1b210b052437181b0b210b05274b1b231b031))).map Grid.toRows)
private def box19941_3_gram38_run0 : Option (Grid 12) := box19941_3_gram38_run0Rows.map Grid.ofRows
private theorem box19941_3_gram38_run0_eq : (box19941_3_gram37_left.bind (run row19941Orientation.signs 15 0x40b1b652b052b210b05242b1b210b052437181b0b210b05274b1b231b031)) = box19941_3_gram38_run0 := by decide +kernel

private theorem box19941_3_gram38_run : box19941_3_gram37_left.bind (run row19941Orientation.signs 15 0x40b1b652b052b210b05242b1b210b052437181b0b210b05274b1b231b031) = box19941_3_gram38_run0 :=
  box19941_3_gram38_run0_eq

private def box19941_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram38_run0 0 0 4 11 (38880622799189) false).map Grid.toRows)
private def box19941_3_gram38_left : Option (Grid 12) := box19941_3_gram38_leftRows.map Grid.ofRows
private theorem box19941_3_gram38_left_eq : splitChild? row19941Orientation.signs box19941_3_gram38_run0 0 0 4 11 (38880622799189) false = box19941_3_gram38_left := by decide +kernel

private def box19941_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram38_run0 0 0 4 11 (38880622799189) true).map Grid.toRows)
private def box19941_3_gram38_right : Option (Grid 12) := box19941_3_gram38_rightRows.map Grid.ofRows
private theorem box19941_3_gram38_right_eq : splitChild? row19941Orientation.signs box19941_3_gram38_run0 0 0 4 11 (38880622799189) true = box19941_3_gram38_right := by decide +kernel

private def box19941_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram38_left.bind (run row19941Orientation.signs 7 0x605250b4543154b143b142b140b1))).map Grid.toRows)
private def box19941_3_gram39_run0 : Option (Grid 12) := box19941_3_gram39_run0Rows.map Grid.ofRows
private theorem box19941_3_gram39_run0_eq : (box19941_3_gram38_left.bind (run row19941Orientation.signs 7 0x605250b4543154b143b142b140b1)) = box19941_3_gram39_run0 := by decide +kernel

private theorem box19941_3_gram39_run : box19941_3_gram38_left.bind (run row19941Orientation.signs 7 0x605250b4543154b143b142b140b1) = box19941_3_gram39_run0 :=
  box19941_3_gram39_run0_eq

private def box19941_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram39_run0 0 0 3 11 (-121703688875785) false).map Grid.toRows)
private def box19941_3_gram39_left : Option (Grid 12) := box19941_3_gram39_leftRows.map Grid.ofRows
private theorem box19941_3_gram39_left_eq : splitChild? row19941Orientation.signs box19941_3_gram39_run0 0 0 3 11 (-121703688875785) false = box19941_3_gram39_left := by decide +kernel

private def box19941_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram39_run0 0 0 3 11 (-121703688875785) true).map Grid.toRows)
private def box19941_3_gram39_right : Option (Grid 12) := box19941_3_gram39_rightRows.map Grid.ofRows
private theorem box19941_3_gram39_right_eq : splitChild? row19941Orientation.signs box19941_3_gram39_run0 0 0 3 11 (-121703688875785) true = box19941_3_gram39_right := by decide +kernel

private def box19941_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram39_left.bind (run row19941Orientation.signs 18 0x2096609440939043906293b89083b943924393b8b94364b093b84253b94343b1b671b731))).map Grid.toRows)
private def box19941_3_gram40_run0 : Option (Grid 12) := box19941_3_gram40_run0Rows.map Grid.ofRows
private theorem box19941_3_gram40_run0_eq : (box19941_3_gram39_left.bind (run row19941Orientation.signs 18 0x2096609440939043906293b89083b943924393b8b94364b093b84253b94343b1b671b731)) = box19941_3_gram40_run0 := by decide +kernel

private theorem box19941_3_gram40_run : box19941_3_gram39_left.bind (run row19941Orientation.signs 18 0x2096609440939043906293b89083b943924393b8b94364b093b84253b94343b1b671b731) = box19941_3_gram40_run0 :=
  box19941_3_gram40_run0_eq

def box19941_3_gram40 : Tree 12 := .close 18 0x2096609440939043906293b89083b943924393b8b94364b093b84253b94343b1b671b731
private theorem box19941_3_gram40_checked : box19941_3_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram39_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram40_run (by decide +kernel)

private def box19941_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram39_right.bind (run row19941Orientation.signs 3 0x10b3b052b253))).map Grid.toRows)
private def box19941_3_gram41_run0 : Option (Grid 12) := box19941_3_gram41_run0Rows.map Grid.ofRows
private theorem box19941_3_gram41_run0_eq : (box19941_3_gram39_right.bind (run row19941Orientation.signs 3 0x10b3b052b253)) = box19941_3_gram41_run0 := by decide +kernel

private theorem box19941_3_gram41_run : box19941_3_gram39_right.bind (run row19941Orientation.signs 3 0x10b3b052b253) = box19941_3_gram41_run0 :=
  box19941_3_gram41_run0_eq

def box19941_3_gram41 : Tree 12 := .close 3 0x10b3b052b253
private theorem box19941_3_gram41_checked : box19941_3_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram39_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram41_run (by decide +kernel)

def box19941_3_gram39 : Tree 12 := .split 7 0x605250b4543154b143b142b140b1 3 11 (-121703688875785) box19941_3_gram40 box19941_3_gram41
private theorem box19941_3_gram39_checked : box19941_3_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram38_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram39_run box19941_3_gram39_left_eq box19941_3_gram39_right_eq box19941_3_gram40_checked box19941_3_gram41_checked

private def box19941_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram38_right.bind (run row19941Orientation.signs 6 0xb7a1a5b4a1b4b7a474b154b1))).map Grid.toRows)
private def box19941_3_gram42_run0 : Option (Grid 12) := box19941_3_gram42_run0Rows.map Grid.ofRows
private theorem box19941_3_gram42_run0_eq : (box19941_3_gram38_right.bind (run row19941Orientation.signs 6 0xb7a1a5b4a1b4b7a474b154b1)) = box19941_3_gram42_run0 := by decide +kernel

private theorem box19941_3_gram42_run : box19941_3_gram38_right.bind (run row19941Orientation.signs 6 0xb7a1a5b4a1b4b7a474b154b1) = box19941_3_gram42_run0 :=
  box19941_3_gram42_run0_eq

private def box19941_3_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram42_run0 0 0 3 11 (-121703688875785) false).map Grid.toRows)
private def box19941_3_gram42_left : Option (Grid 12) := box19941_3_gram42_leftRows.map Grid.ofRows
private theorem box19941_3_gram42_left_eq : splitChild? row19941Orientation.signs box19941_3_gram42_run0 0 0 3 11 (-121703688875785) false = box19941_3_gram42_left := by decide +kernel

private def box19941_3_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram42_run0 0 0 3 11 (-121703688875785) true).map Grid.toRows)
private def box19941_3_gram42_right : Option (Grid 12) := box19941_3_gram42_rightRows.map Grid.ofRows
private theorem box19941_3_gram42_right_eq : splitChild? row19941Orientation.signs box19941_3_gram42_run0 0 0 3 11 (-121703688875785) true = box19941_3_gram42_right := by decide +kernel

private def box19941_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram42_left.bind (run row19941Orientation.signs 32 0x86418460864064206498849686758694426364536043615265328541649884968675637586946453653285416498849686756375869464536532649886756375869464536532637565326375653275ba637587b36532b7a1637571b36532b7a175ba637571b34253b7a18541543175ba84b381b371b343b1b731))).map Grid.toRows)
private def box19941_3_gram43_run0 : Option (Grid 12) := box19941_3_gram43_run0Rows.map Grid.ofRows
private theorem box19941_3_gram43_run0_eq : (box19941_3_gram42_left.bind (run row19941Orientation.signs 32 0x86418460864064206498849686758694426364536043615265328541649884968675637586946453653285416498849686756375869464536532649886756375869464536532637565326375653275ba637587b36532b7a1637571b36532b7a175ba637571b34253b7a18541543175ba84b381b371b343b1b731)) = box19941_3_gram43_run0 := by decide +kernel

private def box19941_3_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram43_run0.bind (run row19941Orientation.signs 29 0x86418460864064206498849686758694426364536043615265328541649884968675637586946453653285416498849686756375869464536532))).map Grid.toRows)
private def box19941_3_gram43_run32 : Option (Grid 12) := box19941_3_gram43_run32Rows.map Grid.ofRows
private theorem box19941_3_gram43_run32_eq : (box19941_3_gram43_run0.bind (run row19941Orientation.signs 29 0x86418460864064206498849686758694426364536043615265328541649884968675637586946453653285416498849686756375869464536532)) = box19941_3_gram43_run32 := by decide +kernel

private theorem box19941_3_gram43_run : box19941_3_gram42_left.bind (run row19941Orientation.signs 61 0x86418460864064206498849686758694426364536043615265328541649884968675637586946453653285416498849686756375869464536532649886756375869464536532637565326375653275ba637587b36532b7a1637571b36532b7a175ba637571b34253b7a18541543175ba84b381b371b343b1b731) = box19941_3_gram43_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0x86418460864064206498849686758694426364536043615265328541649884968675637586946453653285416498849686756375869464536532649886756375869464536532637565326375653275ba637587b36532b7a1637571b36532b7a175ba637571b34253b7a18541543175ba84b381b371b343b1b731 box19941_3_gram43_run0_eq (box19941_3_gram43_run32_eq)

def box19941_3_gram43 : Tree 12 := .close 61 0x86418460864064206498849686758694426364536043615265328541649884968675637586946453653285416498849686756375869464536532649886756375869464536532637565326375653275ba637587b36532b7a1637571b36532b7a175ba637571b34253b7a18541543175ba84b381b371b343b1b731
private theorem box19941_3_gram43_checked : box19941_3_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram42_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram43_run (by decide +kernel)

private def box19941_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram42_right.bind (run row19941Orientation.signs 3 0x10b3b052b253))).map Grid.toRows)
private def box19941_3_gram44_run0 : Option (Grid 12) := box19941_3_gram44_run0Rows.map Grid.ofRows
private theorem box19941_3_gram44_run0_eq : (box19941_3_gram42_right.bind (run row19941Orientation.signs 3 0x10b3b052b253)) = box19941_3_gram44_run0 := by decide +kernel

private theorem box19941_3_gram44_run : box19941_3_gram42_right.bind (run row19941Orientation.signs 3 0x10b3b052b253) = box19941_3_gram44_run0 :=
  box19941_3_gram44_run0_eq

def box19941_3_gram44 : Tree 12 := .close 3 0x10b3b052b253
private theorem box19941_3_gram44_checked : box19941_3_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram42_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram44_run (by decide +kernel)

def box19941_3_gram42 : Tree 12 := .split 6 0xb7a1a5b4a1b4b7a474b154b1 3 11 (-121703688875785) box19941_3_gram43 box19941_3_gram44
private theorem box19941_3_gram42_checked : box19941_3_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram38_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram42_run box19941_3_gram42_left_eq box19941_3_gram42_right_eq box19941_3_gram43_checked box19941_3_gram44_checked

def box19941_3_gram38 : Tree 12 := .split 15 0x40b1b652b052b210b05242b1b210b052437181b0b210b05274b1b231b031 4 11 (38880622799189) box19941_3_gram39 box19941_3_gram42
private theorem box19941_3_gram38_checked : box19941_3_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram37_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram38_run box19941_3_gram38_left_eq box19941_3_gram38_right_eq box19941_3_gram39_checked box19941_3_gram42_checked

private def box19941_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram37_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_3_gram45_run0 : Option (Grid 12) := box19941_3_gram45_run0Rows.map Grid.ofRows
private theorem box19941_3_gram45_run0_eq : (box19941_3_gram37_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_3_gram45_run0 := by decide +kernel

private theorem box19941_3_gram45_run : box19941_3_gram37_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_3_gram45_run0 :=
  box19941_3_gram45_run0_eq

private def box19941_3_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram45_run0 0 0 4 11 (38880622799189) false).map Grid.toRows)
private def box19941_3_gram45_left : Option (Grid 12) := box19941_3_gram45_leftRows.map Grid.ofRows
private theorem box19941_3_gram45_left_eq : splitChild? row19941Orientation.signs box19941_3_gram45_run0 0 0 4 11 (38880622799189) false = box19941_3_gram45_left := by decide +kernel

private def box19941_3_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram45_run0 0 0 4 11 (38880622799189) true).map Grid.toRows)
private def box19941_3_gram45_right : Option (Grid 12) := box19941_3_gram45_rightRows.map Grid.ofRows
private theorem box19941_3_gram45_right_eq : splitChild? row19941Orientation.signs box19941_3_gram45_run0 0 0 4 11 (38880622799189) true = box19941_3_gram45_right := by decide +kernel

private def box19941_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram45_left.bind (run row19941Orientation.signs 4 0x4371a5b474b154b1))).map Grid.toRows)
private def box19941_3_gram46_run0 : Option (Grid 12) := box19941_3_gram46_run0Rows.map Grid.ofRows
private theorem box19941_3_gram46_run0_eq : (box19941_3_gram45_left.bind (run row19941Orientation.signs 4 0x4371a5b474b154b1)) = box19941_3_gram46_run0 := by decide +kernel

private theorem box19941_3_gram46_run : box19941_3_gram45_left.bind (run row19941Orientation.signs 4 0x4371a5b474b154b1) = box19941_3_gram46_run0 :=
  box19941_3_gram46_run0_eq

private def box19941_3_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram46_run0 0 0 3 11 (-121703688875785) false).map Grid.toRows)
private def box19941_3_gram46_left : Option (Grid 12) := box19941_3_gram46_leftRows.map Grid.ofRows
private theorem box19941_3_gram46_left_eq : splitChild? row19941Orientation.signs box19941_3_gram46_run0 0 0 3 11 (-121703688875785) false = box19941_3_gram46_left := by decide +kernel

private def box19941_3_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram46_run0 0 0 3 11 (-121703688875785) true).map Grid.toRows)
private def box19941_3_gram46_right : Option (Grid 12) := box19941_3_gram46_rightRows.map Grid.ofRows
private theorem box19941_3_gram46_right_eq : splitChild? row19941Orientation.signs box19941_3_gram46_run0 0 0 3 11 (-121703688875785) true = box19941_3_gram46_right := by decide +kernel

private def box19941_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram46_left.bind (run row19941Orientation.signs 32 0x6094908490626052653260329231903164b06320321093b8918481b32153b652b67184b081b0b9405310b2109062605250b140b1b0319083b073705175ba93b8b731))).map Grid.toRows)
private def box19941_3_gram47_run0 : Option (Grid 12) := box19941_3_gram47_run0Rows.map Grid.ofRows
private theorem box19941_3_gram47_run0_eq : (box19941_3_gram46_left.bind (run row19941Orientation.signs 32 0x6094908490626052653260329231903164b06320321093b8918481b32153b652b67184b081b0b9405310b2109062605250b140b1b0319083b073705175ba93b8b731)) = box19941_3_gram47_run0 := by decide +kernel

private def box19941_3_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram47_run0.bind (run row19941Orientation.signs 1 0x6094))).map Grid.toRows)
private def box19941_3_gram47_run32 : Option (Grid 12) := box19941_3_gram47_run32Rows.map Grid.ofRows
private theorem box19941_3_gram47_run32_eq : (box19941_3_gram47_run0.bind (run row19941Orientation.signs 1 0x6094)) = box19941_3_gram47_run32 := by decide +kernel

private theorem box19941_3_gram47_run : box19941_3_gram46_left.bind (run row19941Orientation.signs 33 0x6094908490626052653260329231903164b06320321093b8918481b32153b652b67184b081b0b9405310b2109062605250b140b1b0319083b073705175ba93b8b731) = box19941_3_gram47_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x6094908490626052653260329231903164b06320321093b8918481b32153b652b67184b081b0b9405310b2109062605250b140b1b0319083b073705175ba93b8b731 box19941_3_gram47_run0_eq (box19941_3_gram47_run32_eq)

def box19941_3_gram47 : Tree 12 := .close 33 0x6094908490626052653260329231903164b06320321093b8918481b32153b652b67184b081b0b9405310b2109062605250b140b1b0319083b073705175ba93b8b731
private theorem box19941_3_gram47_checked : box19941_3_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram46_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram47_run (by decide +kernel)

private def box19941_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram46_right.bind (run row19941Orientation.signs 2 0xb45343b1))).map Grid.toRows)
private def box19941_3_gram48_run0 : Option (Grid 12) := box19941_3_gram48_run0Rows.map Grid.ofRows
private theorem box19941_3_gram48_run0_eq : (box19941_3_gram46_right.bind (run row19941Orientation.signs 2 0xb45343b1)) = box19941_3_gram48_run0 := by decide +kernel

private theorem box19941_3_gram48_run : box19941_3_gram46_right.bind (run row19941Orientation.signs 2 0xb45343b1) = box19941_3_gram48_run0 :=
  box19941_3_gram48_run0_eq

def box19941_3_gram48 : Tree 12 := .close 2 0xb45343b1
private theorem box19941_3_gram48_checked : box19941_3_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram46_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram48_run (by decide +kernel)

def box19941_3_gram46 : Tree 12 := .split 4 0x4371a5b474b154b1 3 11 (-121703688875785) box19941_3_gram47 box19941_3_gram48
private theorem box19941_3_gram46_checked : box19941_3_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram45_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram46_run box19941_3_gram46_left_eq box19941_3_gram46_right_eq box19941_3_gram47_checked box19941_3_gram48_checked

private def box19941_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram45_right.bind (run row19941Orientation.signs 4 0x4371a5b474b154b1))).map Grid.toRows)
private def box19941_3_gram49_run0 : Option (Grid 12) := box19941_3_gram49_run0Rows.map Grid.ofRows
private theorem box19941_3_gram49_run0_eq : (box19941_3_gram45_right.bind (run row19941Orientation.signs 4 0x4371a5b474b154b1)) = box19941_3_gram49_run0 := by decide +kernel

private theorem box19941_3_gram49_run : box19941_3_gram45_right.bind (run row19941Orientation.signs 4 0x4371a5b474b154b1) = box19941_3_gram49_run0 :=
  box19941_3_gram49_run0_eq

private def box19941_3_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram49_run0 0 0 3 11 (-121703688875785) false).map Grid.toRows)
private def box19941_3_gram49_left : Option (Grid 12) := box19941_3_gram49_leftRows.map Grid.ofRows
private theorem box19941_3_gram49_left_eq : splitChild? row19941Orientation.signs box19941_3_gram49_run0 0 0 3 11 (-121703688875785) false = box19941_3_gram49_left := by decide +kernel

private def box19941_3_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram49_run0 0 0 3 11 (-121703688875785) true).map Grid.toRows)
private def box19941_3_gram49_right : Option (Grid 12) := box19941_3_gram49_rightRows.map Grid.ofRows
private theorem box19941_3_gram49_right_eq : splitChild? row19941Orientation.signs box19941_3_gram49_run0 0 0 3 11 (-121703688875785) true = box19941_3_gram49_right := by decide +kernel

private def box19941_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram49_left.bind (run row19941Orientation.signs 32 0x53626540634043b56094908490629041543164b0918481b3b6526052653243b1b67184b081b06320612053104310b21080b3605250b140b1b031b073705175bab731))).map Grid.toRows)
private def box19941_3_gram50_run0 : Option (Grid 12) := box19941_3_gram50_run0Rows.map Grid.ofRows
private theorem box19941_3_gram50_run0_eq : (box19941_3_gram49_left.bind (run row19941Orientation.signs 32 0x53626540634043b56094908490629041543164b0918481b3b6526052653243b1b67184b081b06320612053104310b21080b3605250b140b1b031b073705175bab731)) = box19941_3_gram50_run0 := by decide +kernel

private def box19941_3_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram50_run0.bind (run row19941Orientation.signs 1 0x5362))).map Grid.toRows)
private def box19941_3_gram50_run32 : Option (Grid 12) := box19941_3_gram50_run32Rows.map Grid.ofRows
private theorem box19941_3_gram50_run32_eq : (box19941_3_gram50_run0.bind (run row19941Orientation.signs 1 0x5362)) = box19941_3_gram50_run32 := by decide +kernel

private theorem box19941_3_gram50_run : box19941_3_gram49_left.bind (run row19941Orientation.signs 33 0x53626540634043b56094908490629041543164b0918481b3b6526052653243b1b67184b081b06320612053104310b21080b3605250b140b1b031b073705175bab731) = box19941_3_gram50_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x53626540634043b56094908490629041543164b0918481b3b6526052653243b1b67184b081b06320612053104310b21080b3605250b140b1b031b073705175bab731 box19941_3_gram50_run0_eq (box19941_3_gram50_run32_eq)

def box19941_3_gram50 : Tree 12 := .close 33 0x53626540634043b56094908490629041543164b0918481b3b6526052653243b1b67184b081b06320612053104310b21080b3605250b140b1b031b073705175bab731
private theorem box19941_3_gram50_checked : box19941_3_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram49_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram50_run (by decide +kernel)

private def box19941_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram49_right.bind (run row19941Orientation.signs 2 0xb45343b1))).map Grid.toRows)
private def box19941_3_gram51_run0 : Option (Grid 12) := box19941_3_gram51_run0Rows.map Grid.ofRows
private theorem box19941_3_gram51_run0_eq : (box19941_3_gram49_right.bind (run row19941Orientation.signs 2 0xb45343b1)) = box19941_3_gram51_run0 := by decide +kernel

private theorem box19941_3_gram51_run : box19941_3_gram49_right.bind (run row19941Orientation.signs 2 0xb45343b1) = box19941_3_gram51_run0 :=
  box19941_3_gram51_run0_eq

def box19941_3_gram51 : Tree 12 := .close 2 0xb45343b1
private theorem box19941_3_gram51_checked : box19941_3_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram49_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram51_run (by decide +kernel)

def box19941_3_gram49 : Tree 12 := .split 4 0x4371a5b474b154b1 3 11 (-121703688875785) box19941_3_gram50 box19941_3_gram51
private theorem box19941_3_gram49_checked : box19941_3_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram45_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram49_run box19941_3_gram49_left_eq box19941_3_gram49_right_eq box19941_3_gram50_checked box19941_3_gram51_checked

def box19941_3_gram45 : Tree 12 := .split 1 0xb051 4 11 (38880622799189) box19941_3_gram46 box19941_3_gram49
private theorem box19941_3_gram45_checked : box19941_3_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram37_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram45_run box19941_3_gram45_left_eq box19941_3_gram45_right_eq box19941_3_gram46_checked box19941_3_gram49_checked

def box19941_3_gram37 : Tree 12 := .split 3 0xb073708387b3 1 11 (38880622799189) box19941_3_gram38 box19941_3_gram45
private theorem box19941_3_gram37_checked : box19941_3_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram19_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram37_run box19941_3_gram37_left_eq box19941_3_gram37_right_eq box19941_3_gram38_checked box19941_3_gram45_checked

def box19941_3_gram19 : Tree 12 := .split 0 0x0 3 11 (-133535555458156) box19941_3_gram20 box19941_3_gram37
private theorem box19941_3_gram19_checked : box19941_3_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram19_run box19941_3_gram19_left_eq box19941_3_gram19_right_eq box19941_3_gram20_checked box19941_3_gram37_checked

private def box19941_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram18_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_3_gram52_run0 : Option (Grid 12) := box19941_3_gram52_run0Rows.map Grid.ofRows
private theorem box19941_3_gram52_run0_eq : (box19941_3_gram18_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_3_gram52_run0 := by decide +kernel

private theorem box19941_3_gram52_run : box19941_3_gram18_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_3_gram52_run0 :=
  box19941_3_gram52_run0_eq

private def box19941_3_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram52_run0 0 0 3 11 (-133535555458156) false).map Grid.toRows)
private def box19941_3_gram52_left : Option (Grid 12) := box19941_3_gram52_leftRows.map Grid.ofRows
private theorem box19941_3_gram52_left_eq : splitChild? row19941Orientation.signs box19941_3_gram52_run0 0 0 3 11 (-133535555458156) false = box19941_3_gram52_left := by decide +kernel

private def box19941_3_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram52_run0 0 0 3 11 (-133535555458156) true).map Grid.toRows)
private def box19941_3_gram52_right : Option (Grid 12) := box19941_3_gram52_rightRows.map Grid.ofRows
private theorem box19941_3_gram52_right_eq : splitChild? row19941Orientation.signs box19941_3_gram52_run0 0 0 3 11 (-133535555458156) true = box19941_3_gram52_right := by decide +kernel

private def box19941_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram52_left.bind (run row19941Orientation.signs 9 0xb7a474b1b7a1b74174bab74174ba74b1b731))).map Grid.toRows)
private def box19941_3_gram53_run0 : Option (Grid 12) := box19941_3_gram53_run0Rows.map Grid.ofRows
private theorem box19941_3_gram53_run0_eq : (box19941_3_gram52_left.bind (run row19941Orientation.signs 9 0xb7a474b1b7a1b74174bab74174ba74b1b731)) = box19941_3_gram53_run0 := by decide +kernel

private theorem box19941_3_gram53_run : box19941_3_gram52_left.bind (run row19941Orientation.signs 9 0xb7a474b1b7a1b74174bab74174ba74b1b731) = box19941_3_gram53_run0 :=
  box19941_3_gram53_run0_eq

def box19941_3_gram53 : Tree 12 := .close 9 0xb7a474b1b7a1b74174bab74174ba74b1b731
private theorem box19941_3_gram53_checked : box19941_3_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram52_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram53_run (by decide +kernel)

private theorem box19941_3_gram54_run : box19941_3_gram52_right.bind (run row19941Orientation.signs 0 0x0) = box19941_3_gram52_right :=
  run_from_zero row19941Orientation.signs 0 box19941_3_gram52_right

private def box19941_3_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram52_right 0 0 4 11 (86208089128671) false).map Grid.toRows)
private def box19941_3_gram54_left : Option (Grid 12) := box19941_3_gram54_leftRows.map Grid.ofRows
private theorem box19941_3_gram54_left_eq : splitChild? row19941Orientation.signs box19941_3_gram52_right 0 0 4 11 (86208089128671) false = box19941_3_gram54_left := by decide +kernel

private def box19941_3_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram52_right 0 0 4 11 (86208089128671) true).map Grid.toRows)
private def box19941_3_gram54_right : Option (Grid 12) := box19941_3_gram54_rightRows.map Grid.ofRows
private theorem box19941_3_gram54_right_eq : splitChild? row19941Orientation.signs box19941_3_gram52_right 0 0 4 11 (86208089128671) true = box19941_3_gram54_right := by decide +kernel

private def box19941_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram54_left.bind (run row19941Orientation.signs 9 0xb07343b770b4b07374b1b7a1a1b4b7a474b1))).map Grid.toRows)
private def box19941_3_gram55_run0 : Option (Grid 12) := box19941_3_gram55_run0Rows.map Grid.ofRows
private theorem box19941_3_gram55_run0_eq : (box19941_3_gram54_left.bind (run row19941Orientation.signs 9 0xb07343b770b4b07374b1b7a1a1b4b7a474b1)) = box19941_3_gram55_run0 := by decide +kernel

private theorem box19941_3_gram55_run : box19941_3_gram54_left.bind (run row19941Orientation.signs 9 0xb07343b770b4b07374b1b7a1a1b4b7a474b1) = box19941_3_gram55_run0 :=
  box19941_3_gram55_run0_eq

private def box19941_3_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram55_run0 0 0 1 11 (38880622799189) false).map Grid.toRows)
private def box19941_3_gram55_left : Option (Grid 12) := box19941_3_gram55_leftRows.map Grid.ofRows
private theorem box19941_3_gram55_left_eq : splitChild? row19941Orientation.signs box19941_3_gram55_run0 0 0 1 11 (38880622799189) false = box19941_3_gram55_left := by decide +kernel

private def box19941_3_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram55_run0 0 0 1 11 (38880622799189) true).map Grid.toRows)
private def box19941_3_gram55_right : Option (Grid 12) := box19941_3_gram55_rightRows.map Grid.ofRows
private theorem box19941_3_gram55_right_eq : splitChild? row19941Orientation.signs box19941_3_gram55_run0 0 0 1 11 (38880622799189) true = box19941_3_gram55_right := by decide +kernel

private def box19941_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram55_left.bind (run row19941Orientation.signs 22 0x70b1b052b210b052b210b07370b1a8b785b7a3b787b3b052b7a1b21075ba71b3a5b1b7a1a1b4b731b231b031))).map Grid.toRows)
private def box19941_3_gram56_run0 : Option (Grid 12) := box19941_3_gram56_run0Rows.map Grid.ofRows
private theorem box19941_3_gram56_run0_eq : (box19941_3_gram55_left.bind (run row19941Orientation.signs 22 0x70b1b052b210b052b210b07370b1a8b785b7a3b787b3b052b7a1b21075ba71b3a5b1b7a1a1b4b731b231b031)) = box19941_3_gram56_run0 := by decide +kernel

private theorem box19941_3_gram56_run : box19941_3_gram55_left.bind (run row19941Orientation.signs 22 0x70b1b052b210b052b210b07370b1a8b785b7a3b787b3b052b7a1b21075ba71b3a5b1b7a1a1b4b731b231b031) = box19941_3_gram56_run0 :=
  box19941_3_gram56_run0_eq

private def box19941_3_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram56_run0 0 0 3 11 (-121703688875785) false).map Grid.toRows)
private def box19941_3_gram56_left : Option (Grid 12) := box19941_3_gram56_leftRows.map Grid.ofRows
private theorem box19941_3_gram56_left_eq : splitChild? row19941Orientation.signs box19941_3_gram56_run0 0 0 3 11 (-121703688875785) false = box19941_3_gram56_left := by decide +kernel

private def box19941_3_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram56_run0 0 0 3 11 (-121703688875785) true).map Grid.toRows)
private def box19941_3_gram56_right : Option (Grid 12) := box19941_3_gram56_rightRows.map Grid.ofRows
private theorem box19941_3_gram56_right_eq : splitChild? row19941Orientation.signs box19941_3_gram56_run0 0 0 3 11 (-121703688875785) true = box19941_3_gram56_right := by decide +kernel

private def box19941_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram56_left.bind (run row19941Orientation.signs 32 0x8576869465326430321064988496867563758694215360526532603240b1502121b06430321075ba85b784b7a587637587b3b073b052605240b1b7a17031502121b0b21075ba74baa587a8b387b384b371b3b07374b1a3b143b1b731))).map Grid.toRows)
private def box19941_3_gram57_run0 : Option (Grid 12) := box19941_3_gram57_run0Rows.map Grid.ofRows
private theorem box19941_3_gram57_run0_eq : (box19941_3_gram56_left.bind (run row19941Orientation.signs 32 0x8576869465326430321064988496867563758694215360526532603240b1502121b06430321075ba85b784b7a587637587b3b073b052605240b1b7a17031502121b0b21075ba74baa587a8b387b384b371b3b07374b1a3b143b1b731)) = box19941_3_gram57_run0 := by decide +kernel

private def box19941_3_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram57_run0.bind (run row19941Orientation.signs 14 0x85768694653264303210649884968675637586942153605265326032))).map Grid.toRows)
private def box19941_3_gram57_run32 : Option (Grid 12) := box19941_3_gram57_run32Rows.map Grid.ofRows
private theorem box19941_3_gram57_run32_eq : (box19941_3_gram57_run0.bind (run row19941Orientation.signs 14 0x85768694653264303210649884968675637586942153605265326032)) = box19941_3_gram57_run32 := by decide +kernel

private theorem box19941_3_gram57_run : box19941_3_gram56_left.bind (run row19941Orientation.signs 46 0x8576869465326430321064988496867563758694215360526532603240b1502121b06430321075ba85b784b7a587637587b3b073b052605240b1b7a17031502121b0b21075ba74baa587a8b387b384b371b3b07374b1a3b143b1b731) = box19941_3_gram57_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0x8576869465326430321064988496867563758694215360526532603240b1502121b06430321075ba85b784b7a587637587b3b073b052605240b1b7a17031502121b0b21075ba74baa587a8b387b384b371b3b07374b1a3b143b1b731 box19941_3_gram57_run0_eq (box19941_3_gram57_run32_eq)

def box19941_3_gram57 : Tree 12 := .close 46 0x8576869465326430321064988496867563758694215360526532603240b1502121b06430321075ba85b784b7a587637587b3b073b052605240b1b7a17031502121b0b21075ba74baa587a8b387b384b371b3b07374b1a3b143b1b731
private theorem box19941_3_gram57_checked : box19941_3_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram56_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram57_run (by decide +kernel)

private def box19941_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram56_right.bind (run row19941Orientation.signs 3 0x10b3b052b253))).map Grid.toRows)
private def box19941_3_gram58_run0 : Option (Grid 12) := box19941_3_gram58_run0Rows.map Grid.ofRows
private theorem box19941_3_gram58_run0_eq : (box19941_3_gram56_right.bind (run row19941Orientation.signs 3 0x10b3b052b253)) = box19941_3_gram58_run0 := by decide +kernel

private theorem box19941_3_gram58_run : box19941_3_gram56_right.bind (run row19941Orientation.signs 3 0x10b3b052b253) = box19941_3_gram58_run0 :=
  box19941_3_gram58_run0_eq

def box19941_3_gram58 : Tree 12 := .close 3 0x10b3b052b253
private theorem box19941_3_gram58_checked : box19941_3_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram56_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram58_run (by decide +kernel)

def box19941_3_gram56 : Tree 12 := .split 22 0x70b1b052b210b052b210b07370b1a8b785b7a3b787b3b052b7a1b21075ba71b3a5b1b7a1a1b4b731b231b031 3 11 (-121703688875785) box19941_3_gram57 box19941_3_gram58
private theorem box19941_3_gram56_checked : box19941_3_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram55_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram56_run box19941_3_gram56_left_eq box19941_3_gram56_right_eq box19941_3_gram57_checked box19941_3_gram58_checked

private def box19941_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram55_right.bind (run row19941Orientation.signs 7 0x10b5b07370b150b1b051b731b031))).map Grid.toRows)
private def box19941_3_gram59_run0 : Option (Grid 12) := box19941_3_gram59_run0Rows.map Grid.ofRows
private theorem box19941_3_gram59_run0_eq : (box19941_3_gram55_right.bind (run row19941Orientation.signs 7 0x10b5b07370b150b1b051b731b031)) = box19941_3_gram59_run0 := by decide +kernel

private theorem box19941_3_gram59_run : box19941_3_gram55_right.bind (run row19941Orientation.signs 7 0x10b5b07370b150b1b051b731b031) = box19941_3_gram59_run0 :=
  box19941_3_gram59_run0_eq

def box19941_3_gram59 : Tree 12 := .close 7 0x10b5b07370b150b1b051b731b031
private theorem box19941_3_gram59_checked : box19941_3_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram55_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram59_run (by decide +kernel)

def box19941_3_gram55 : Tree 12 := .split 9 0xb07343b770b4b07374b1b7a1a1b4b7a474b1 1 11 (38880622799189) box19941_3_gram56 box19941_3_gram59
private theorem box19941_3_gram55_checked : box19941_3_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram54_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram55_run box19941_3_gram55_left_eq box19941_3_gram55_right_eq box19941_3_gram56_checked box19941_3_gram59_checked

private def box19941_3_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram54_right.bind (run row19941Orientation.signs 32 0x637575b4a1b474b3b173b0526532b7a1b210637575b4a1b474b371b3b173b0736532637575b4653274b170b1b7a1b73154b7637575b4a1b474b371b3b173b073653274b1b7a154b7637575b4a1b474b371b3b173b7a1b73154b775b4a1b474b371b3b173b052753274b172b170b1b7a1b271b73154b7a1b474b371b3b173b7a143b7a1b470b471b3b173b073753274b172b1b7a1a1b454b1))).map Grid.toRows)
private def box19941_3_gram60_run0 : Option (Grid 12) := box19941_3_gram60_run0Rows.map Grid.ofRows
private theorem box19941_3_gram60_run0_eq : (box19941_3_gram54_right.bind (run row19941Orientation.signs 32 0x637575b4a1b474b3b173b0526532b7a1b210637575b4a1b474b371b3b173b0736532637575b4653274b170b1b7a1b73154b7637575b4a1b474b371b3b173b073653274b1b7a154b7637575b4a1b474b371b3b173b7a1b73154b775b4a1b474b371b3b173b052753274b172b170b1b7a1b271b73154b7a1b474b371b3b173b7a143b7a1b470b471b3b173b073753274b172b1b7a1a1b454b1)) = box19941_3_gram60_run0 := by decide +kernel

private def box19941_3_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram60_run0.bind (run row19941Orientation.signs 32 0x637575b4a1b474b3b173b0526532b7a1b210637575b4a1b474b371b3b173b0736532637575b4653274b170b1b7a1b73154b7637575b4a1b474b371b3b173b073653274b1b7a154b7637575b4a1b474b371b3b173b7a1b731))).map Grid.toRows)
private def box19941_3_gram60_run32 : Option (Grid 12) := box19941_3_gram60_run32Rows.map Grid.ofRows
private theorem box19941_3_gram60_run32_eq : (box19941_3_gram60_run0.bind (run row19941Orientation.signs 32 0x637575b4a1b474b3b173b0526532b7a1b210637575b4a1b474b371b3b173b0736532637575b4653274b170b1b7a1b73154b7637575b4a1b474b371b3b173b073653274b1b7a154b7637575b4a1b474b371b3b173b7a1b731)) = box19941_3_gram60_run32 := by decide +kernel

private def box19941_3_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram60_run32.bind (run row19941Orientation.signs 12 0x637575b4a1b474b3b173b0526532b7a1b210637575b4a1b4))).map Grid.toRows)
private def box19941_3_gram60_run64 : Option (Grid 12) := box19941_3_gram60_run64Rows.map Grid.ofRows
private theorem box19941_3_gram60_run64_eq : (box19941_3_gram60_run32.bind (run row19941Orientation.signs 12 0x637575b4a1b474b3b173b0526532b7a1b210637575b4a1b4)) = box19941_3_gram60_run64 := by decide +kernel

private theorem box19941_3_gram60_run : box19941_3_gram54_right.bind (run row19941Orientation.signs 76 0x637575b4a1b474b3b173b0526532b7a1b210637575b4a1b474b371b3b173b0736532637575b4653274b170b1b7a1b73154b7637575b4a1b474b371b3b173b073653274b1b7a154b7637575b4a1b474b371b3b173b7a1b73154b775b4a1b474b371b3b173b052753274b172b170b1b7a1b271b73154b7a1b474b371b3b173b7a143b7a1b470b471b3b173b073753274b172b1b7a1a1b454b1) = box19941_3_gram60_run64 :=
  run_from_eq row19941Orientation.signs 32 44 0x637575b4a1b474b3b173b0526532b7a1b210637575b4a1b474b371b3b173b0736532637575b4653274b170b1b7a1b73154b7637575b4a1b474b371b3b173b073653274b1b7a154b7637575b4a1b474b371b3b173b7a1b73154b775b4a1b474b371b3b173b052753274b172b170b1b7a1b271b73154b7a1b474b371b3b173b7a143b7a1b470b471b3b173b073753274b172b1b7a1a1b454b1 box19941_3_gram60_run0_eq (run_from_eq row19941Orientation.signs 32 12 0x637575b4a1b474b3b173b0526532b7a1b210637575b4a1b474b371b3b173b0736532637575b4653274b170b1b7a1b73154b7637575b4a1b474b371b3b173b073653274b1b7a154b7637575b4a1b474b371b3b173b7a1b731 box19941_3_gram60_run32_eq (box19941_3_gram60_run64_eq))

private def box19941_3_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram60_run64 0 0 1 11 (31520415593198) false).map Grid.toRows)
private def box19941_3_gram60_left : Option (Grid 12) := box19941_3_gram60_leftRows.map Grid.ofRows
private theorem box19941_3_gram60_left_eq : splitChild? row19941Orientation.signs box19941_3_gram60_run64 0 0 1 11 (31520415593198) false = box19941_3_gram60_left := by decide +kernel

private def box19941_3_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram60_run64 0 0 1 11 (31520415593198) true).map Grid.toRows)
private def box19941_3_gram60_right : Option (Grid 12) := box19941_3_gram60_rightRows.map Grid.ofRows
private theorem box19941_3_gram60_right_eq : splitChild? row19941Orientation.signs box19941_3_gram60_run64 0 0 1 11 (31520415593198) true = box19941_3_gram60_right := by decide +kernel

private def box19941_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram60_left.bind (run row19941Orientation.signs 32 0x64988496867575b4869487b374b38453653274b1b7a16430321085b784b7637575b487b374b371b36052653274b1b7a1504121b0637575b4a1b474b371b3b253b052653274b154b143b140b1b7a1b731b031b210))).map Grid.toRows)
private def box19941_3_gram61_run0 : Option (Grid 12) := box19941_3_gram61_run0Rows.map Grid.ofRows
private theorem box19941_3_gram61_run0_eq : (box19941_3_gram60_left.bind (run row19941Orientation.signs 32 0x64988496867575b4869487b374b38453653274b1b7a16430321085b784b7637575b487b374b371b36052653274b1b7a1504121b0637575b4a1b474b371b3b253b052653274b154b143b140b1b7a1b731b031b210)) = box19941_3_gram61_run0 := by decide +kernel

private def box19941_3_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram61_run0.bind (run row19941Orientation.signs 10 0x64988496867575b4869487b374b38453653274b1))).map Grid.toRows)
private def box19941_3_gram61_run32 : Option (Grid 12) := box19941_3_gram61_run32Rows.map Grid.ofRows
private theorem box19941_3_gram61_run32_eq : (box19941_3_gram61_run0.bind (run row19941Orientation.signs 10 0x64988496867575b4869487b374b38453653274b1)) = box19941_3_gram61_run32 := by decide +kernel

private theorem box19941_3_gram61_run : box19941_3_gram60_left.bind (run row19941Orientation.signs 42 0x64988496867575b4869487b374b38453653274b1b7a16430321085b784b7637575b487b374b371b36052653274b1b7a1504121b0637575b4a1b474b371b3b253b052653274b154b143b140b1b7a1b731b031b210) = box19941_3_gram61_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x64988496867575b4869487b374b38453653274b1b7a16430321085b784b7637575b487b374b371b36052653274b1b7a1504121b0637575b4a1b474b371b3b253b052653274b154b143b140b1b7a1b731b031b210 box19941_3_gram61_run0_eq (box19941_3_gram61_run32_eq)

def box19941_3_gram61 : Tree 12 := .close 42 0x64988496867575b4869487b374b38453653274b1b7a16430321085b784b7637575b487b374b371b36052653274b1b7a1504121b0637575b4a1b474b371b3b253b052653274b154b143b140b1b7a1b731b031b210
private theorem box19941_3_gram61_checked : box19941_3_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram60_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram61_run (by decide +kernel)

private def box19941_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram60_right.bind (run row19941Orientation.signs 3 0x70b3b7a1b051))).map Grid.toRows)
private def box19941_3_gram62_run0 : Option (Grid 12) := box19941_3_gram62_run0Rows.map Grid.ofRows
private theorem box19941_3_gram62_run0_eq : (box19941_3_gram60_right.bind (run row19941Orientation.signs 3 0x70b3b7a1b051)) = box19941_3_gram62_run0 := by decide +kernel

private theorem box19941_3_gram62_run : box19941_3_gram60_right.bind (run row19941Orientation.signs 3 0x70b3b7a1b051) = box19941_3_gram62_run0 :=
  box19941_3_gram62_run0_eq

def box19941_3_gram62 : Tree 12 := .close 3 0x70b3b7a1b051
private theorem box19941_3_gram62_checked : box19941_3_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram60_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram62_run (by decide +kernel)

def box19941_3_gram60 : Tree 12 := .split 76 0x637575b4a1b474b3b173b0526532b7a1b210637575b4a1b474b371b3b173b0736532637575b4653274b170b1b7a1b73154b7637575b4a1b474b371b3b173b073653274b1b7a154b7637575b4a1b474b371b3b173b7a1b73154b775b4a1b474b371b3b173b052753274b172b170b1b7a1b271b73154b7a1b474b371b3b173b7a143b7a1b470b471b3b173b073753274b172b1b7a1a1b454b1 1 11 (31520415593198) box19941_3_gram61 box19941_3_gram62
private theorem box19941_3_gram60_checked : box19941_3_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram54_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram60_run box19941_3_gram60_left_eq box19941_3_gram60_right_eq box19941_3_gram61_checked box19941_3_gram62_checked

def box19941_3_gram54 : Tree 12 := .split 0 0x0 4 11 (86208089128671) box19941_3_gram55 box19941_3_gram60
private theorem box19941_3_gram54_checked : box19941_3_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram52_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram54_run box19941_3_gram54_left_eq box19941_3_gram54_right_eq box19941_3_gram55_checked box19941_3_gram60_checked

def box19941_3_gram52 : Tree 12 := .split 1 0xa1b4 3 11 (-133535555458156) box19941_3_gram53 box19941_3_gram54
private theorem box19941_3_gram52_checked : box19941_3_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram52_run box19941_3_gram52_left_eq box19941_3_gram52_right_eq box19941_3_gram53_checked box19941_3_gram54_checked

def box19941_3_gram18 : Tree 12 := .split 0 0x0 4 11 (62544355963930) box19941_3_gram19 box19941_3_gram52
theorem box19941_3_gram18_checked : box19941_3_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram18_run box19941_3_gram18_left_eq box19941_3_gram18_right_eq box19941_3_gram19_checked box19941_3_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
