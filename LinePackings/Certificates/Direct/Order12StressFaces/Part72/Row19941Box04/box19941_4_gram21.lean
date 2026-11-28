module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box04.Bounds

/-! # Gram checks for row 19941 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_4_gram21_run : box19941_4_gram20_left.bind (run row19941Orientation.signs 0 0x0) = box19941_4_gram20_left :=
  run_from_zero row19941Orientation.signs 0 box19941_4_gram20_left

private def box19941_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram20_left 0 0 3 11 (-133852244287611) false).map Grid.toRows)
private def box19941_4_gram21_left : Option (Grid 12) := box19941_4_gram21_leftRows.map Grid.ofRows
private theorem box19941_4_gram21_left_eq : splitChild? row19941Orientation.signs box19941_4_gram20_left 0 0 3 11 (-133852244287611) false = box19941_4_gram21_left := by decide +kernel

private def box19941_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram20_left 0 0 3 11 (-133852244287611) true).map Grid.toRows)
private def box19941_4_gram21_right : Option (Grid 12) := box19941_4_gram21_rightRows.map Grid.ofRows
private theorem box19941_4_gram21_right_eq : splitChild? row19941Orientation.signs box19941_4_gram20_left 0 0 3 11 (-133852244287611) true = box19941_4_gram21_right := by decide +kernel

private def box19941_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram21_left.bind (run row19941Orientation.signs 6 0xb0737083817393b887b3b731))).map Grid.toRows)
private def box19941_4_gram22_run0 : Option (Grid 12) := box19941_4_gram22_run0Rows.map Grid.ofRows
private theorem box19941_4_gram22_run0_eq : (box19941_4_gram21_left.bind (run row19941Orientation.signs 6 0xb0737083817393b887b3b731)) = box19941_4_gram22_run0 := by decide +kernel

private theorem box19941_4_gram22_run : box19941_4_gram21_left.bind (run row19941Orientation.signs 6 0xb0737083817393b887b3b731) = box19941_4_gram22_run0 :=
  box19941_4_gram22_run0_eq

private def box19941_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram22_run0 0 0 1 11 (39373272796630) false).map Grid.toRows)
private def box19941_4_gram22_left : Option (Grid 12) := box19941_4_gram22_leftRows.map Grid.ofRows
private theorem box19941_4_gram22_left_eq : splitChild? row19941Orientation.signs box19941_4_gram22_run0 0 0 1 11 (39373272796630) false = box19941_4_gram22_left := by decide +kernel

private def box19941_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram22_run0 0 0 1 11 (39373272796630) true).map Grid.toRows)
private def box19941_4_gram22_right : Option (Grid 12) := box19941_4_gram22_rightRows.map Grid.ofRows
private theorem box19941_4_gram22_right_eq : splitChild? row19941Orientation.signs box19941_4_gram22_run0 0 0 1 11 (39373272796630) true = box19941_4_gram22_right := by decide +kernel

private def box19941_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram22_left.bind (run row19941Orientation.signs 6 0xb65285b1b671b251b731b031))).map Grid.toRows)
private def box19941_4_gram23_run0 : Option (Grid 12) := box19941_4_gram23_run0Rows.map Grid.ofRows
private theorem box19941_4_gram23_run0_eq : (box19941_4_gram22_left.bind (run row19941Orientation.signs 6 0xb65285b1b671b251b731b031)) = box19941_4_gram23_run0 := by decide +kernel

private theorem box19941_4_gram23_run : box19941_4_gram22_left.bind (run row19941Orientation.signs 6 0xb65285b1b671b251b731b031) = box19941_4_gram23_run0 :=
  box19941_4_gram23_run0_eq

private def box19941_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram23_run0 0 0 4 11 (39373272796630) false).map Grid.toRows)
private def box19941_4_gram23_left : Option (Grid 12) := box19941_4_gram23_leftRows.map Grid.ofRows
private theorem box19941_4_gram23_left_eq : splitChild? row19941Orientation.signs box19941_4_gram23_run0 0 0 4 11 (39373272796630) false = box19941_4_gram23_left := by decide +kernel

private def box19941_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram23_run0 0 0 4 11 (39373272796630) true).map Grid.toRows)
private def box19941_4_gram23_right : Option (Grid 12) := box19941_4_gram23_rightRows.map Grid.ofRows
private theorem box19941_4_gram23_right_eq : splitChild? row19941Orientation.signs box19941_4_gram23_run0 0 0 4 11 (39373272796630) true = box19941_4_gram23_right := by decide +kernel

private def box19941_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram23_left.bind (run row19941Orientation.signs 3 0x437174b154b1))).map Grid.toRows)
private def box19941_4_gram24_run0 : Option (Grid 12) := box19941_4_gram24_run0Rows.map Grid.ofRows
private theorem box19941_4_gram24_run0_eq : (box19941_4_gram23_left.bind (run row19941Orientation.signs 3 0x437174b154b1)) = box19941_4_gram24_run0 := by decide +kernel

private theorem box19941_4_gram24_run : box19941_4_gram23_left.bind (run row19941Orientation.signs 3 0x437174b154b1) = box19941_4_gram24_run0 :=
  box19941_4_gram24_run0_eq

private def box19941_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram24_run0 0 0 3 11 (-145662115723984) false).map Grid.toRows)
private def box19941_4_gram24_left : Option (Grid 12) := box19941_4_gram24_leftRows.map Grid.ofRows
private theorem box19941_4_gram24_left_eq : splitChild? row19941Orientation.signs box19941_4_gram24_run0 0 0 3 11 (-145662115723984) false = box19941_4_gram24_left := by decide +kernel

private def box19941_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram24_run0 0 0 3 11 (-145662115723984) true).map Grid.toRows)
private def box19941_4_gram24_right : Option (Grid 12) := box19941_4_gram24_rightRows.map Grid.ofRows
private theorem box19941_4_gram24_right_eq : splitChild? row19941Orientation.signs box19941_4_gram24_run0 0 0 3 11 (-145662115723984) true = box19941_4_gram24_right := by decide +kernel

private def box19941_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram24_left.bind (run row19941Orientation.signs 3 0x431040b1b031))).map Grid.toRows)
private def box19941_4_gram25_run0 : Option (Grid 12) := box19941_4_gram25_run0Rows.map Grid.ofRows
private theorem box19941_4_gram25_run0_eq : (box19941_4_gram24_left.bind (run row19941Orientation.signs 3 0x431040b1b031)) = box19941_4_gram25_run0 := by decide +kernel

private theorem box19941_4_gram25_run : box19941_4_gram24_left.bind (run row19941Orientation.signs 3 0x431040b1b031) = box19941_4_gram25_run0 :=
  box19941_4_gram25_run0_eq

private def box19941_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram25_run0 0 0 1 11 (27563401360258) false).map Grid.toRows)
private def box19941_4_gram25_left : Option (Grid 12) := box19941_4_gram25_leftRows.map Grid.ofRows
private theorem box19941_4_gram25_left_eq : splitChild? row19941Orientation.signs box19941_4_gram25_run0 0 0 1 11 (27563401360258) false = box19941_4_gram25_left := by decide +kernel

private def box19941_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram25_run0 0 0 1 11 (27563401360258) true).map Grid.toRows)
private def box19941_4_gram25_right : Option (Grid 12) := box19941_4_gram25_rightRows.map Grid.ofRows
private theorem box19941_4_gram25_right_eq : splitChild? row19941Orientation.signs box19941_4_gram25_run0 0 0 1 11 (27563401360258) true = box19941_4_gram25_right := by decide +kernel

private def box19941_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram25_left.bind (run row19941Orientation.signs 17 0x9043906293b8b9839083b943924393b860b44253b94343b142b140b1b671b731b031))).map Grid.toRows)
private def box19941_4_gram26_run0 : Option (Grid 12) := box19941_4_gram26_run0Rows.map Grid.ofRows
private theorem box19941_4_gram26_run0_eq : (box19941_4_gram25_left.bind (run row19941Orientation.signs 17 0x9043906293b8b9839083b943924393b860b44253b94343b142b140b1b671b731b031)) = box19941_4_gram26_run0 := by decide +kernel

private theorem box19941_4_gram26_run : box19941_4_gram25_left.bind (run row19941Orientation.signs 17 0x9043906293b8b9839083b943924393b860b44253b94343b142b140b1b671b731b031) = box19941_4_gram26_run0 :=
  box19941_4_gram26_run0_eq

def box19941_4_gram26 : Tree 12 := .close 17 0x9043906293b8b9839083b943924393b860b44253b94343b142b140b1b671b731b031
private theorem box19941_4_gram26_checked : box19941_4_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram26_run (by decide +kernel)

private def box19941_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram25_right.bind (run row19941Orientation.signs 14 0xb680b64060b48694605250b184b064b050b454b140b1b671b731b031))).map Grid.toRows)
private def box19941_4_gram27_run0 : Option (Grid 12) := box19941_4_gram27_run0Rows.map Grid.ofRows
private theorem box19941_4_gram27_run0_eq : (box19941_4_gram25_right.bind (run row19941Orientation.signs 14 0xb680b64060b48694605250b184b064b050b454b140b1b671b731b031)) = box19941_4_gram27_run0 := by decide +kernel

private theorem box19941_4_gram27_run : box19941_4_gram25_right.bind (run row19941Orientation.signs 14 0xb680b64060b48694605250b184b064b050b454b140b1b671b731b031) = box19941_4_gram27_run0 :=
  box19941_4_gram27_run0_eq

def box19941_4_gram27 : Tree 12 := .close 14 0xb680b64060b48694605250b184b064b050b454b140b1b671b731b031
private theorem box19941_4_gram27_checked : box19941_4_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram27_run (by decide +kernel)

def box19941_4_gram25 : Tree 12 := .split 3 0x431040b1b031 1 11 (27563401360258) box19941_4_gram26 box19941_4_gram27
private theorem box19941_4_gram25_checked : box19941_4_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram24_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram25_run box19941_4_gram25_left_eq box19941_4_gram25_right_eq box19941_4_gram26_checked box19941_4_gram27_checked

private def box19941_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram24_right.bind (run row19941Orientation.signs 26 0x90439062605250212130321093b821b4609442939083b9439243906242b193b84296b943924364b093b84253b94343b140b1b031))).map Grid.toRows)
private def box19941_4_gram28_run0 : Option (Grid 12) := box19941_4_gram28_run0Rows.map Grid.ofRows
private theorem box19941_4_gram28_run0_eq : (box19941_4_gram24_right.bind (run row19941Orientation.signs 26 0x90439062605250212130321093b821b4609442939083b9439243906242b193b84296b943924364b093b84253b94343b140b1b031)) = box19941_4_gram28_run0 := by decide +kernel

private theorem box19941_4_gram28_run : box19941_4_gram24_right.bind (run row19941Orientation.signs 26 0x90439062605250212130321093b821b4609442939083b9439243906242b193b84296b943924364b093b84253b94343b140b1b031) = box19941_4_gram28_run0 :=
  box19941_4_gram28_run0_eq

def box19941_4_gram28 : Tree 12 := .close 26 0x90439062605250212130321093b821b4609442939083b9439243906242b193b84296b943924364b093b84253b94343b140b1b031
private theorem box19941_4_gram28_checked : box19941_4_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram28_run (by decide +kernel)

def box19941_4_gram24 : Tree 12 := .split 3 0x437174b154b1 3 11 (-145662115723984) box19941_4_gram25 box19941_4_gram28
private theorem box19941_4_gram24_checked : box19941_4_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram23_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram24_run box19941_4_gram24_left_eq box19941_4_gram24_right_eq box19941_4_gram25_checked box19941_4_gram28_checked

private def box19941_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram23_right.bind (run row19941Orientation.signs 32 0x216565b42164615461b35463426364536152653263b142b1b641b240649884964276867586946152653264b1b6716498849686756475637586946453725361536152653284b06375653275ba85b7637587b3b07343b170b140b1b7a175ba43b771b3b07374b1b7a174baa5b4a1b4b7a474b154b1))).map Grid.toRows)
private def box19941_4_gram29_run0 : Option (Grid 12) := box19941_4_gram29_run0Rows.map Grid.ofRows
private theorem box19941_4_gram29_run0_eq : (box19941_4_gram23_right.bind (run row19941Orientation.signs 32 0x216565b42164615461b35463426364536152653263b142b1b641b240649884964276867586946152653264b1b6716498849686756475637586946453725361536152653284b06375653275ba85b7637587b3b07343b170b140b1b7a175ba43b771b3b07374b1b7a174baa5b4a1b4b7a474b154b1)) = box19941_4_gram29_run0 := by decide +kernel

private def box19941_4_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram29_run0.bind (run row19941Orientation.signs 26 0x216565b42164615461b35463426364536152653263b142b1b641b240649884964276867586946152653264b1b671649884968675))).map Grid.toRows)
private def box19941_4_gram29_run32 : Option (Grid 12) := box19941_4_gram29_run32Rows.map Grid.ofRows
private theorem box19941_4_gram29_run32_eq : (box19941_4_gram29_run0.bind (run row19941Orientation.signs 26 0x216565b42164615461b35463426364536152653263b142b1b641b240649884964276867586946152653264b1b671649884968675)) = box19941_4_gram29_run32 := by decide +kernel

private theorem box19941_4_gram29_run : box19941_4_gram23_right.bind (run row19941Orientation.signs 58 0x216565b42164615461b35463426364536152653263b142b1b641b240649884964276867586946152653264b1b6716498849686756475637586946453725361536152653284b06375653275ba85b7637587b3b07343b170b140b1b7a175ba43b771b3b07374b1b7a174baa5b4a1b4b7a474b154b1) = box19941_4_gram29_run32 :=
  run_from_eq row19941Orientation.signs 32 26 0x216565b42164615461b35463426364536152653263b142b1b641b240649884964276867586946152653264b1b6716498849686756475637586946453725361536152653284b06375653275ba85b7637587b3b07343b170b140b1b7a175ba43b771b3b07374b1b7a174baa5b4a1b4b7a474b154b1 box19941_4_gram29_run0_eq (box19941_4_gram29_run32_eq)

def box19941_4_gram29 : Tree 12 := .close 58 0x216565b42164615461b35463426364536152653263b142b1b641b240649884964276867586946152653264b1b6716498849686756475637586946453725361536152653284b06375653275ba85b7637587b3b07343b170b140b1b7a175ba43b771b3b07374b1b7a174baa5b4a1b4b7a474b154b1
private theorem box19941_4_gram29_checked : box19941_4_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram29_run (by decide +kernel)

def box19941_4_gram23 : Tree 12 := .split 6 0xb65285b1b671b251b731b031 4 11 (39373272796630) box19941_4_gram24 box19941_4_gram29
private theorem box19941_4_gram23_checked : box19941_4_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram23_run box19941_4_gram23_left_eq box19941_4_gram23_right_eq box19941_4_gram24_checked box19941_4_gram29_checked

private def box19941_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram22_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_4_gram30_run0 : Option (Grid 12) := box19941_4_gram30_run0Rows.map Grid.ofRows
private theorem box19941_4_gram30_run0_eq : (box19941_4_gram22_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_4_gram30_run0 := by decide +kernel

private theorem box19941_4_gram30_run : box19941_4_gram22_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_4_gram30_run0 :=
  box19941_4_gram30_run0_eq

private def box19941_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram30_run0 0 0 4 11 (39373272796630) false).map Grid.toRows)
private def box19941_4_gram30_left : Option (Grid 12) := box19941_4_gram30_leftRows.map Grid.ofRows
private theorem box19941_4_gram30_left_eq : splitChild? row19941Orientation.signs box19941_4_gram30_run0 0 0 4 11 (39373272796630) false = box19941_4_gram30_left := by decide +kernel

private def box19941_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram30_run0 0 0 4 11 (39373272796630) true).map Grid.toRows)
private def box19941_4_gram30_right : Option (Grid 12) := box19941_4_gram30_rightRows.map Grid.ofRows
private theorem box19941_4_gram30_right_eq : splitChild? row19941Orientation.signs box19941_4_gram30_run0 0 0 4 11 (39373272796630) true = box19941_4_gram30_right := by decide +kernel

private def box19941_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram30_left.bind (run row19941Orientation.signs 5 0xb073705175baa5b454b1))).map Grid.toRows)
private def box19941_4_gram31_run0 : Option (Grid 12) := box19941_4_gram31_run0Rows.map Grid.ofRows
private theorem box19941_4_gram31_run0_eq : (box19941_4_gram30_left.bind (run row19941Orientation.signs 5 0xb073705175baa5b454b1)) = box19941_4_gram31_run0 := by decide +kernel

private theorem box19941_4_gram31_run : box19941_4_gram30_left.bind (run row19941Orientation.signs 5 0xb073705175baa5b454b1) = box19941_4_gram31_run0 :=
  box19941_4_gram31_run0_eq

private def box19941_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram31_run0 0 0 1 11 (51183144233002) false).map Grid.toRows)
private def box19941_4_gram31_left : Option (Grid 12) := box19941_4_gram31_leftRows.map Grid.ofRows
private theorem box19941_4_gram31_left_eq : splitChild? row19941Orientation.signs box19941_4_gram31_run0 0 0 1 11 (51183144233002) false = box19941_4_gram31_left := by decide +kernel

private def box19941_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram31_run0 0 0 1 11 (51183144233002) true).map Grid.toRows)
private def box19941_4_gram31_right : Option (Grid 12) := box19941_4_gram31_rightRows.map Grid.ofRows
private theorem box19941_4_gram31_right_eq : splitChild? row19941Orientation.signs box19941_4_gram31_run0 0 0 1 11 (51183144233002) true = box19941_4_gram31_right := by decide +kernel

private def box19941_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram31_left.bind (run row19941Orientation.signs 19 0x64b161b4653264b1b6716320612060b4605250b140b1b073b65254b170b1b671b251b051b731))).map Grid.toRows)
private def box19941_4_gram32_run0 : Option (Grid 12) := box19941_4_gram32_run0Rows.map Grid.ofRows
private theorem box19941_4_gram32_run0_eq : (box19941_4_gram31_left.bind (run row19941Orientation.signs 19 0x64b161b4653264b1b6716320612060b4605250b140b1b073b65254b170b1b671b251b051b731)) = box19941_4_gram32_run0 := by decide +kernel

private theorem box19941_4_gram32_run : box19941_4_gram31_left.bind (run row19941Orientation.signs 19 0x64b161b4653264b1b6716320612060b4605250b140b1b073b65254b170b1b671b251b051b731) = box19941_4_gram32_run0 :=
  box19941_4_gram32_run0_eq

private def box19941_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram32_run0 0 0 3 11 (-145662115723984) false).map Grid.toRows)
private def box19941_4_gram32_left : Option (Grid 12) := box19941_4_gram32_leftRows.map Grid.ofRows
private theorem box19941_4_gram32_left_eq : splitChild? row19941Orientation.signs box19941_4_gram32_run0 0 0 3 11 (-145662115723984) false = box19941_4_gram32_left := by decide +kernel

private def box19941_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram32_run0 0 0 3 11 (-145662115723984) true).map Grid.toRows)
private def box19941_4_gram32_right : Option (Grid 12) := box19941_4_gram32_rightRows.map Grid.ofRows
private theorem box19941_4_gram32_right_eq : splitChild? row19941Orientation.signs box19941_4_gram32_run0 0 0 3 11 (-145662115723984) true = box19941_4_gram32_right := by decide +kernel

private def box19941_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram32_left.bind (run row19941Orientation.signs 23 0x809490629231903184b060b491848173605250b140b1b67184b0612093b860b487b381b3b07370b1b671b731b031))).map Grid.toRows)
private def box19941_4_gram33_run0 : Option (Grid 12) := box19941_4_gram33_run0Rows.map Grid.ofRows
private theorem box19941_4_gram33_run0_eq : (box19941_4_gram32_left.bind (run row19941Orientation.signs 23 0x809490629231903184b060b491848173605250b140b1b67184b0612093b860b487b381b3b07370b1b671b731b031)) = box19941_4_gram33_run0 := by decide +kernel

private theorem box19941_4_gram33_run : box19941_4_gram32_left.bind (run row19941Orientation.signs 23 0x809490629231903184b060b491848173605250b140b1b67184b0612093b860b487b381b3b07370b1b671b731b031) = box19941_4_gram33_run0 :=
  box19941_4_gram33_run0_eq

def box19941_4_gram33 : Tree 12 := .close 23 0x809490629231903184b060b491848173605250b140b1b67184b0612093b860b487b381b3b07370b1b671b731b031
private theorem box19941_4_gram33_checked : box19941_4_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram32_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram33_run (by decide +kernel)

private def box19941_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram32_right.bind (run row19941Orientation.signs 7 0x6052654060b4605250b140b1b031))).map Grid.toRows)
private def box19941_4_gram34_run0 : Option (Grid 12) := box19941_4_gram34_run0Rows.map Grid.ofRows
private theorem box19941_4_gram34_run0_eq : (box19941_4_gram32_right.bind (run row19941Orientation.signs 7 0x6052654060b4605250b140b1b031)) = box19941_4_gram34_run0 := by decide +kernel

private theorem box19941_4_gram34_run : box19941_4_gram32_right.bind (run row19941Orientation.signs 7 0x6052654060b4605250b140b1b031) = box19941_4_gram34_run0 :=
  box19941_4_gram34_run0_eq

def box19941_4_gram34 : Tree 12 := .close 7 0x6052654060b4605250b140b1b031
private theorem box19941_4_gram34_checked : box19941_4_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram32_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram34_run (by decide +kernel)

def box19941_4_gram32 : Tree 12 := .split 19 0x64b161b4653264b1b6716320612060b4605250b140b1b073b65254b170b1b671b251b051b731 3 11 (-145662115723984) box19941_4_gram33 box19941_4_gram34
private theorem box19941_4_gram32_checked : box19941_4_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram31_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram32_run box19941_4_gram32_left_eq box19941_4_gram32_right_eq box19941_4_gram33_checked box19941_4_gram34_checked

private def box19941_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram31_right.bind (run row19941Orientation.signs 19 0xb671612061b460b4b67184b064b0612060b4605250b140b1b671b073b65270b1b251b051b731))).map Grid.toRows)
private def box19941_4_gram35_run0 : Option (Grid 12) := box19941_4_gram35_run0Rows.map Grid.ofRows
private theorem box19941_4_gram35_run0_eq : (box19941_4_gram31_right.bind (run row19941Orientation.signs 19 0xb671612061b460b4b67184b064b0612060b4605250b140b1b671b073b65270b1b251b051b731)) = box19941_4_gram35_run0 := by decide +kernel

private theorem box19941_4_gram35_run : box19941_4_gram31_right.bind (run row19941Orientation.signs 19 0xb671612061b460b4b67184b064b0612060b4605250b140b1b671b073b65270b1b251b051b731) = box19941_4_gram35_run0 :=
  box19941_4_gram35_run0_eq

private def box19941_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram35_run0 0 0 3 11 (-145662115723984) false).map Grid.toRows)
private def box19941_4_gram35_left : Option (Grid 12) := box19941_4_gram35_leftRows.map Grid.ofRows
private theorem box19941_4_gram35_left_eq : splitChild? row19941Orientation.signs box19941_4_gram35_run0 0 0 3 11 (-145662115723984) false = box19941_4_gram35_left := by decide +kernel

private def box19941_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram35_run0 0 0 3 11 (-145662115723984) true).map Grid.toRows)
private def box19941_4_gram35_right : Option (Grid 12) := box19941_4_gram35_rightRows.map Grid.ofRows
private theorem box19941_4_gram35_right_eq : splitChild? row19941Orientation.signs box19941_4_gram35_run0 0 0 3 11 (-145662115723984) true = box19941_4_gram35_right := by decide +kernel

private def box19941_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram35_left.bind (run row19941Orientation.signs 23 0x40988496869480949062605250b140b186719231903184b064b093b861b460b4918487b381b3b073b671b731b031))).map Grid.toRows)
private def box19941_4_gram36_run0 : Option (Grid 12) := box19941_4_gram36_run0Rows.map Grid.ofRows
private theorem box19941_4_gram36_run0_eq : (box19941_4_gram35_left.bind (run row19941Orientation.signs 23 0x40988496869480949062605250b140b186719231903184b064b093b861b460b4918487b381b3b073b671b731b031)) = box19941_4_gram36_run0 := by decide +kernel

private theorem box19941_4_gram36_run : box19941_4_gram35_left.bind (run row19941Orientation.signs 23 0x40988496869480949062605250b140b186719231903184b064b093b861b460b4918487b381b3b073b671b731b031) = box19941_4_gram36_run0 :=
  box19941_4_gram36_run0_eq

def box19941_4_gram36 : Tree 12 := .close 23 0x40988496869480949062605250b140b186719231903184b064b093b861b460b4918487b381b3b073b671b731b031
private theorem box19941_4_gram36_checked : box19941_4_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram35_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram36_run (by decide +kernel)

private def box19941_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram35_right.bind (run row19941Orientation.signs 20 0x81308094906260529231903184b0652060b4918481735062605250b140b184b060b487b381b3b073))).map Grid.toRows)
private def box19941_4_gram37_run0 : Option (Grid 12) := box19941_4_gram37_run0Rows.map Grid.ofRows
private theorem box19941_4_gram37_run0_eq : (box19941_4_gram35_right.bind (run row19941Orientation.signs 20 0x81308094906260529231903184b0652060b4918481735062605250b140b184b060b487b381b3b073)) = box19941_4_gram37_run0 := by decide +kernel

private theorem box19941_4_gram37_run : box19941_4_gram35_right.bind (run row19941Orientation.signs 20 0x81308094906260529231903184b0652060b4918481735062605250b140b184b060b487b381b3b073) = box19941_4_gram37_run0 :=
  box19941_4_gram37_run0_eq

def box19941_4_gram37 : Tree 12 := .close 20 0x81308094906260529231903184b0652060b4918481735062605250b140b184b060b487b381b3b073
private theorem box19941_4_gram37_checked : box19941_4_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram35_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram37_run (by decide +kernel)

def box19941_4_gram35 : Tree 12 := .split 19 0xb671612061b460b4b67184b064b0612060b4605250b140b1b671b073b65270b1b251b051b731 3 11 (-145662115723984) box19941_4_gram36 box19941_4_gram37
private theorem box19941_4_gram35_checked : box19941_4_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram31_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram35_run box19941_4_gram35_left_eq box19941_4_gram35_right_eq box19941_4_gram36_checked box19941_4_gram37_checked

def box19941_4_gram31 : Tree 12 := .split 5 0xb073705175baa5b454b1 1 11 (51183144233002) box19941_4_gram32 box19941_4_gram35
private theorem box19941_4_gram31_checked : box19941_4_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram30_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram31_run box19941_4_gram31_left_eq box19941_4_gram31_right_eq box19941_4_gram32_checked box19941_4_gram35_checked

private def box19941_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram30_right.bind (run row19941Orientation.signs 17 0xa17474b1b7a174ba71bab7a474b1b74174bab7a474b1b74174bab7a474baa1b474b1))).map Grid.toRows)
private def box19941_4_gram38_run0 : Option (Grid 12) := box19941_4_gram38_run0Rows.map Grid.ofRows
private theorem box19941_4_gram38_run0_eq : (box19941_4_gram30_right.bind (run row19941Orientation.signs 17 0xa17474b1b7a174ba71bab7a474b1b74174bab7a474b1b74174bab7a474baa1b474b1)) = box19941_4_gram38_run0 := by decide +kernel

private theorem box19941_4_gram38_run : box19941_4_gram30_right.bind (run row19941Orientation.signs 17 0xa17474b1b7a174ba71bab7a474b1b74174bab7a474b1b74174bab7a474baa1b474b1) = box19941_4_gram38_run0 :=
  box19941_4_gram38_run0_eq

def box19941_4_gram38 : Tree 12 := .close 17 0xa17474b1b7a174ba71bab7a474b1b74174bab7a474b1b74174bab7a474baa1b474b1
private theorem box19941_4_gram38_checked : box19941_4_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram38_run (by decide +kernel)

def box19941_4_gram30 : Tree 12 := .split 1 0xb731 4 11 (39373272796630) box19941_4_gram31 box19941_4_gram38
private theorem box19941_4_gram30_checked : box19941_4_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram30_run box19941_4_gram30_left_eq box19941_4_gram30_right_eq box19941_4_gram31_checked box19941_4_gram38_checked

def box19941_4_gram22 : Tree 12 := .split 6 0xb0737083817393b887b3b731 1 11 (39373272796630) box19941_4_gram23 box19941_4_gram30
private theorem box19941_4_gram22_checked : box19941_4_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram22_run box19941_4_gram22_left_eq box19941_4_gram22_right_eq box19941_4_gram23_checked box19941_4_gram30_checked

private def box19941_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram21_right.bind (run row19941Orientation.signs 3 0xb073708387b3))).map Grid.toRows)
private def box19941_4_gram39_run0 : Option (Grid 12) := box19941_4_gram39_run0Rows.map Grid.ofRows
private theorem box19941_4_gram39_run0_eq : (box19941_4_gram21_right.bind (run row19941Orientation.signs 3 0xb073708387b3)) = box19941_4_gram39_run0 := by decide +kernel

private theorem box19941_4_gram39_run : box19941_4_gram21_right.bind (run row19941Orientation.signs 3 0xb073708387b3) = box19941_4_gram39_run0 :=
  box19941_4_gram39_run0_eq

private def box19941_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram39_run0 0 0 1 11 (39373272796630) false).map Grid.toRows)
private def box19941_4_gram39_left : Option (Grid 12) := box19941_4_gram39_leftRows.map Grid.ofRows
private theorem box19941_4_gram39_left_eq : splitChild? row19941Orientation.signs box19941_4_gram39_run0 0 0 1 11 (39373272796630) false = box19941_4_gram39_left := by decide +kernel

private def box19941_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram39_run0 0 0 1 11 (39373272796630) true).map Grid.toRows)
private def box19941_4_gram39_right : Option (Grid 12) := box19941_4_gram39_rightRows.map Grid.ofRows
private theorem box19941_4_gram39_right_eq : splitChild? row19941Orientation.signs box19941_4_gram39_run0 0 0 1 11 (39373272796630) true = box19941_4_gram39_right := by decide +kernel

private def box19941_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram39_left.bind (run row19941Orientation.signs 8 0xb052437181b0b210b05274b1b251b031))).map Grid.toRows)
private def box19941_4_gram40_run0 : Option (Grid 12) := box19941_4_gram40_run0Rows.map Grid.ofRows
private theorem box19941_4_gram40_run0_eq : (box19941_4_gram39_left.bind (run row19941Orientation.signs 8 0xb052437181b0b210b05274b1b251b031)) = box19941_4_gram40_run0 := by decide +kernel

private theorem box19941_4_gram40_run : box19941_4_gram39_left.bind (run row19941Orientation.signs 8 0xb052437181b0b210b05274b1b251b031) = box19941_4_gram40_run0 :=
  box19941_4_gram40_run0_eq

private def box19941_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram40_run0 0 0 4 11 (39373272796630) false).map Grid.toRows)
private def box19941_4_gram40_left : Option (Grid 12) := box19941_4_gram40_leftRows.map Grid.ofRows
private theorem box19941_4_gram40_left_eq : splitChild? row19941Orientation.signs box19941_4_gram40_run0 0 0 4 11 (39373272796630) false = box19941_4_gram40_left := by decide +kernel

private def box19941_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram40_run0 0 0 4 11 (39373272796630) true).map Grid.toRows)
private def box19941_4_gram40_right : Option (Grid 12) := box19941_4_gram40_rightRows.map Grid.ofRows
private theorem box19941_4_gram40_right_eq : splitChild? row19941Orientation.signs box19941_4_gram40_run0 0 0 4 11 (39373272796630) true = box19941_4_gram40_right := by decide +kernel

private def box19941_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram40_left.bind (run row19941Orientation.signs 4 0x543154b143b140b1))).map Grid.toRows)
private def box19941_4_gram41_run0 : Option (Grid 12) := box19941_4_gram41_run0Rows.map Grid.ofRows
private theorem box19941_4_gram41_run0_eq : (box19941_4_gram40_left.bind (run row19941Orientation.signs 4 0x543154b143b140b1)) = box19941_4_gram41_run0 := by decide +kernel

private theorem box19941_4_gram41_run : box19941_4_gram40_left.bind (run row19941Orientation.signs 4 0x543154b143b140b1) = box19941_4_gram41_run0 :=
  box19941_4_gram41_run0_eq

private def box19941_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram41_run0 0 0 3 11 (-122042372851239) false).map Grid.toRows)
private def box19941_4_gram41_left : Option (Grid 12) := box19941_4_gram41_leftRows.map Grid.ofRows
private theorem box19941_4_gram41_left_eq : splitChild? row19941Orientation.signs box19941_4_gram41_run0 0 0 3 11 (-122042372851239) false = box19941_4_gram41_left := by decide +kernel

private def box19941_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram41_run0 0 0 3 11 (-122042372851239) true).map Grid.toRows)
private def box19941_4_gram41_right : Option (Grid 12) := box19941_4_gram41_rightRows.map Grid.ofRows
private theorem box19941_4_gram41_right_eq : splitChild? row19941Orientation.signs box19941_4_gram41_run0 0 0 3 11 (-122042372851239) true = box19941_4_gram41_right := by decide +kernel

private def box19941_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram41_left.bind (run row19941Orientation.signs 27 0x60526532603253415041543140314390324093b86395429350939083b94395439062953293b8b9439543924393b8b94393b8425343b1))).map Grid.toRows)
private def box19941_4_gram42_run0 : Option (Grid 12) := box19941_4_gram42_run0Rows.map Grid.ofRows
private theorem box19941_4_gram42_run0_eq : (box19941_4_gram41_left.bind (run row19941Orientation.signs 27 0x60526532603253415041543140314390324093b86395429350939083b94395439062953293b8b9439543924393b8b94393b8425343b1)) = box19941_4_gram42_run0 := by decide +kernel

private theorem box19941_4_gram42_run : box19941_4_gram41_left.bind (run row19941Orientation.signs 27 0x60526532603253415041543140314390324093b86395429350939083b94395439062953293b8b9439543924393b8b94393b8425343b1) = box19941_4_gram42_run0 :=
  box19941_4_gram42_run0_eq

def box19941_4_gram42 : Tree 12 := .close 27 0x60526532603253415041543140314390324093b86395429350939083b94395439062953293b8b9439543924393b8b94393b8425343b1
private theorem box19941_4_gram42_checked : box19941_4_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram41_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram42_run (by decide +kernel)

private def box19941_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram41_right.bind (run row19941Orientation.signs 21 0x9083904390626052603240b143b0b130321093b8b943924350b2b05221b093b8b2534253b94343b1b031))).map Grid.toRows)
private def box19941_4_gram43_run0 : Option (Grid 12) := box19941_4_gram43_run0Rows.map Grid.ofRows
private theorem box19941_4_gram43_run0_eq : (box19941_4_gram41_right.bind (run row19941Orientation.signs 21 0x9083904390626052603240b143b0b130321093b8b943924350b2b05221b093b8b2534253b94343b1b031)) = box19941_4_gram43_run0 := by decide +kernel

private theorem box19941_4_gram43_run : box19941_4_gram41_right.bind (run row19941Orientation.signs 21 0x9083904390626052603240b143b0b130321093b8b943924350b2b05221b093b8b2534253b94343b1b031) = box19941_4_gram43_run0 :=
  box19941_4_gram43_run0_eq

def box19941_4_gram43 : Tree 12 := .close 21 0x9083904390626052603240b143b0b130321093b8b943924350b2b05221b093b8b2534253b94343b1b031
private theorem box19941_4_gram43_checked : box19941_4_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram41_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram43_run (by decide +kernel)

def box19941_4_gram41 : Tree 12 := .split 4 0x543154b143b140b1 3 11 (-122042372851239) box19941_4_gram42 box19941_4_gram43
private theorem box19941_4_gram41_checked : box19941_4_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram40_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram41_run box19941_4_gram41_left_eq box19941_4_gram41_right_eq box19941_4_gram42_checked box19941_4_gram43_checked

private def box19941_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram40_right.bind (run row19941Orientation.signs 6 0xb7a1a5b4a1b4b7a474b154b1))).map Grid.toRows)
private def box19941_4_gram44_run0 : Option (Grid 12) := box19941_4_gram44_run0Rows.map Grid.ofRows
private theorem box19941_4_gram44_run0_eq : (box19941_4_gram40_right.bind (run row19941Orientation.signs 6 0xb7a1a5b4a1b4b7a474b154b1)) = box19941_4_gram44_run0 := by decide +kernel

private theorem box19941_4_gram44_run : box19941_4_gram40_right.bind (run row19941Orientation.signs 6 0xb7a1a5b4a1b4b7a474b154b1) = box19941_4_gram44_run0 :=
  box19941_4_gram44_run0_eq

private def box19941_4_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram44_run0 0 0 3 11 (-122042372851239) false).map Grid.toRows)
private def box19941_4_gram44_left : Option (Grid 12) := box19941_4_gram44_leftRows.map Grid.ofRows
private theorem box19941_4_gram44_left_eq : splitChild? row19941Orientation.signs box19941_4_gram44_run0 0 0 3 11 (-122042372851239) false = box19941_4_gram44_left := by decide +kernel

private def box19941_4_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram44_run0 0 0 3 11 (-122042372851239) true).map Grid.toRows)
private def box19941_4_gram44_right : Option (Grid 12) := box19941_4_gram44_rightRows.map Grid.ofRows
private theorem box19941_4_gram44_right_eq : splitChild? row19941Orientation.signs box19941_4_gram44_run0 0 0 3 11 (-122042372851239) true = box19941_4_gram44_right := by decide +kernel

private def box19941_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram44_left.bind (run row19941Orientation.signs 32 0x649884968675637586946453653264988675637586946453653264988675637586946453653263756532637565326375b6526532637565326375653275ba637587b36532b7a163756532637571b385b1543175ba84b381b343b1b731))).map Grid.toRows)
private def box19941_4_gram45_run0 : Option (Grid 12) := box19941_4_gram45_run0Rows.map Grid.ofRows
private theorem box19941_4_gram45_run0_eq : (box19941_4_gram44_left.bind (run row19941Orientation.signs 32 0x649884968675637586946453653264988675637586946453653264988675637586946453653263756532637565326375b6526532637565326375653275ba637587b36532b7a163756532637571b385b1543175ba84b381b343b1b731)) = box19941_4_gram45_run0 := by decide +kernel

private def box19941_4_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram45_run0.bind (run row19941Orientation.signs 14 0x64988496867563758694645365326498867563758694645365326498))).map Grid.toRows)
private def box19941_4_gram45_run32 : Option (Grid 12) := box19941_4_gram45_run32Rows.map Grid.ofRows
private theorem box19941_4_gram45_run32_eq : (box19941_4_gram45_run0.bind (run row19941Orientation.signs 14 0x64988496867563758694645365326498867563758694645365326498)) = box19941_4_gram45_run32 := by decide +kernel

private theorem box19941_4_gram45_run : box19941_4_gram44_left.bind (run row19941Orientation.signs 46 0x649884968675637586946453653264988675637586946453653264988675637586946453653263756532637565326375b6526532637565326375653275ba637587b36532b7a163756532637571b385b1543175ba84b381b343b1b731) = box19941_4_gram45_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0x649884968675637586946453653264988675637586946453653264988675637586946453653263756532637565326375b6526532637565326375653275ba637587b36532b7a163756532637571b385b1543175ba84b381b343b1b731 box19941_4_gram45_run0_eq (box19941_4_gram45_run32_eq)

private def box19941_4_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram45_run32 0 0 4 11 (51183144233002) false).map Grid.toRows)
private def box19941_4_gram45_left : Option (Grid 12) := box19941_4_gram45_leftRows.map Grid.ofRows
private theorem box19941_4_gram45_left_eq : splitChild? row19941Orientation.signs box19941_4_gram45_run32 0 0 4 11 (51183144233002) false = box19941_4_gram45_left := by decide +kernel

private def box19941_4_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram45_run32 0 0 4 11 (51183144233002) true).map Grid.toRows)
private def box19941_4_gram45_right : Option (Grid 12) := box19941_4_gram45_rightRows.map Grid.ofRows
private theorem box19941_4_gram45_right_eq : splitChild? row19941Orientation.signs box19941_4_gram45_run32 0 0 4 11 (51183144233002) true = box19941_4_gram45_right := by decide +kernel

private def box19941_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram45_left.bind (run row19941Orientation.signs 22 0x604343626052634263b142b1b64164988496867550b4869484b3645342536153b0436152653254b143b140b1))).map Grid.toRows)
private def box19941_4_gram46_run0 : Option (Grid 12) := box19941_4_gram46_run0Rows.map Grid.ofRows
private theorem box19941_4_gram46_run0_eq : (box19941_4_gram45_left.bind (run row19941Orientation.signs 22 0x604343626052634263b142b1b64164988496867550b4869484b3645342536153b0436152653254b143b140b1)) = box19941_4_gram46_run0 := by decide +kernel

private theorem box19941_4_gram46_run : box19941_4_gram45_left.bind (run row19941Orientation.signs 22 0x604343626052634263b142b1b64164988496867550b4869484b3645342536153b0436152653254b143b140b1) = box19941_4_gram46_run0 :=
  box19941_4_gram46_run0_eq

def box19941_4_gram46 : Tree 12 := .close 22 0x604343626052634263b142b1b64164988496867550b4869484b3645342536153b0436152653254b143b140b1
private theorem box19941_4_gram46_checked : box19941_4_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram45_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram46_run (by decide +kernel)

private def box19941_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram45_right.bind (run row19941Orientation.signs 20 0x649884968675869487b364536532b7a1854154316498849686756375a1b4869484b36453653243b1))).map Grid.toRows)
private def box19941_4_gram47_run0 : Option (Grid 12) := box19941_4_gram47_run0Rows.map Grid.ofRows
private theorem box19941_4_gram47_run0_eq : (box19941_4_gram45_right.bind (run row19941Orientation.signs 20 0x649884968675869487b364536532b7a1854154316498849686756375a1b4869484b36453653243b1)) = box19941_4_gram47_run0 := by decide +kernel

private theorem box19941_4_gram47_run : box19941_4_gram45_right.bind (run row19941Orientation.signs 20 0x649884968675869487b364536532b7a1854154316498849686756375a1b4869484b36453653243b1) = box19941_4_gram47_run0 :=
  box19941_4_gram47_run0_eq

def box19941_4_gram47 : Tree 12 := .close 20 0x649884968675869487b364536532b7a1854154316498849686756375a1b4869484b36453653243b1
private theorem box19941_4_gram47_checked : box19941_4_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram45_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram47_run (by decide +kernel)

def box19941_4_gram45 : Tree 12 := .split 46 0x649884968675637586946453653264988675637586946453653264988675637586946453653263756532637565326375b6526532637565326375653275ba637587b36532b7a163756532637571b385b1543175ba84b381b343b1b731 4 11 (51183144233002) box19941_4_gram46 box19941_4_gram47
private theorem box19941_4_gram45_checked : box19941_4_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram44_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram45_run box19941_4_gram45_left_eq box19941_4_gram45_right_eq box19941_4_gram46_checked box19941_4_gram47_checked

private def box19941_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram44_right.bind (run row19941Orientation.signs 20 0x312032b553b454b3b453536254b143b143b0b13053103210215350b2b05221b032b5b25340b1b031))).map Grid.toRows)
private def box19941_4_gram48_run0 : Option (Grid 12) := box19941_4_gram48_run0Rows.map Grid.ofRows
private theorem box19941_4_gram48_run0_eq : (box19941_4_gram44_right.bind (run row19941Orientation.signs 20 0x312032b553b454b3b453536254b143b143b0b13053103210215350b2b05221b032b5b25340b1b031)) = box19941_4_gram48_run0 := by decide +kernel

private theorem box19941_4_gram48_run : box19941_4_gram44_right.bind (run row19941Orientation.signs 20 0x312032b553b454b3b453536254b143b143b0b13053103210215350b2b05221b032b5b25340b1b031) = box19941_4_gram48_run0 :=
  box19941_4_gram48_run0_eq

def box19941_4_gram48 : Tree 12 := .close 20 0x312032b553b454b3b453536254b143b143b0b13053103210215350b2b05221b032b5b25340b1b031
private theorem box19941_4_gram48_checked : box19941_4_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram44_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram48_run (by decide +kernel)

def box19941_4_gram44 : Tree 12 := .split 6 0xb7a1a5b4a1b4b7a474b154b1 3 11 (-122042372851239) box19941_4_gram45 box19941_4_gram48
private theorem box19941_4_gram44_checked : box19941_4_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram40_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram44_run box19941_4_gram44_left_eq box19941_4_gram44_right_eq box19941_4_gram45_checked box19941_4_gram48_checked

def box19941_4_gram40 : Tree 12 := .split 8 0xb052437181b0b210b05274b1b251b031 4 11 (39373272796630) box19941_4_gram41 box19941_4_gram44
private theorem box19941_4_gram40_checked : box19941_4_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram39_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram40_run box19941_4_gram40_left_eq box19941_4_gram40_right_eq box19941_4_gram41_checked box19941_4_gram44_checked

private def box19941_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram39_right.bind (run row19941Orientation.signs 2 0xb073b731))).map Grid.toRows)
private def box19941_4_gram49_run0 : Option (Grid 12) := box19941_4_gram49_run0Rows.map Grid.ofRows
private theorem box19941_4_gram49_run0_eq : (box19941_4_gram39_right.bind (run row19941Orientation.signs 2 0xb073b731)) = box19941_4_gram49_run0 := by decide +kernel

private theorem box19941_4_gram49_run : box19941_4_gram39_right.bind (run row19941Orientation.signs 2 0xb073b731) = box19941_4_gram49_run0 :=
  box19941_4_gram49_run0_eq

private def box19941_4_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram49_run0 0 0 4 11 (39373272796630) false).map Grid.toRows)
private def box19941_4_gram49_left : Option (Grid 12) := box19941_4_gram49_leftRows.map Grid.ofRows
private theorem box19941_4_gram49_left_eq : splitChild? row19941Orientation.signs box19941_4_gram49_run0 0 0 4 11 (39373272796630) false = box19941_4_gram49_left := by decide +kernel

private def box19941_4_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram49_run0 0 0 4 11 (39373272796630) true).map Grid.toRows)
private def box19941_4_gram49_right : Option (Grid 12) := box19941_4_gram49_rightRows.map Grid.ofRows
private theorem box19941_4_gram49_right_eq : splitChild? row19941Orientation.signs box19941_4_gram49_run0 0 0 4 11 (39373272796630) true = box19941_4_gram49_right := by decide +kernel

private theorem box19941_4_gram50_run : box19941_4_gram49_left.bind (run row19941Orientation.signs 0 0x0) = box19941_4_gram49_left :=
  run_from_zero row19941Orientation.signs 0 box19941_4_gram49_left

private def box19941_4_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram49_left 0 0 1 11 (51183144233002) false).map Grid.toRows)
private def box19941_4_gram50_left : Option (Grid 12) := box19941_4_gram50_leftRows.map Grid.ofRows
private theorem box19941_4_gram50_left_eq : splitChild? row19941Orientation.signs box19941_4_gram49_left 0 0 1 11 (51183144233002) false = box19941_4_gram50_left := by decide +kernel

private def box19941_4_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram49_left 0 0 1 11 (51183144233002) true).map Grid.toRows)
private def box19941_4_gram50_right : Option (Grid 12) := box19941_4_gram50_rightRows.map Grid.ofRows
private theorem box19941_4_gram50_right_eq : splitChild? row19941Orientation.signs box19941_4_gram49_left 0 0 1 11 (51183144233002) true = box19941_4_gram50_right := by decide +kernel

private def box19941_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram50_left.bind (run row19941Orientation.signs 7 0x536253b13250531050b1b051b031))).map Grid.toRows)
private def box19941_4_gram51_run0 : Option (Grid 12) := box19941_4_gram51_run0Rows.map Grid.ofRows
private theorem box19941_4_gram51_run0_eq : (box19941_4_gram50_left.bind (run row19941Orientation.signs 7 0x536253b13250531050b1b051b031)) = box19941_4_gram51_run0 := by decide +kernel

private theorem box19941_4_gram51_run : box19941_4_gram50_left.bind (run row19941Orientation.signs 7 0x536253b13250531050b1b051b031) = box19941_4_gram51_run0 :=
  box19941_4_gram51_run0_eq

def box19941_4_gram51 : Tree 12 := .close 7 0x536253b13250531050b1b051b031
private theorem box19941_4_gram51_checked : box19941_4_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram50_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram51_run (by decide +kernel)

private def box19941_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram50_right.bind (run row19941Orientation.signs 30 0xb073705175bab75475bab754743075bab7547051743075bab7547051743075bab7544031743043714351705175baa5b4b65274b154b1b251b051b731))).map Grid.toRows)
private def box19941_4_gram52_run0 : Option (Grid 12) := box19941_4_gram52_run0Rows.map Grid.ofRows
private theorem box19941_4_gram52_run0_eq : (box19941_4_gram50_right.bind (run row19941Orientation.signs 30 0xb073705175bab75475bab754743075bab7547051743075bab7547051743075bab7544031743043714351705175baa5b4b65274b154b1b251b051b731)) = box19941_4_gram52_run0 := by decide +kernel

private theorem box19941_4_gram52_run : box19941_4_gram50_right.bind (run row19941Orientation.signs 30 0xb073705175bab75475bab754743075bab7547051743075bab7547051743075bab7544031743043714351705175baa5b4b65274b154b1b251b051b731) = box19941_4_gram52_run0 :=
  box19941_4_gram52_run0_eq

private def box19941_4_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram52_run0 0 0 3 11 (-122042372851239) false).map Grid.toRows)
private def box19941_4_gram52_left : Option (Grid 12) := box19941_4_gram52_leftRows.map Grid.ofRows
private theorem box19941_4_gram52_left_eq : splitChild? row19941Orientation.signs box19941_4_gram52_run0 0 0 3 11 (-122042372851239) false = box19941_4_gram52_left := by decide +kernel

private def box19941_4_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram52_run0 0 0 3 11 (-122042372851239) true).map Grid.toRows)
private def box19941_4_gram52_right : Option (Grid 12) := box19941_4_gram52_rightRows.map Grid.ofRows
private theorem box19941_4_gram52_right_eq : splitChild? row19941Orientation.signs box19941_4_gram52_run0 0 0 3 11 (-122042372851239) true = box19941_4_gram52_right := by decide +kernel

private def box19941_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram52_left.bind (run row19941Orientation.signs 23 0xb064b65454b3b6526052653243b1b6716351b25164b043b061b02150b73060b4605270b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_4_gram53_run0 : Option (Grid 12) := box19941_4_gram53_run0Rows.map Grid.ofRows
private theorem box19941_4_gram53_run0_eq : (box19941_4_gram52_left.bind (run row19941Orientation.signs 23 0xb064b65454b3b6526052653243b1b6716351b25164b043b061b02150b73060b4605270b150b140b1b671b731b031)) = box19941_4_gram53_run0 := by decide +kernel

private theorem box19941_4_gram53_run : box19941_4_gram52_left.bind (run row19941Orientation.signs 23 0xb064b65454b3b6526052653243b1b6716351b25164b043b061b02150b73060b4605270b150b140b1b671b731b031) = box19941_4_gram53_run0 :=
  box19941_4_gram53_run0_eq

def box19941_4_gram53 : Tree 12 := .close 23 0xb064b65454b3b6526052653243b1b6716351b25164b043b061b02150b73060b4605270b150b140b1b671b731b031
private theorem box19941_4_gram53_checked : box19941_4_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram52_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram53_run (by decide +kernel)

private def box19941_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram52_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_4_gram54_run0 : Option (Grid 12) := box19941_4_gram54_run0Rows.map Grid.ofRows
private theorem box19941_4_gram54_run0_eq : (box19941_4_gram52_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_4_gram54_run0 := by decide +kernel

private theorem box19941_4_gram54_run : box19941_4_gram52_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_4_gram54_run0 :=
  box19941_4_gram54_run0_eq

def box19941_4_gram54 : Tree 12 := .close 1 0xb031
private theorem box19941_4_gram54_checked : box19941_4_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram52_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram54_run (by decide +kernel)

def box19941_4_gram52 : Tree 12 := .split 30 0xb073705175bab75475bab754743075bab7547051743075bab7547051743075bab7544031743043714351705175baa5b4b65274b154b1b251b051b731 3 11 (-122042372851239) box19941_4_gram53 box19941_4_gram54
private theorem box19941_4_gram52_checked : box19941_4_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram50_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram52_run box19941_4_gram52_left_eq box19941_4_gram52_right_eq box19941_4_gram53_checked box19941_4_gram54_checked

def box19941_4_gram50 : Tree 12 := .split 0 0x0 1 11 (51183144233002) box19941_4_gram51 box19941_4_gram52
private theorem box19941_4_gram50_checked : box19941_4_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram49_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram50_run box19941_4_gram50_left_eq box19941_4_gram50_right_eq box19941_4_gram51_checked box19941_4_gram52_checked

private theorem box19941_4_gram55_run : box19941_4_gram49_right.bind (run row19941Orientation.signs 0 0x0) = box19941_4_gram49_right :=
  run_from_zero row19941Orientation.signs 0 box19941_4_gram49_right

private def box19941_4_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram49_right 0 0 1 11 (51183144233002) false).map Grid.toRows)
private def box19941_4_gram55_left : Option (Grid 12) := box19941_4_gram55_leftRows.map Grid.ofRows
private theorem box19941_4_gram55_left_eq : splitChild? row19941Orientation.signs box19941_4_gram49_right 0 0 1 11 (51183144233002) false = box19941_4_gram55_left := by decide +kernel

private def box19941_4_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram49_right 0 0 1 11 (51183144233002) true).map Grid.toRows)
private def box19941_4_gram55_right : Option (Grid 12) := box19941_4_gram55_rightRows.map Grid.ofRows
private theorem box19941_4_gram55_right_eq : splitChild? row19941Orientation.signs box19941_4_gram49_right 0 0 1 11 (51183144233002) true = box19941_4_gram55_right := by decide +kernel

private def box19941_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram55_left.bind (run row19941Orientation.signs 7 0x536253b13250531050b1b051b031))).map Grid.toRows)
private def box19941_4_gram56_run0 : Option (Grid 12) := box19941_4_gram56_run0Rows.map Grid.ofRows
private theorem box19941_4_gram56_run0_eq : (box19941_4_gram55_left.bind (run row19941Orientation.signs 7 0x536253b13250531050b1b051b031)) = box19941_4_gram56_run0 := by decide +kernel

private theorem box19941_4_gram56_run : box19941_4_gram55_left.bind (run row19941Orientation.signs 7 0x536253b13250531050b1b051b031) = box19941_4_gram56_run0 :=
  box19941_4_gram56_run0_eq

def box19941_4_gram56 : Tree 12 := .close 7 0x536253b13250531050b1b051b031
private theorem box19941_4_gram56_checked : box19941_4_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram55_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram56_run (by decide +kernel)

private def box19941_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram55_right.bind (run row19941Orientation.signs 32 0xb064b65260526532b671b25164b061b02150b7306320b310605250b140b1b671b031703171bab754b073705175ba74baa5b4a1b4b65274b154b1b251b051b731))).map Grid.toRows)
private def box19941_4_gram57_run0 : Option (Grid 12) := box19941_4_gram57_run0Rows.map Grid.ofRows
private theorem box19941_4_gram57_run0_eq : (box19941_4_gram55_right.bind (run row19941Orientation.signs 32 0xb064b65260526532b671b25164b061b02150b7306320b310605250b140b1b671b031703171bab754b073705175ba74baa5b4a1b4b65274b154b1b251b051b731)) = box19941_4_gram57_run0 := by decide +kernel

private theorem box19941_4_gram57_run : box19941_4_gram55_right.bind (run row19941Orientation.signs 32 0xb064b65260526532b671b25164b061b02150b7306320b310605250b140b1b671b031703171bab754b073705175ba74baa5b4a1b4b65274b154b1b251b051b731) = box19941_4_gram57_run0 :=
  box19941_4_gram57_run0_eq

def box19941_4_gram57 : Tree 12 := .close 32 0xb064b65260526532b671b25164b061b02150b7306320b310605250b140b1b671b031703171bab754b073705175ba74baa5b4a1b4b65274b154b1b251b051b731
private theorem box19941_4_gram57_checked : box19941_4_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram55_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram57_run (by decide +kernel)

def box19941_4_gram55 : Tree 12 := .split 0 0x0 1 11 (51183144233002) box19941_4_gram56 box19941_4_gram57
private theorem box19941_4_gram55_checked : box19941_4_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram49_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram55_run box19941_4_gram55_left_eq box19941_4_gram55_right_eq box19941_4_gram56_checked box19941_4_gram57_checked

def box19941_4_gram49 : Tree 12 := .split 2 0xb073b731 4 11 (39373272796630) box19941_4_gram50 box19941_4_gram55
private theorem box19941_4_gram49_checked : box19941_4_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram39_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram49_run box19941_4_gram49_left_eq box19941_4_gram49_right_eq box19941_4_gram50_checked box19941_4_gram55_checked

def box19941_4_gram39 : Tree 12 := .split 3 0xb073708387b3 1 11 (39373272796630) box19941_4_gram40 box19941_4_gram49
private theorem box19941_4_gram39_checked : box19941_4_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram21_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram39_run box19941_4_gram39_left_eq box19941_4_gram39_right_eq box19941_4_gram40_checked box19941_4_gram49_checked

def box19941_4_gram21 : Tree 12 := .split 0 0x0 3 11 (-133852244287611) box19941_4_gram22 box19941_4_gram39
theorem box19941_4_gram21_checked : box19941_4_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram21_run box19941_4_gram21_left_eq box19941_4_gram21_right_eq box19941_4_gram22_checked box19941_4_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
