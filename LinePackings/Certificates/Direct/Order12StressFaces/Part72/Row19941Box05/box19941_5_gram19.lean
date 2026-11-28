module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box05.Bounds

/-! # Gram checks for row 19941 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_5_gram19_run : box19941_5_gram18_left.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram18_left :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram18_left

private def box19941_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram18_left 0 0 1 11 (39866347068118) false).map Grid.toRows)
private def box19941_5_gram19_left : Option (Grid 12) := box19941_5_gram19_leftRows.map Grid.ofRows
private theorem box19941_5_gram19_left_eq : splitChild? row19941Orientation.signs box19941_5_gram18_left 0 0 1 11 (39866347068118) false = box19941_5_gram19_left := by decide +kernel

private def box19941_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram18_left 0 0 1 11 (39866347068118) true).map Grid.toRows)
private def box19941_5_gram19_right : Option (Grid 12) := box19941_5_gram19_rightRows.map Grid.ofRows
private theorem box19941_5_gram19_right_eq : splitChild? row19941Orientation.signs box19941_5_gram18_left 0 0 1 11 (39866347068118) true = box19941_5_gram19_right := by decide +kernel

private def box19941_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram19_left.bind (run row19941Orientation.signs 5 0x4371b652b05274b1b251))).map Grid.toRows)
private def box19941_5_gram20_run0 : Option (Grid 12) := box19941_5_gram20_run0Rows.map Grid.ofRows
private theorem box19941_5_gram20_run0_eq : (box19941_5_gram19_left.bind (run row19941Orientation.signs 5 0x4371b652b05274b1b251)) = box19941_5_gram20_run0 := by decide +kernel

private theorem box19941_5_gram20_run : box19941_5_gram19_left.bind (run row19941Orientation.signs 5 0x4371b652b05274b1b251) = box19941_5_gram20_run0 :=
  box19941_5_gram20_run0_eq

private def box19941_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram20_run0 0 0 3 11 (-134169114948801) false).map Grid.toRows)
private def box19941_5_gram20_left : Option (Grid 12) := box19941_5_gram20_leftRows.map Grid.ofRows
private theorem box19941_5_gram20_left_eq : splitChild? row19941Orientation.signs box19941_5_gram20_run0 0 0 3 11 (-134169114948801) false = box19941_5_gram20_left := by decide +kernel

private def box19941_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram20_run0 0 0 3 11 (-134169114948801) true).map Grid.toRows)
private def box19941_5_gram20_right : Option (Grid 12) := box19941_5_gram20_rightRows.map Grid.ofRows
private theorem box19941_5_gram20_right_eq : splitChild? row19941Orientation.signs box19941_5_gram20_run0 0 0 3 11 (-134169114948801) true = box19941_5_gram20_right := by decide +kernel

private def box19941_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram20_left.bind (run row19941Orientation.signs 6 0x7083857393b887b3b731b031))).map Grid.toRows)
private def box19941_5_gram21_run0 : Option (Grid 12) := box19941_5_gram21_run0Rows.map Grid.ofRows
private theorem box19941_5_gram21_run0_eq : (box19941_5_gram20_left.bind (run row19941Orientation.signs 6 0x7083857393b887b3b731b031)) = box19941_5_gram21_run0 := by decide +kernel

private theorem box19941_5_gram21_run : box19941_5_gram20_left.bind (run row19941Orientation.signs 6 0x7083857393b887b3b731b031) = box19941_5_gram21_run0 :=
  box19941_5_gram21_run0_eq

private def box19941_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram21_run0 0 0 4 11 (39866347068118) false).map Grid.toRows)
private def box19941_5_gram21_left : Option (Grid 12) := box19941_5_gram21_leftRows.map Grid.ofRows
private theorem box19941_5_gram21_left_eq : splitChild? row19941Orientation.signs box19941_5_gram21_run0 0 0 4 11 (39866347068118) false = box19941_5_gram21_left := by decide +kernel

private def box19941_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram21_run0 0 0 4 11 (39866347068118) true).map Grid.toRows)
private def box19941_5_gram21_right : Option (Grid 12) := box19941_5_gram21_rightRows.map Grid.ofRows
private theorem box19941_5_gram21_right_eq : splitChild? row19941Orientation.signs box19941_5_gram21_run0 0 0 4 11 (39866347068118) true = box19941_5_gram21_right := by decide +kernel

private theorem box19941_5_gram22_run : box19941_5_gram21_left.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram21_left :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram21_left

private def box19941_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram21_left 0 0 1 11 (28078501083033) false).map Grid.toRows)
private def box19941_5_gram22_left : Option (Grid 12) := box19941_5_gram22_leftRows.map Grid.ofRows
private theorem box19941_5_gram22_left_eq : splitChild? row19941Orientation.signs box19941_5_gram21_left 0 0 1 11 (28078501083033) false = box19941_5_gram22_left := by decide +kernel

private def box19941_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram21_left 0 0 1 11 (28078501083033) true).map Grid.toRows)
private def box19941_5_gram22_right : Option (Grid 12) := box19941_5_gram22_rightRows.map Grid.ofRows
private theorem box19941_5_gram22_right_eq : splitChild? row19941Orientation.signs box19941_5_gram21_left 0 0 1 11 (28078501083033) true = box19941_5_gram22_right := by decide +kernel

private def box19941_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram22_left.bind (run row19941Orientation.signs 32 0x9084409380439062605260324381502184b08490934032408130213093b890b86394809442939083b943924390626032324093b84296b943924364b093b881b34253b94343b1b67184b081b061b0431054b142b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_5_gram23_run0 : Option (Grid 12) := box19941_5_gram23_run0Rows.map Grid.ofRows
private theorem box19941_5_gram23_run0_eq : (box19941_5_gram22_left.bind (run row19941Orientation.signs 32 0x9084409380439062605260324381502184b08490934032408130213093b890b86394809442939083b943924390626032324093b84296b943924364b093b881b34253b94343b1b67184b081b061b0431054b142b140b1b671b251b731b031)) = box19941_5_gram23_run0 := by decide +kernel

private def box19941_5_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram23_run0.bind (run row19941Orientation.signs 15 0x9084409380439062605260324381502184b08490934032408130213093b8))).map Grid.toRows)
private def box19941_5_gram23_run32 : Option (Grid 12) := box19941_5_gram23_run32Rows.map Grid.ofRows
private theorem box19941_5_gram23_run32_eq : (box19941_5_gram23_run0.bind (run row19941Orientation.signs 15 0x9084409380439062605260324381502184b08490934032408130213093b8)) = box19941_5_gram23_run32 := by decide +kernel

private theorem box19941_5_gram23_run : box19941_5_gram22_left.bind (run row19941Orientation.signs 47 0x9084409380439062605260324381502184b08490934032408130213093b890b86394809442939083b943924390626032324093b84296b943924364b093b881b34253b94343b1b67184b081b061b0431054b142b140b1b671b251b731b031) = box19941_5_gram23_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x9084409380439062605260324381502184b08490934032408130213093b890b86394809442939083b943924390626032324093b84296b943924364b093b881b34253b94343b1b67184b081b061b0431054b142b140b1b671b251b731b031 box19941_5_gram23_run0_eq (box19941_5_gram23_run32_eq)

def box19941_5_gram23 : Tree 12 := .close 47 0x9084409380439062605260324381502184b08490934032408130213093b890b86394809442939083b943924390626032324093b84296b943924364b093b881b34253b94343b1b67184b081b061b0431054b142b140b1b671b251b731b031
private theorem box19941_5_gram23_checked : box19941_5_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram23_run (by decide +kernel)

private def box19941_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram22_right.bind (run row19941Orientation.signs 10 0x84b081b040b1b031b07354b170b1b671b051b731))).map Grid.toRows)
private def box19941_5_gram24_run0 : Option (Grid 12) := box19941_5_gram24_run0Rows.map Grid.ofRows
private theorem box19941_5_gram24_run0_eq : (box19941_5_gram22_right.bind (run row19941Orientation.signs 10 0x84b081b040b1b031b07354b170b1b671b051b731)) = box19941_5_gram24_run0 := by decide +kernel

private theorem box19941_5_gram24_run : box19941_5_gram22_right.bind (run row19941Orientation.signs 10 0x84b081b040b1b031b07354b170b1b671b051b731) = box19941_5_gram24_run0 :=
  box19941_5_gram24_run0_eq

private def box19941_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram24_run0 0 0 3 11 (-145956960933886) false).map Grid.toRows)
private def box19941_5_gram24_left : Option (Grid 12) := box19941_5_gram24_leftRows.map Grid.ofRows
private theorem box19941_5_gram24_left_eq : splitChild? row19941Orientation.signs box19941_5_gram24_run0 0 0 3 11 (-145956960933886) false = box19941_5_gram24_left := by decide +kernel

private def box19941_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram24_run0 0 0 3 11 (-145956960933886) true).map Grid.toRows)
private def box19941_5_gram24_right : Option (Grid 12) := box19941_5_gram24_rightRows.map Grid.ofRows
private theorem box19941_5_gram24_right_eq : splitChild? row19941Orientation.signs box19941_5_gram24_run0 0 0 3 11 (-145956960933886) true = box19941_5_gram24_right := by decide +kernel

private def box19941_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram24_left.bind (run row19941Orientation.signs 16 0xb680b64060b48694b652605250b1b251803184b064b050b481b3b671b731b031))).map Grid.toRows)
private def box19941_5_gram25_run0 : Option (Grid 12) := box19941_5_gram25_run0Rows.map Grid.ofRows
private theorem box19941_5_gram25_run0_eq : (box19941_5_gram24_left.bind (run row19941Orientation.signs 16 0xb680b64060b48694b652605250b1b251803184b064b050b481b3b671b731b031)) = box19941_5_gram25_run0 := by decide +kernel

private theorem box19941_5_gram25_run : box19941_5_gram24_left.bind (run row19941Orientation.signs 16 0xb680b64060b48694b652605250b1b251803184b064b050b481b3b671b731b031) = box19941_5_gram25_run0 :=
  box19941_5_gram25_run0_eq

def box19941_5_gram25 : Tree 12 := .close 16 0xb680b64060b48694b652605250b1b251803184b064b050b481b3b671b731b031
private theorem box19941_5_gram25_checked : box19941_5_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram25_run (by decide +kernel)

private def box19941_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram24_right.bind (run row19941Orientation.signs 22 0x6094904390626052653260b150b1b67163519231903161b093b861b450b4918481b3b94343b140b1b03164b0))).map Grid.toRows)
private def box19941_5_gram26_run0 : Option (Grid 12) := box19941_5_gram26_run0Rows.map Grid.ofRows
private theorem box19941_5_gram26_run0_eq : (box19941_5_gram24_right.bind (run row19941Orientation.signs 22 0x6094904390626052653260b150b1b67163519231903161b093b861b450b4918481b3b94343b140b1b03164b0)) = box19941_5_gram26_run0 := by decide +kernel

private theorem box19941_5_gram26_run : box19941_5_gram24_right.bind (run row19941Orientation.signs 22 0x6094904390626052653260b150b1b67163519231903161b093b861b450b4918481b3b94343b140b1b03164b0) = box19941_5_gram26_run0 :=
  box19941_5_gram26_run0_eq

def box19941_5_gram26 : Tree 12 := .close 22 0x6094904390626052653260b150b1b67163519231903161b093b861b450b4918481b3b94343b140b1b03164b0
private theorem box19941_5_gram26_checked : box19941_5_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram26_run (by decide +kernel)

def box19941_5_gram24 : Tree 12 := .split 10 0x84b081b040b1b031b07354b170b1b671b051b731 3 11 (-145956960933886) box19941_5_gram25 box19941_5_gram26
private theorem box19941_5_gram24_checked : box19941_5_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram22_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram24_run box19941_5_gram24_left_eq box19941_5_gram24_right_eq box19941_5_gram25_checked box19941_5_gram26_checked

def box19941_5_gram22 : Tree 12 := .split 0 0x0 1 11 (28078501083033) box19941_5_gram23 box19941_5_gram24
private theorem box19941_5_gram22_checked : box19941_5_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram22_run box19941_5_gram22_left_eq box19941_5_gram22_right_eq box19941_5_gram23_checked box19941_5_gram24_checked

private def box19941_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram21_right.bind (run row19941Orientation.signs 32 0x6498849686758694653264b1b671649885b7849686756375869487b361536152653264b1b7a1b67184b085b7637587b371b3b07361536152653263756532637570b140b175bab073b7a1a5b4a1b4b7a474b154b1))).map Grid.toRows)
private def box19941_5_gram27_run0 : Option (Grid 12) := box19941_5_gram27_run0Rows.map Grid.ofRows
private theorem box19941_5_gram27_run0_eq : (box19941_5_gram21_right.bind (run row19941Orientation.signs 32 0x6498849686758694653264b1b671649885b7849686756375869487b361536152653264b1b7a1b67184b085b7637587b371b3b07361536152653263756532637570b140b175bab073b7a1a5b4a1b4b7a474b154b1)) = box19941_5_gram27_run0 := by decide +kernel

private def box19941_5_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram27_run0.bind (run row19941Orientation.signs 10 0x6498849686758694653264b1b671649885b78496))).map Grid.toRows)
private def box19941_5_gram27_run32 : Option (Grid 12) := box19941_5_gram27_run32Rows.map Grid.ofRows
private theorem box19941_5_gram27_run32_eq : (box19941_5_gram27_run0.bind (run row19941Orientation.signs 10 0x6498849686758694653264b1b671649885b78496)) = box19941_5_gram27_run32 := by decide +kernel

private theorem box19941_5_gram27_run : box19941_5_gram21_right.bind (run row19941Orientation.signs 42 0x6498849686758694653264b1b671649885b7849686756375869487b361536152653264b1b7a1b67184b085b7637587b371b3b07361536152653263756532637570b140b175bab073b7a1a5b4a1b4b7a474b154b1) = box19941_5_gram27_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x6498849686758694653264b1b671649885b7849686756375869487b361536152653264b1b7a1b67184b085b7637587b371b3b07361536152653263756532637570b140b175bab073b7a1a5b4a1b4b7a474b154b1 box19941_5_gram27_run0_eq (box19941_5_gram27_run32_eq)

def box19941_5_gram27 : Tree 12 := .close 42 0x6498849686758694653264b1b671649885b7849686756375869487b361536152653264b1b7a1b67184b085b7637587b371b3b07361536152653263756532637570b140b175bab073b7a1a5b4a1b4b7a474b154b1
private theorem box19941_5_gram27_checked : box19941_5_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram27_run (by decide +kernel)

def box19941_5_gram21 : Tree 12 := .split 6 0x7083857393b887b3b731b031 4 11 (39866347068118) box19941_5_gram22 box19941_5_gram27
private theorem box19941_5_gram21_checked : box19941_5_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram21_run box19941_5_gram21_left_eq box19941_5_gram21_right_eq box19941_5_gram22_checked box19941_5_gram27_checked

private def box19941_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram20_right.bind (run row19941Orientation.signs 7 0xb052b210b05281b0b21040b1b031))).map Grid.toRows)
private def box19941_5_gram28_run0 : Option (Grid 12) := box19941_5_gram28_run0Rows.map Grid.ofRows
private theorem box19941_5_gram28_run0_eq : (box19941_5_gram20_right.bind (run row19941Orientation.signs 7 0xb052b210b05281b0b21040b1b031)) = box19941_5_gram28_run0 := by decide +kernel

private theorem box19941_5_gram28_run : box19941_5_gram20_right.bind (run row19941Orientation.signs 7 0xb052b210b05281b0b21040b1b031) = box19941_5_gram28_run0 :=
  box19941_5_gram28_run0_eq

private def box19941_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram28_run0 0 0 4 11 (39866347068118) false).map Grid.toRows)
private def box19941_5_gram28_left : Option (Grid 12) := box19941_5_gram28_leftRows.map Grid.ofRows
private theorem box19941_5_gram28_left_eq : splitChild? row19941Orientation.signs box19941_5_gram28_run0 0 0 4 11 (39866347068118) false = box19941_5_gram28_left := by decide +kernel

private def box19941_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram28_run0 0 0 4 11 (39866347068118) true).map Grid.toRows)
private def box19941_5_gram28_right : Option (Grid 12) := box19941_5_gram28_rightRows.map Grid.ofRows
private theorem box19941_5_gram28_right_eq : splitChild? row19941Orientation.signs box19941_5_gram28_run0 0 0 4 11 (39866347068118) true = box19941_5_gram28_right := by decide +kernel

private def box19941_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram28_left.bind (run row19941Orientation.signs 9 0x65326320605250b4543154b143b142b140b1))).map Grid.toRows)
private def box19941_5_gram29_run0 : Option (Grid 12) := box19941_5_gram29_run0Rows.map Grid.ofRows
private theorem box19941_5_gram29_run0_eq : (box19941_5_gram28_left.bind (run row19941Orientation.signs 9 0x65326320605250b4543154b143b142b140b1)) = box19941_5_gram29_run0 := by decide +kernel

private theorem box19941_5_gram29_run : box19941_5_gram28_left.bind (run row19941Orientation.signs 9 0x65326320605250b4543154b143b142b140b1) = box19941_5_gram29_run0 :=
  box19941_5_gram29_run0_eq

private def box19941_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram29_run0 0 0 3 11 (-122381268963716) false).map Grid.toRows)
private def box19941_5_gram29_left : Option (Grid 12) := box19941_5_gram29_leftRows.map Grid.ofRows
private theorem box19941_5_gram29_left_eq : splitChild? row19941Orientation.signs box19941_5_gram29_run0 0 0 3 11 (-122381268963716) false = box19941_5_gram29_left := by decide +kernel

private def box19941_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram29_run0 0 0 3 11 (-122381268963716) true).map Grid.toRows)
private def box19941_5_gram29_right : Option (Grid 12) := box19941_5_gram29_rightRows.map Grid.ofRows
private theorem box19941_5_gram29_right_eq : splitChild? row19941Orientation.signs box19941_5_gram29_run0 0 0 3 11 (-122381268963716) true = box19941_5_gram29_right := by decide +kernel

private def box19941_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram29_left.bind (run row19941Orientation.signs 31 0x506265326032534150415431403150214390934032402130321093b8639521b442939083b94395439062953293b8b9439543924393b8b94393b8425343b1))).map Grid.toRows)
private def box19941_5_gram30_run0 : Option (Grid 12) := box19941_5_gram30_run0Rows.map Grid.ofRows
private theorem box19941_5_gram30_run0_eq : (box19941_5_gram29_left.bind (run row19941Orientation.signs 31 0x506265326032534150415431403150214390934032402130321093b8639521b442939083b94395439062953293b8b9439543924393b8b94393b8425343b1)) = box19941_5_gram30_run0 := by decide +kernel

private theorem box19941_5_gram30_run : box19941_5_gram29_left.bind (run row19941Orientation.signs 31 0x506265326032534150415431403150214390934032402130321093b8639521b442939083b94395439062953293b8b9439543924393b8b94393b8425343b1) = box19941_5_gram30_run0 :=
  box19941_5_gram30_run0_eq

def box19941_5_gram30 : Tree 12 := .close 31 0x506265326032534150415431403150214390934032402130321093b8639521b442939083b94395439062953293b8b9439543924393b8b94393b8425343b1
private theorem box19941_5_gram30_checked : box19941_5_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram30_run (by decide +kernel)

private def box19941_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram29_right.bind (run row19941Orientation.signs 18 0x809484b380b390839062605243b093b8b943924350b2b05293b8b2534253b94343b1b031))).map Grid.toRows)
private def box19941_5_gram31_run0 : Option (Grid 12) := box19941_5_gram31_run0Rows.map Grid.ofRows
private theorem box19941_5_gram31_run0_eq : (box19941_5_gram29_right.bind (run row19941Orientation.signs 18 0x809484b380b390839062605243b093b8b943924350b2b05293b8b2534253b94343b1b031)) = box19941_5_gram31_run0 := by decide +kernel

private theorem box19941_5_gram31_run : box19941_5_gram29_right.bind (run row19941Orientation.signs 18 0x809484b380b390839062605243b093b8b943924350b2b05293b8b2534253b94343b1b031) = box19941_5_gram31_run0 :=
  box19941_5_gram31_run0_eq

def box19941_5_gram31 : Tree 12 := .close 18 0x809484b380b390839062605243b093b8b943924350b2b05293b8b2534253b94343b1b031
private theorem box19941_5_gram31_checked : box19941_5_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram31_run (by decide +kernel)

def box19941_5_gram29 : Tree 12 := .split 9 0x65326320605250b4543154b143b142b140b1 3 11 (-122381268963716) box19941_5_gram30 box19941_5_gram31
private theorem box19941_5_gram29_checked : box19941_5_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram28_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram29_run box19941_5_gram29_left_eq box19941_5_gram29_right_eq box19941_5_gram30_checked box19941_5_gram31_checked

private def box19941_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram28_right.bind (run row19941Orientation.signs 9 0xb7a1b7a4a5b174b1a1b4b7a474b154b143b0))).map Grid.toRows)
private def box19941_5_gram32_run0 : Option (Grid 12) := box19941_5_gram32_run0Rows.map Grid.ofRows
private theorem box19941_5_gram32_run0_eq : (box19941_5_gram28_right.bind (run row19941Orientation.signs 9 0xb7a1b7a4a5b174b1a1b4b7a474b154b143b0)) = box19941_5_gram32_run0 := by decide +kernel

private theorem box19941_5_gram32_run : box19941_5_gram28_right.bind (run row19941Orientation.signs 9 0xb7a1b7a4a5b174b1a1b4b7a474b154b143b0) = box19941_5_gram32_run0 :=
  box19941_5_gram32_run0_eq

private def box19941_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram32_run0 0 0 3 11 (-122381268963716) false).map Grid.toRows)
private def box19941_5_gram32_left : Option (Grid 12) := box19941_5_gram32_leftRows.map Grid.ofRows
private theorem box19941_5_gram32_left_eq : splitChild? row19941Orientation.signs box19941_5_gram32_run0 0 0 3 11 (-122381268963716) false = box19941_5_gram32_left := by decide +kernel

private def box19941_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram32_run0 0 0 3 11 (-122381268963716) true).map Grid.toRows)
private def box19941_5_gram32_right : Option (Grid 12) := box19941_5_gram32_rightRows.map Grid.ofRows
private theorem box19941_5_gram32_right_eq : splitChild? row19941Orientation.signs box19941_5_gram32_run0 0 0 3 11 (-122381268963716) true = box19941_5_gram32_right := by decide +kernel

private def box19941_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram32_left.bind (run row19941Orientation.signs 27 0x63756532637565326375653263756532637565326375653263756532637565326375653263756532637585b175ba74ba87b381b3b731))).map Grid.toRows)
private def box19941_5_gram33_run0 : Option (Grid 12) := box19941_5_gram33_run0Rows.map Grid.ofRows
private theorem box19941_5_gram33_run0_eq : (box19941_5_gram32_left.bind (run row19941Orientation.signs 27 0x63756532637565326375653263756532637565326375653263756532637565326375653263756532637585b175ba74ba87b381b3b731)) = box19941_5_gram33_run0 := by decide +kernel

private theorem box19941_5_gram33_run : box19941_5_gram32_left.bind (run row19941Orientation.signs 27 0x63756532637565326375653263756532637565326375653263756532637565326375653263756532637585b175ba74ba87b381b3b731) = box19941_5_gram33_run0 :=
  box19941_5_gram33_run0_eq

private def box19941_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram33_run0 0 0 4 11 (51654193053203) false).map Grid.toRows)
private def box19941_5_gram33_left : Option (Grid 12) := box19941_5_gram33_leftRows.map Grid.ofRows
private theorem box19941_5_gram33_left_eq : splitChild? row19941Orientation.signs box19941_5_gram33_run0 0 0 4 11 (51654193053203) false = box19941_5_gram33_left := by decide +kernel

private def box19941_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram33_run0 0 0 4 11 (51654193053203) true).map Grid.toRows)
private def box19941_5_gram33_right : Option (Grid 12) := box19941_5_gram33_rightRows.map Grid.ofRows
private theorem box19941_5_gram33_right_eq : splitChild? row19941Orientation.signs box19941_5_gram33_run0 0 0 4 11 (51654193053203) true = box19941_5_gram33_right := by decide +kernel

private def box19941_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram33_left.bind (run row19941Orientation.signs 21 0x43b884968675869487b364536532b7a1854154316498849686756375a1b4869484b36453653254b143b1))).map Grid.toRows)
private def box19941_5_gram34_run0 : Option (Grid 12) := box19941_5_gram34_run0Rows.map Grid.ofRows
private theorem box19941_5_gram34_run0_eq : (box19941_5_gram33_left.bind (run row19941Orientation.signs 21 0x43b884968675869487b364536532b7a1854154316498849686756375a1b4869484b36453653254b143b1)) = box19941_5_gram34_run0 := by decide +kernel

private theorem box19941_5_gram34_run : box19941_5_gram33_left.bind (run row19941Orientation.signs 21 0x43b884968675869487b364536532b7a1854154316498849686756375a1b4869484b36453653254b143b1) = box19941_5_gram34_run0 :=
  box19941_5_gram34_run0_eq

def box19941_5_gram34 : Tree 12 := .close 21 0x43b884968675869487b364536532b7a1854154316498849686756375a1b4869484b36453653254b143b1
private theorem box19941_5_gram34_checked : box19941_5_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram33_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram34_run (by decide +kernel)

private def box19941_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram33_right.bind (run row19941Orientation.signs 29 0x643242b1436063406498849686756375869487b3425360436052b7a140518541543175ba64988675a1b450b4b7a4869484b3645374b154b143b1))).map Grid.toRows)
private def box19941_5_gram35_run0 : Option (Grid 12) := box19941_5_gram35_run0Rows.map Grid.ofRows
private theorem box19941_5_gram35_run0_eq : (box19941_5_gram33_right.bind (run row19941Orientation.signs 29 0x643242b1436063406498849686756375869487b3425360436052b7a140518541543175ba64988675a1b450b4b7a4869484b3645374b154b143b1)) = box19941_5_gram35_run0 := by decide +kernel

private theorem box19941_5_gram35_run : box19941_5_gram33_right.bind (run row19941Orientation.signs 29 0x643242b1436063406498849686756375869487b3425360436052b7a140518541543175ba64988675a1b450b4b7a4869484b3645374b154b143b1) = box19941_5_gram35_run0 :=
  box19941_5_gram35_run0_eq

def box19941_5_gram35 : Tree 12 := .close 29 0x643242b1436063406498849686756375869487b3425360436052b7a140518541543175ba64988675a1b450b4b7a4869484b3645374b154b143b1
private theorem box19941_5_gram35_checked : box19941_5_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram33_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram35_run (by decide +kernel)

def box19941_5_gram33 : Tree 12 := .split 27 0x63756532637565326375653263756532637565326375653263756532637565326375653263756532637585b175ba74ba87b381b3b731 4 11 (51654193053203) box19941_5_gram34 box19941_5_gram35
private theorem box19941_5_gram33_checked : box19941_5_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram32_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram33_run box19941_5_gram33_left_eq box19941_5_gram33_right_eq box19941_5_gram34_checked box19941_5_gram35_checked

private def box19941_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram32_right.bind (run row19941Orientation.signs 32 0xb63161b0b64063406498869484b3865260526532603240b1b67184b043b082b064306320321085b382b380b350b2b0526052405185418231502121b084b354b381b3b25343b1b031))).map Grid.toRows)
private def box19941_5_gram36_run0 : Option (Grid 12) := box19941_5_gram36_run0Rows.map Grid.ofRows
private theorem box19941_5_gram36_run0_eq : (box19941_5_gram32_right.bind (run row19941Orientation.signs 32 0xb63161b0b64063406498869484b3865260526532603240b1b67184b043b082b064306320321085b382b380b350b2b0526052405185418231502121b084b354b381b3b25343b1b031)) = box19941_5_gram36_run0 := by decide +kernel

private def box19941_5_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram36_run0.bind (run row19941Orientation.signs 4 0xb63161b0b6406340))).map Grid.toRows)
private def box19941_5_gram36_run32 : Option (Grid 12) := box19941_5_gram36_run32Rows.map Grid.ofRows
private theorem box19941_5_gram36_run32_eq : (box19941_5_gram36_run0.bind (run row19941Orientation.signs 4 0xb63161b0b6406340)) = box19941_5_gram36_run32 := by decide +kernel

private theorem box19941_5_gram36_run : box19941_5_gram32_right.bind (run row19941Orientation.signs 36 0xb63161b0b64063406498869484b3865260526532603240b1b67184b043b082b064306320321085b382b380b350b2b0526052405185418231502121b084b354b381b3b25343b1b031) = box19941_5_gram36_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0xb63161b0b64063406498869484b3865260526532603240b1b67184b043b082b064306320321085b382b380b350b2b0526052405185418231502121b084b354b381b3b25343b1b031 box19941_5_gram36_run0_eq (box19941_5_gram36_run32_eq)

def box19941_5_gram36 : Tree 12 := .close 36 0xb63161b0b64063406498869484b3865260526532603240b1b67184b043b082b064306320321085b382b380b350b2b0526052405185418231502121b084b354b381b3b25343b1b031
private theorem box19941_5_gram36_checked : box19941_5_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram36_run (by decide +kernel)

def box19941_5_gram32 : Tree 12 := .split 9 0xb7a1b7a4a5b174b1a1b4b7a474b154b143b0 3 11 (-122381268963716) box19941_5_gram33 box19941_5_gram36
private theorem box19941_5_gram32_checked : box19941_5_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram28_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram32_run box19941_5_gram32_left_eq box19941_5_gram32_right_eq box19941_5_gram33_checked box19941_5_gram36_checked

def box19941_5_gram28 : Tree 12 := .split 7 0xb052b210b05281b0b21040b1b031 4 11 (39866347068118) box19941_5_gram29 box19941_5_gram32
private theorem box19941_5_gram28_checked : box19941_5_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram28_run box19941_5_gram28_left_eq box19941_5_gram28_right_eq box19941_5_gram29_checked box19941_5_gram32_checked

def box19941_5_gram20 : Tree 12 := .split 5 0x4371b652b05274b1b251 3 11 (-134169114948801) box19941_5_gram21 box19941_5_gram28
private theorem box19941_5_gram20_checked : box19941_5_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram20_run box19941_5_gram20_left_eq box19941_5_gram20_right_eq box19941_5_gram21_checked box19941_5_gram28_checked

private def box19941_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram19_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_5_gram37_run0 : Option (Grid 12) := box19941_5_gram37_run0Rows.map Grid.ofRows
private theorem box19941_5_gram37_run0_eq : (box19941_5_gram19_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_5_gram37_run0 := by decide +kernel

private theorem box19941_5_gram37_run : box19941_5_gram19_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_5_gram37_run0 :=
  box19941_5_gram37_run0_eq

private def box19941_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram37_run0 0 0 3 11 (-134169114948801) false).map Grid.toRows)
private def box19941_5_gram37_left : Option (Grid 12) := box19941_5_gram37_leftRows.map Grid.ofRows
private theorem box19941_5_gram37_left_eq : splitChild? row19941Orientation.signs box19941_5_gram37_run0 0 0 3 11 (-134169114948801) false = box19941_5_gram37_left := by decide +kernel

private def box19941_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram37_run0 0 0 3 11 (-134169114948801) true).map Grid.toRows)
private def box19941_5_gram37_right : Option (Grid 12) := box19941_5_gram37_rightRows.map Grid.ofRows
private theorem box19941_5_gram37_right_eq : splitChild? row19941Orientation.signs box19941_5_gram37_run0 0 0 3 11 (-134169114948801) true = box19941_5_gram37_right := by decide +kernel

private def box19941_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram37_left.bind (run row19941Orientation.signs 5 0x817393b887b381b3b731))).map Grid.toRows)
private def box19941_5_gram38_run0 : Option (Grid 12) := box19941_5_gram38_run0Rows.map Grid.ofRows
private theorem box19941_5_gram38_run0_eq : (box19941_5_gram37_left.bind (run row19941Orientation.signs 5 0x817393b887b381b3b731)) = box19941_5_gram38_run0 := by decide +kernel

private theorem box19941_5_gram38_run : box19941_5_gram37_left.bind (run row19941Orientation.signs 5 0x817393b887b381b3b731) = box19941_5_gram38_run0 :=
  box19941_5_gram38_run0_eq

private def box19941_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram38_run0 0 0 4 11 (39866347068118) false).map Grid.toRows)
private def box19941_5_gram38_left : Option (Grid 12) := box19941_5_gram38_leftRows.map Grid.ofRows
private theorem box19941_5_gram38_left_eq : splitChild? row19941Orientation.signs box19941_5_gram38_run0 0 0 4 11 (39866347068118) false = box19941_5_gram38_left := by decide +kernel

private def box19941_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram38_run0 0 0 4 11 (39866347068118) true).map Grid.toRows)
private def box19941_5_gram38_right : Option (Grid 12) := box19941_5_gram38_rightRows.map Grid.ofRows
private theorem box19941_5_gram38_right_eq : splitChild? row19941Orientation.signs box19941_5_gram38_run0 0 0 4 11 (39866347068118) true = box19941_5_gram38_right := by decide +kernel

private def box19941_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram38_left.bind (run row19941Orientation.signs 5 0xb073705175baa5b454b1))).map Grid.toRows)
private def box19941_5_gram39_run0 : Option (Grid 12) := box19941_5_gram39_run0Rows.map Grid.ofRows
private theorem box19941_5_gram39_run0_eq : (box19941_5_gram38_left.bind (run row19941Orientation.signs 5 0xb073705175baa5b454b1)) = box19941_5_gram39_run0 := by decide +kernel

private theorem box19941_5_gram39_run : box19941_5_gram38_left.bind (run row19941Orientation.signs 5 0xb073705175baa5b454b1) = box19941_5_gram39_run0 :=
  box19941_5_gram39_run0_eq

private def box19941_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram39_run0 0 0 1 11 (51654193053203) false).map Grid.toRows)
private def box19941_5_gram39_left : Option (Grid 12) := box19941_5_gram39_leftRows.map Grid.ofRows
private theorem box19941_5_gram39_left_eq : splitChild? row19941Orientation.signs box19941_5_gram39_run0 0 0 1 11 (51654193053203) false = box19941_5_gram39_left := by decide +kernel

private def box19941_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram39_run0 0 0 1 11 (51654193053203) true).map Grid.toRows)
private def box19941_5_gram39_right : Option (Grid 12) := box19941_5_gram39_rightRows.map Grid.ofRows
private theorem box19941_5_gram39_right_eq : splitChild? row19941Orientation.signs box19941_5_gram39_run0 0 0 1 11 (51654193053203) true = box19941_5_gram39_right := by decide +kernel

private def box19941_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram39_left.bind (run row19941Orientation.signs 19 0xb67190419184653284b063206120605250b140b14351b073b65274b154b170b1b251b051b731))).map Grid.toRows)
private def box19941_5_gram40_run0 : Option (Grid 12) := box19941_5_gram40_run0Rows.map Grid.ofRows
private theorem box19941_5_gram40_run0_eq : (box19941_5_gram39_left.bind (run row19941Orientation.signs 19 0xb67190419184653284b063206120605250b140b14351b073b65274b154b170b1b251b051b731)) = box19941_5_gram40_run0 := by decide +kernel

private theorem box19941_5_gram40_run : box19941_5_gram39_left.bind (run row19941Orientation.signs 19 0xb67190419184653284b063206120605250b140b14351b073b65274b154b170b1b251b051b731) = box19941_5_gram40_run0 :=
  box19941_5_gram40_run0_eq

private def box19941_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram40_run0 0 0 3 11 (-145956960933886) false).map Grid.toRows)
private def box19941_5_gram40_left : Option (Grid 12) := box19941_5_gram40_leftRows.map Grid.ofRows
private theorem box19941_5_gram40_left_eq : splitChild? row19941Orientation.signs box19941_5_gram40_run0 0 0 3 11 (-145956960933886) false = box19941_5_gram40_left := by decide +kernel

private def box19941_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram40_run0 0 0 3 11 (-145956960933886) true).map Grid.toRows)
private def box19941_5_gram40_right : Option (Grid 12) := box19941_5_gram40_rightRows.map Grid.ofRows
private theorem box19941_5_gram40_right_eq : splitChild? row19941Orientation.signs box19941_5_gram40_run0 0 0 3 11 (-145956960933886) true = box19941_5_gram40_right := by decide +kernel

private def box19941_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram40_left.bind (run row19941Orientation.signs 20 0x409880949062923191848173605250b140b1903184b093b860b487b381b3b07370b1b671b731b031))).map Grid.toRows)
private def box19941_5_gram41_run0 : Option (Grid 12) := box19941_5_gram41_run0Rows.map Grid.ofRows
private theorem box19941_5_gram41_run0_eq : (box19941_5_gram40_left.bind (run row19941Orientation.signs 20 0x409880949062923191848173605250b140b1903184b093b860b487b381b3b07370b1b671b731b031)) = box19941_5_gram41_run0 := by decide +kernel

private theorem box19941_5_gram41_run : box19941_5_gram40_left.bind (run row19941Orientation.signs 20 0x409880949062923191848173605250b140b1903184b093b860b487b381b3b07370b1b671b731b031) = box19941_5_gram41_run0 :=
  box19941_5_gram41_run0_eq

def box19941_5_gram41 : Tree 12 := .close 20 0x409880949062923191848173605250b140b1903184b093b860b487b381b3b07370b1b671b731b031
private theorem box19941_5_gram41_checked : box19941_5_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram40_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram41_run (by decide +kernel)

private def box19941_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram40_right.bind (run row19941Orientation.signs 28 0x9340431093b84096907660b4908497646052653243b1b6716351904184b064b061b0b94074304310918481b39062605270b150b140b1b031))).map Grid.toRows)
private def box19941_5_gram42_run0 : Option (Grid 12) := box19941_5_gram42_run0Rows.map Grid.ofRows
private theorem box19941_5_gram42_run0_eq : (box19941_5_gram40_right.bind (run row19941Orientation.signs 28 0x9340431093b84096907660b4908497646052653243b1b6716351904184b064b061b0b94074304310918481b39062605270b150b140b1b031)) = box19941_5_gram42_run0 := by decide +kernel

private theorem box19941_5_gram42_run : box19941_5_gram40_right.bind (run row19941Orientation.signs 28 0x9340431093b84096907660b4908497646052653243b1b6716351904184b064b061b0b94074304310918481b39062605270b150b140b1b031) = box19941_5_gram42_run0 :=
  box19941_5_gram42_run0_eq

def box19941_5_gram42 : Tree 12 := .close 28 0x9340431093b84096907660b4908497646052653243b1b6716351904184b064b061b0b94074304310918481b39062605270b150b140b1b031
private theorem box19941_5_gram42_checked : box19941_5_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram40_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram42_run (by decide +kernel)

def box19941_5_gram40 : Tree 12 := .split 19 0xb67190419184653284b063206120605250b140b14351b073b65274b154b170b1b251b051b731 3 11 (-145956960933886) box19941_5_gram41 box19941_5_gram42
private theorem box19941_5_gram40_checked : box19941_5_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram39_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram40_run box19941_5_gram40_left_eq box19941_5_gram40_right_eq box19941_5_gram41_checked box19941_5_gram42_checked

private def box19941_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram39_right.bind (run row19941Orientation.signs 26 0x869464b1b671612061b460b464b1b67184b0612061b460b47183605264b150b140b1b67181b3b073b65254b170b1b251b051b731))).map Grid.toRows)
private def box19941_5_gram43_run0 : Option (Grid 12) := box19941_5_gram43_run0Rows.map Grid.ofRows
private theorem box19941_5_gram43_run0_eq : (box19941_5_gram39_right.bind (run row19941Orientation.signs 26 0x869464b1b671612061b460b464b1b67184b0612061b460b47183605264b150b140b1b67181b3b073b65254b170b1b251b051b731)) = box19941_5_gram43_run0 := by decide +kernel

private theorem box19941_5_gram43_run : box19941_5_gram39_right.bind (run row19941Orientation.signs 26 0x869464b1b671612061b460b464b1b67184b0612061b460b47183605264b150b140b1b67181b3b073b65254b170b1b251b051b731) = box19941_5_gram43_run0 :=
  box19941_5_gram43_run0_eq

private def box19941_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram43_run0 0 0 3 11 (-145956960933886) false).map Grid.toRows)
private def box19941_5_gram43_left : Option (Grid 12) := box19941_5_gram43_leftRows.map Grid.ofRows
private theorem box19941_5_gram43_left_eq : splitChild? row19941Orientation.signs box19941_5_gram43_run0 0 0 3 11 (-145956960933886) false = box19941_5_gram43_left := by decide +kernel

private def box19941_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram43_run0 0 0 3 11 (-145956960933886) true).map Grid.toRows)
private def box19941_5_gram43_right : Option (Grid 12) := box19941_5_gram43_rightRows.map Grid.ofRows
private theorem box19941_5_gram43_right_eq : splitChild? row19941Orientation.signs box19941_5_gram43_run0 0 0 3 11 (-145956960933886) true = box19941_5_gram43_right := by decide +kernel

private def box19941_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram43_left.bind (run row19941Orientation.signs 27 0x40988496869480949062605250b140b186719231903184b064b021306120321093b860b4918487b381b3b073215353b1b671b731b031))).map Grid.toRows)
private def box19941_5_gram44_run0 : Option (Grid 12) := box19941_5_gram44_run0Rows.map Grid.ofRows
private theorem box19941_5_gram44_run0_eq : (box19941_5_gram43_left.bind (run row19941Orientation.signs 27 0x40988496869480949062605250b140b186719231903184b064b021306120321093b860b4918487b381b3b073215353b1b671b731b031)) = box19941_5_gram44_run0 := by decide +kernel

private theorem box19941_5_gram44_run : box19941_5_gram43_left.bind (run row19941Orientation.signs 27 0x40988496869480949062605250b140b186719231903184b064b021306120321093b860b4918487b381b3b073215353b1b671b731b031) = box19941_5_gram44_run0 :=
  box19941_5_gram44_run0_eq

def box19941_5_gram44 : Tree 12 := .close 27 0x40988496869480949062605250b140b186719231903184b064b021306120321093b860b4918487b381b3b073215353b1b671b731b031
private theorem box19941_5_gram44_checked : box19941_5_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram43_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram44_run (by decide +kernel)

private def box19941_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram43_right.bind (run row19941Orientation.signs 25 0x809480b390626052b0519231903184b060b49184b054506284b0b68060b48694817350b140b184b0b68060b487b381b3b073))).map Grid.toRows)
private def box19941_5_gram45_run0 : Option (Grid 12) := box19941_5_gram45_run0Rows.map Grid.ofRows
private theorem box19941_5_gram45_run0_eq : (box19941_5_gram43_right.bind (run row19941Orientation.signs 25 0x809480b390626052b0519231903184b060b49184b054506284b0b68060b48694817350b140b184b0b68060b487b381b3b073)) = box19941_5_gram45_run0 := by decide +kernel

private theorem box19941_5_gram45_run : box19941_5_gram43_right.bind (run row19941Orientation.signs 25 0x809480b390626052b0519231903184b060b49184b054506284b0b68060b48694817350b140b184b0b68060b487b381b3b073) = box19941_5_gram45_run0 :=
  box19941_5_gram45_run0_eq

def box19941_5_gram45 : Tree 12 := .close 25 0x809480b390626052b0519231903184b060b49184b054506284b0b68060b48694817350b140b184b0b68060b487b381b3b073
private theorem box19941_5_gram45_checked : box19941_5_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram43_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram45_run (by decide +kernel)

def box19941_5_gram43 : Tree 12 := .split 26 0x869464b1b671612061b460b464b1b67184b0612061b460b47183605264b150b140b1b67181b3b073b65254b170b1b251b051b731 3 11 (-145956960933886) box19941_5_gram44 box19941_5_gram45
private theorem box19941_5_gram43_checked : box19941_5_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram39_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram43_run box19941_5_gram43_left_eq box19941_5_gram43_right_eq box19941_5_gram44_checked box19941_5_gram45_checked

def box19941_5_gram39 : Tree 12 := .split 5 0xb073705175baa5b454b1 1 11 (51654193053203) box19941_5_gram40 box19941_5_gram43
private theorem box19941_5_gram39_checked : box19941_5_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram38_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram39_run box19941_5_gram39_left_eq box19941_5_gram39_right_eq box19941_5_gram40_checked box19941_5_gram43_checked

private def box19941_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram38_right.bind (run row19941Orientation.signs 22 0xba71b74174bab1a7b7a4a17474b1b74174ba71bab7a474b1b74174bab7a474b1b74174bab7a474baa1b474b1))).map Grid.toRows)
private def box19941_5_gram46_run0 : Option (Grid 12) := box19941_5_gram46_run0Rows.map Grid.ofRows
private theorem box19941_5_gram46_run0_eq : (box19941_5_gram38_right.bind (run row19941Orientation.signs 22 0xba71b74174bab1a7b7a4a17474b1b74174ba71bab7a474b1b74174bab7a474b1b74174bab7a474baa1b474b1)) = box19941_5_gram46_run0 := by decide +kernel

private theorem box19941_5_gram46_run : box19941_5_gram38_right.bind (run row19941Orientation.signs 22 0xba71b74174bab1a7b7a4a17474b1b74174ba71bab7a474b1b74174bab7a474b1b74174bab7a474baa1b474b1) = box19941_5_gram46_run0 :=
  box19941_5_gram46_run0_eq

def box19941_5_gram46 : Tree 12 := .close 22 0xba71b74174bab1a7b7a4a17474b1b74174ba71bab7a474b1b74174bab7a474b1b74174bab7a474baa1b474b1
private theorem box19941_5_gram46_checked : box19941_5_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram46_run (by decide +kernel)

def box19941_5_gram38 : Tree 12 := .split 5 0x817393b887b381b3b731 4 11 (39866347068118) box19941_5_gram39 box19941_5_gram46
private theorem box19941_5_gram38_checked : box19941_5_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram37_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram38_run box19941_5_gram38_left_eq box19941_5_gram38_right_eq box19941_5_gram39_checked box19941_5_gram46_checked

private def box19941_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram37_right.bind (run row19941Orientation.signs 3 0xb073708387b3))).map Grid.toRows)
private def box19941_5_gram47_run0 : Option (Grid 12) := box19941_5_gram47_run0Rows.map Grid.ofRows
private theorem box19941_5_gram47_run0_eq : (box19941_5_gram37_right.bind (run row19941Orientation.signs 3 0xb073708387b3)) = box19941_5_gram47_run0 := by decide +kernel

private theorem box19941_5_gram47_run : box19941_5_gram37_right.bind (run row19941Orientation.signs 3 0xb073708387b3) = box19941_5_gram47_run0 :=
  box19941_5_gram47_run0_eq

private def box19941_5_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram47_run0 0 0 4 11 (39866347068118) false).map Grid.toRows)
private def box19941_5_gram47_left : Option (Grid 12) := box19941_5_gram47_leftRows.map Grid.ofRows
private theorem box19941_5_gram47_left_eq : splitChild? row19941Orientation.signs box19941_5_gram47_run0 0 0 4 11 (39866347068118) false = box19941_5_gram47_left := by decide +kernel

private def box19941_5_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram47_run0 0 0 4 11 (39866347068118) true).map Grid.toRows)
private def box19941_5_gram47_right : Option (Grid 12) := box19941_5_gram47_rightRows.map Grid.ofRows
private theorem box19941_5_gram47_right_eq : splitChild? row19941Orientation.signs box19941_5_gram47_run0 0 0 4 11 (39866347068118) true = box19941_5_gram47_right := by decide +kernel

private theorem box19941_5_gram48_run : box19941_5_gram47_left.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram47_left :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram47_left

private def box19941_5_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram47_left 0 0 1 11 (51654193053203) false).map Grid.toRows)
private def box19941_5_gram48_left : Option (Grid 12) := box19941_5_gram48_leftRows.map Grid.ofRows
private theorem box19941_5_gram48_left_eq : splitChild? row19941Orientation.signs box19941_5_gram47_left 0 0 1 11 (51654193053203) false = box19941_5_gram48_left := by decide +kernel

private def box19941_5_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram47_left 0 0 1 11 (51654193053203) true).map Grid.toRows)
private def box19941_5_gram48_right : Option (Grid 12) := box19941_5_gram48_rightRows.map Grid.ofRows
private theorem box19941_5_gram48_right_eq : splitChild? row19941Orientation.signs box19941_5_gram47_left 0 0 1 11 (51654193053203) true = box19941_5_gram48_right := by decide +kernel

private def box19941_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram48_left.bind (run row19941Orientation.signs 7 0xb15353b1b310531050b1b051b031))).map Grid.toRows)
private def box19941_5_gram49_run0 : Option (Grid 12) := box19941_5_gram49_run0Rows.map Grid.ofRows
private theorem box19941_5_gram49_run0_eq : (box19941_5_gram48_left.bind (run row19941Orientation.signs 7 0xb15353b1b310531050b1b051b031)) = box19941_5_gram49_run0 := by decide +kernel

private theorem box19941_5_gram49_run : box19941_5_gram48_left.bind (run row19941Orientation.signs 7 0xb15353b1b310531050b1b051b031) = box19941_5_gram49_run0 :=
  box19941_5_gram49_run0_eq

def box19941_5_gram49 : Tree 12 := .close 7 0xb15353b1b310531050b1b051b031
private theorem box19941_5_gram49_checked : box19941_5_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram48_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram49_run (by decide +kernel)

private def box19941_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram48_right.bind (run row19941Orientation.signs 15 0x75bab7544031743043714351705175baa5b4b65274b154b1b251b051b731))).map Grid.toRows)
private def box19941_5_gram50_run0 : Option (Grid 12) := box19941_5_gram50_run0Rows.map Grid.ofRows
private theorem box19941_5_gram50_run0_eq : (box19941_5_gram48_right.bind (run row19941Orientation.signs 15 0x75bab7544031743043714351705175baa5b4b65274b154b1b251b051b731)) = box19941_5_gram50_run0 := by decide +kernel

private theorem box19941_5_gram50_run : box19941_5_gram48_right.bind (run row19941Orientation.signs 15 0x75bab7544031743043714351705175baa5b4b65274b154b1b251b051b731) = box19941_5_gram50_run0 :=
  box19941_5_gram50_run0_eq

private def box19941_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram50_run0 0 0 3 11 (-122381268963716) false).map Grid.toRows)
private def box19941_5_gram50_left : Option (Grid 12) := box19941_5_gram50_leftRows.map Grid.ofRows
private theorem box19941_5_gram50_left_eq : splitChild? row19941Orientation.signs box19941_5_gram50_run0 0 0 3 11 (-122381268963716) false = box19941_5_gram50_left := by decide +kernel

private def box19941_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram50_run0 0 0 3 11 (-122381268963716) true).map Grid.toRows)
private def box19941_5_gram50_right : Option (Grid 12) := box19941_5_gram50_rightRows.map Grid.ofRows
private theorem box19941_5_gram50_right_eq : splitChild? row19941Orientation.signs box19941_5_gram50_run0 0 0 3 11 (-122381268963716) true = box19941_5_gram50_right := by decide +kernel

private def box19941_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram50_left.bind (run row19941Orientation.signs 30 0x4096907660b4908497646052b671904184b064b061b0b7307430652060b4918480b38173605270b150b140b1b03184b087b381b3b073b6717051b731))).map Grid.toRows)
private def box19941_5_gram51_run0 : Option (Grid 12) := box19941_5_gram51_run0Rows.map Grid.ofRows
private theorem box19941_5_gram51_run0_eq : (box19941_5_gram50_left.bind (run row19941Orientation.signs 30 0x4096907660b4908497646052b671904184b064b061b0b7307430652060b4918480b38173605270b150b140b1b03184b087b381b3b073b6717051b731)) = box19941_5_gram51_run0 := by decide +kernel

private theorem box19941_5_gram51_run : box19941_5_gram50_left.bind (run row19941Orientation.signs 30 0x4096907660b4908497646052b671904184b064b061b0b7307430652060b4918480b38173605270b150b140b1b03184b087b381b3b073b6717051b731) = box19941_5_gram51_run0 :=
  box19941_5_gram51_run0_eq

def box19941_5_gram51 : Tree 12 := .close 30 0x4096907660b4908497646052b671904184b064b061b0b7307430652060b4918480b38173605270b150b140b1b03184b087b381b3b073b6717051b731
private theorem box19941_5_gram51_checked : box19941_5_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram50_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram51_run (by decide +kernel)

private def box19941_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram50_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_5_gram52_run0 : Option (Grid 12) := box19941_5_gram52_run0Rows.map Grid.ofRows
private theorem box19941_5_gram52_run0_eq : (box19941_5_gram50_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_5_gram52_run0 := by decide +kernel

private theorem box19941_5_gram52_run : box19941_5_gram50_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_5_gram52_run0 :=
  box19941_5_gram52_run0_eq

def box19941_5_gram52 : Tree 12 := .close 1 0xb031
private theorem box19941_5_gram52_checked : box19941_5_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram50_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram52_run (by decide +kernel)

def box19941_5_gram50 : Tree 12 := .split 15 0x75bab7544031743043714351705175baa5b4b65274b154b1b251b051b731 3 11 (-122381268963716) box19941_5_gram51 box19941_5_gram52
private theorem box19941_5_gram50_checked : box19941_5_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram48_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram50_run box19941_5_gram50_left_eq box19941_5_gram50_right_eq box19941_5_gram51_checked box19941_5_gram52_checked

def box19941_5_gram48 : Tree 12 := .split 0 0x0 1 11 (51654193053203) box19941_5_gram49 box19941_5_gram50
private theorem box19941_5_gram48_checked : box19941_5_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram47_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram48_run box19941_5_gram48_left_eq box19941_5_gram48_right_eq box19941_5_gram49_checked box19941_5_gram50_checked

private theorem box19941_5_gram53_run : box19941_5_gram47_right.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram47_right :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram47_right

private def box19941_5_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram47_right 0 0 1 11 (51654193053203) false).map Grid.toRows)
private def box19941_5_gram53_left : Option (Grid 12) := box19941_5_gram53_leftRows.map Grid.ofRows
private theorem box19941_5_gram53_left_eq : splitChild? row19941Orientation.signs box19941_5_gram47_right 0 0 1 11 (51654193053203) false = box19941_5_gram53_left := by decide +kernel

private def box19941_5_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram47_right 0 0 1 11 (51654193053203) true).map Grid.toRows)
private def box19941_5_gram53_right : Option (Grid 12) := box19941_5_gram53_rightRows.map Grid.ofRows
private theorem box19941_5_gram53_right_eq : splitChild? row19941Orientation.signs box19941_5_gram47_right 0 0 1 11 (51654193053203) true = box19941_5_gram53_right := by decide +kernel

private def box19941_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram53_left.bind (run row19941Orientation.signs 7 0xb15353b1b310531050b1b051b031))).map Grid.toRows)
private def box19941_5_gram54_run0 : Option (Grid 12) := box19941_5_gram54_run0Rows.map Grid.ofRows
private theorem box19941_5_gram54_run0_eq : (box19941_5_gram53_left.bind (run row19941Orientation.signs 7 0xb15353b1b310531050b1b051b031)) = box19941_5_gram54_run0 := by decide +kernel

private theorem box19941_5_gram54_run : box19941_5_gram53_left.bind (run row19941Orientation.signs 7 0xb15353b1b310531050b1b051b031) = box19941_5_gram54_run0 :=
  box19941_5_gram54_run0_eq

def box19941_5_gram54 : Tree 12 := .close 7 0xb15353b1b310531050b1b051b031
private theorem box19941_5_gram54_checked : box19941_5_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram53_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram54_run (by decide +kernel)

private def box19941_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram53_right.bind (run row19941Orientation.signs 32 0x10b5b064b65260526532b67164b061b0b7306320b310b21071bab754605250b140b1b671b031703174ba71bab754b073705175ba74baa5b4a1b4b65274b154b1b251b051b731))).map Grid.toRows)
private def box19941_5_gram55_run0 : Option (Grid 12) := box19941_5_gram55_run0Rows.map Grid.ofRows
private theorem box19941_5_gram55_run0_eq : (box19941_5_gram53_right.bind (run row19941Orientation.signs 32 0x10b5b064b65260526532b67164b061b0b7306320b310b21071bab754605250b140b1b671b031703174ba71bab754b073705175ba74baa5b4a1b4b65274b154b1b251b051b731)) = box19941_5_gram55_run0 := by decide +kernel

private def box19941_5_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram55_run0.bind (run row19941Orientation.signs 3 0x10b5b064b652))).map Grid.toRows)
private def box19941_5_gram55_run32 : Option (Grid 12) := box19941_5_gram55_run32Rows.map Grid.ofRows
private theorem box19941_5_gram55_run32_eq : (box19941_5_gram55_run0.bind (run row19941Orientation.signs 3 0x10b5b064b652)) = box19941_5_gram55_run32 := by decide +kernel

private theorem box19941_5_gram55_run : box19941_5_gram53_right.bind (run row19941Orientation.signs 35 0x10b5b064b65260526532b67164b061b0b7306320b310b21071bab754605250b140b1b671b031703174ba71bab754b073705175ba74baa5b4a1b4b65274b154b1b251b051b731) = box19941_5_gram55_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x10b5b064b65260526532b67164b061b0b7306320b310b21071bab754605250b140b1b671b031703174ba71bab754b073705175ba74baa5b4a1b4b65274b154b1b251b051b731 box19941_5_gram55_run0_eq (box19941_5_gram55_run32_eq)

def box19941_5_gram55 : Tree 12 := .close 35 0x10b5b064b65260526532b67164b061b0b7306320b310b21071bab754605250b140b1b671b031703174ba71bab754b073705175ba74baa5b4a1b4b65274b154b1b251b051b731
private theorem box19941_5_gram55_checked : box19941_5_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram53_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram55_run (by decide +kernel)

def box19941_5_gram53 : Tree 12 := .split 0 0x0 1 11 (51654193053203) box19941_5_gram54 box19941_5_gram55
private theorem box19941_5_gram53_checked : box19941_5_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram47_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram53_run box19941_5_gram53_left_eq box19941_5_gram53_right_eq box19941_5_gram54_checked box19941_5_gram55_checked

def box19941_5_gram47 : Tree 12 := .split 3 0xb073708387b3 4 11 (39866347068118) box19941_5_gram48 box19941_5_gram53
private theorem box19941_5_gram47_checked : box19941_5_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram37_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram47_run box19941_5_gram47_left_eq box19941_5_gram47_right_eq box19941_5_gram48_checked box19941_5_gram53_checked

def box19941_5_gram37 : Tree 12 := .split 1 0xb731 3 11 (-134169114948801) box19941_5_gram38 box19941_5_gram47
private theorem box19941_5_gram37_checked : box19941_5_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram37_run box19941_5_gram37_left_eq box19941_5_gram37_right_eq box19941_5_gram38_checked box19941_5_gram47_checked

def box19941_5_gram19 : Tree 12 := .split 0 0x0 1 11 (39866347068118) box19941_5_gram20 box19941_5_gram37
theorem box19941_5_gram19_checked : box19941_5_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram19_run box19941_5_gram19_left_eq box19941_5_gram19_right_eq box19941_5_gram20_checked box19941_5_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
