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
private theorem box19941_31_gram507_run : box19941_31_gram506_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram506_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram506_left

private def box19941_31_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram506_left 0 0 3 11 (-77596109786095) false).map Grid.toRows)
private def box19941_31_gram507_left : Option (Grid 12) := box19941_31_gram507_leftRows.map Grid.ofRows
private theorem box19941_31_gram507_left_eq : splitChild? row19941Orientation.signs box19941_31_gram506_left 0 0 3 11 (-77596109786095) false = box19941_31_gram507_left := by decide +kernel

private def box19941_31_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram506_left 0 0 3 11 (-77596109786095) true).map Grid.toRows)
private def box19941_31_gram507_right : Option (Grid 12) := box19941_31_gram507_rightRows.map Grid.ofRows
private theorem box19941_31_gram507_right_eq : splitChild? row19941Orientation.signs box19941_31_gram506_left 0 0 3 11 (-77596109786095) true = box19941_31_gram507_right := by decide +kernel

private def box19941_31_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram507_left.bind (run row19941Orientation.signs 6 0xa2b5b15343b1b251b341b153))).map Grid.toRows)
private def box19941_31_gram508_run0 : Option (Grid 12) := box19941_31_gram508_run0Rows.map Grid.ofRows
private theorem box19941_31_gram508_run0_eq : (box19941_31_gram507_left.bind (run row19941Orientation.signs 6 0xa2b5b15343b1b251b341b153)) = box19941_31_gram508_run0 := by decide +kernel

private theorem box19941_31_gram508_run : box19941_31_gram507_left.bind (run row19941Orientation.signs 6 0xa2b5b15343b1b251b341b153) = box19941_31_gram508_run0 :=
  box19941_31_gram508_run0_eq

private def box19941_31_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram508_run0 0 0 4 11 (75244292508352) false).map Grid.toRows)
private def box19941_31_gram508_left : Option (Grid 12) := box19941_31_gram508_leftRows.map Grid.ofRows
private theorem box19941_31_gram508_left_eq : splitChild? row19941Orientation.signs box19941_31_gram508_run0 0 0 4 11 (75244292508352) false = box19941_31_gram508_left := by decide +kernel

private def box19941_31_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram508_run0 0 0 4 11 (75244292508352) true).map Grid.toRows)
private def box19941_31_gram508_right : Option (Grid 12) := box19941_31_gram508_rightRows.map Grid.ofRows
private theorem box19941_31_gram508_right_eq : splitChild? row19941Orientation.signs box19941_31_gram508_run0 0 0 4 11 (75244292508352) true = box19941_31_gram508_right := by decide +kernel

private def box19941_31_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram508_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_31_gram509_run0 : Option (Grid 12) := box19941_31_gram509_run0Rows.map Grid.ofRows
private theorem box19941_31_gram509_run0_eq : (box19941_31_gram508_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_31_gram509_run0 := by decide +kernel

private theorem box19941_31_gram509_run : box19941_31_gram508_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_31_gram509_run0 :=
  box19941_31_gram509_run0_eq

private def box19941_31_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram509_run0 0 0 1 11 (150522808190482) false).map Grid.toRows)
private def box19941_31_gram509_left : Option (Grid 12) := box19941_31_gram509_leftRows.map Grid.ofRows
private theorem box19941_31_gram509_left_eq : splitChild? row19941Orientation.signs box19941_31_gram509_run0 0 0 1 11 (150522808190482) false = box19941_31_gram509_left := by decide +kernel

private def box19941_31_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram509_run0 0 0 1 11 (150522808190482) true).map Grid.toRows)
private def box19941_31_gram509_right : Option (Grid 12) := box19941_31_gram509_rightRows.map Grid.ofRows
private theorem box19941_31_gram509_right_eq : splitChild? row19941Orientation.signs box19941_31_gram509_run0 0 0 1 11 (150522808190482) true = box19941_31_gram509_right := by decide +kernel

private def box19941_31_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram509_left.bind (run row19941Orientation.signs 7 0x65716183a34181b343b1b341b031))).map Grid.toRows)
private def box19941_31_gram510_run0 : Option (Grid 12) := box19941_31_gram510_run0Rows.map Grid.ofRows
private theorem box19941_31_gram510_run0_eq : (box19941_31_gram509_left.bind (run row19941Orientation.signs 7 0x65716183a34181b343b1b341b031)) = box19941_31_gram510_run0 := by decide +kernel

private theorem box19941_31_gram510_run : box19941_31_gram509_left.bind (run row19941Orientation.signs 7 0x65716183a34181b343b1b341b031) = box19941_31_gram510_run0 :=
  box19941_31_gram510_run0_eq

private def box19941_31_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram510_run0 0 0 4 11 (52835198318171) false).map Grid.toRows)
private def box19941_31_gram510_left : Option (Grid 12) := box19941_31_gram510_leftRows.map Grid.ofRows
private theorem box19941_31_gram510_left_eq : splitChild? row19941Orientation.signs box19941_31_gram510_run0 0 0 4 11 (52835198318171) false = box19941_31_gram510_left := by decide +kernel

private def box19941_31_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram510_run0 0 0 4 11 (52835198318171) true).map Grid.toRows)
private def box19941_31_gram510_right : Option (Grid 12) := box19941_31_gram510_rightRows.map Grid.ofRows
private theorem box19941_31_gram510_right_eq : splitChild? row19941Orientation.signs box19941_31_gram510_run0 0 0 4 11 (52835198318171) true = box19941_31_gram510_right := by decide +kernel

private def box19941_31_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram510_left.bind (run row19941Orientation.signs 2 0x41a343b1))).map Grid.toRows)
private def box19941_31_gram511_run0 : Option (Grid 12) := box19941_31_gram511_run0Rows.map Grid.ofRows
private theorem box19941_31_gram511_run0_eq : (box19941_31_gram510_left.bind (run row19941Orientation.signs 2 0x41a343b1)) = box19941_31_gram511_run0 := by decide +kernel

private theorem box19941_31_gram511_run : box19941_31_gram510_left.bind (run row19941Orientation.signs 2 0x41a343b1) = box19941_31_gram511_run0 :=
  box19941_31_gram511_run0_eq

def box19941_31_gram511 : Tree 12 := .close 2 0x41a343b1
private theorem box19941_31_gram511_checked : box19941_31_gram511.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram510_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram511_run (by decide +kernel)

private def box19941_31_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram510_right.bind (run row19941Orientation.signs 32 0xa36263a063b860a3a653a253a0436052b632653260326381b341b631a0314031618043ba86a763a750b4a8b387b3a5b3a1b381b3b7a380a36183b253a043605265326381b341a341b0415041a531a031403143baa1b4a8b3a1b381b354b1b341))).map Grid.toRows)
private def box19941_31_gram512_run0 : Option (Grid 12) := box19941_31_gram512_run0Rows.map Grid.ofRows
private theorem box19941_31_gram512_run0_eq : (box19941_31_gram510_right.bind (run row19941Orientation.signs 32 0xa36263a063b860a3a653a253a0436052b632653260326381b341b631a0314031618043ba86a763a750b4a8b387b3a5b3a1b381b3b7a380a36183b253a043605265326381b341a341b0415041a531a031403143baa1b4a8b3a1b381b354b1b341)) = box19941_31_gram512_run0 := by decide +kernel

private def box19941_31_gram512_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram512_run0.bind (run row19941Orientation.signs 16 0xa36263a063b860a3a653a253a0436052b632653260326381b341b631a0314031))).map Grid.toRows)
private def box19941_31_gram512_run32 : Option (Grid 12) := box19941_31_gram512_run32Rows.map Grid.ofRows
private theorem box19941_31_gram512_run32_eq : (box19941_31_gram512_run0.bind (run row19941Orientation.signs 16 0xa36263a063b860a3a653a253a0436052b632653260326381b341b631a0314031)) = box19941_31_gram512_run32 := by decide +kernel

private theorem box19941_31_gram512_run : box19941_31_gram510_right.bind (run row19941Orientation.signs 48 0xa36263a063b860a3a653a253a0436052b632653260326381b341b631a0314031618043ba86a763a750b4a8b387b3a5b3a1b381b3b7a380a36183b253a043605265326381b341a341b0415041a531a031403143baa1b4a8b3a1b381b354b1b341) = box19941_31_gram512_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0xa36263a063b860a3a653a253a0436052b632653260326381b341b631a0314031618043ba86a763a750b4a8b387b3a5b3a1b381b3b7a380a36183b253a043605265326381b341a341b0415041a531a031403143baa1b4a8b3a1b381b354b1b341 box19941_31_gram512_run0_eq (box19941_31_gram512_run32_eq)

def box19941_31_gram512 : Tree 12 := .close 48 0xa36263a063b860a3a653a253a0436052b632653260326381b341b631a0314031618043ba86a763a750b4a8b387b3a5b3a1b381b3b7a380a36183b253a043605265326381b341a341b0415041a531a031403143baa1b4a8b3a1b381b354b1b341
private theorem box19941_31_gram512_checked : box19941_31_gram512.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram510_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram512_run (by decide +kernel)

def box19941_31_gram510 : Tree 12 := .split 7 0x65716183a34181b343b1b341b031 4 11 (52835198318171) box19941_31_gram511 box19941_31_gram512
private theorem box19941_31_gram510_checked : box19941_31_gram510.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram509_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram510_run box19941_31_gram510_left_eq box19941_31_gram510_right_eq box19941_31_gram511_checked box19941_31_gram512_checked

private def box19941_31_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram509_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_31_gram513_run0 : Option (Grid 12) := box19941_31_gram513_run0Rows.map Grid.ofRows
private theorem box19941_31_gram513_run0_eq : (box19941_31_gram509_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_31_gram513_run0 := by decide +kernel

private theorem box19941_31_gram513_run : box19941_31_gram509_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_31_gram513_run0 :=
  box19941_31_gram513_run0_eq

def box19941_31_gram513 : Tree 12 := .close 1 0xb031
private theorem box19941_31_gram513_checked : box19941_31_gram513.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram509_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram513_run (by decide +kernel)

def box19941_31_gram509 : Tree 12 := .split 1 0xa1b4 1 11 (150522808190482) box19941_31_gram510 box19941_31_gram513
private theorem box19941_31_gram509_checked : box19941_31_gram509.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram508_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram509_run box19941_31_gram509_left_eq box19941_31_gram509_right_eq box19941_31_gram510_checked box19941_31_gram513_checked

private def box19941_31_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram508_right.bind (run row19941Orientation.signs 32 0x63b8b653653263b8b6326381b6716152653263816152653243b163816183615265326381615265326381b73181b36183b253b1536152653263816571b34181b36183b153b251b34181b3b15343b1b341))).map Grid.toRows)
private def box19941_31_gram514_run0 : Option (Grid 12) := box19941_31_gram514_run0Rows.map Grid.ofRows
private theorem box19941_31_gram514_run0_eq : (box19941_31_gram508_right.bind (run row19941Orientation.signs 32 0x63b8b653653263b8b6326381b6716152653263816152653243b163816183615265326381615265326381b73181b36183b253b1536152653263816571b34181b36183b153b251b34181b3b15343b1b341)) = box19941_31_gram514_run0 := by decide +kernel

private def box19941_31_gram514_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram514_run0.bind (run row19941Orientation.signs 8 0x63b8b653653263b8b6326381b6716152))).map Grid.toRows)
private def box19941_31_gram514_run32 : Option (Grid 12) := box19941_31_gram514_run32Rows.map Grid.ofRows
private theorem box19941_31_gram514_run32_eq : (box19941_31_gram514_run0.bind (run row19941Orientation.signs 8 0x63b8b653653263b8b6326381b6716152)) = box19941_31_gram514_run32 := by decide +kernel

private theorem box19941_31_gram514_run : box19941_31_gram508_right.bind (run row19941Orientation.signs 40 0x63b8b653653263b8b6326381b6716152653263816152653243b163816183615265326381615265326381b73181b36183b253b1536152653263816571b34181b36183b153b251b34181b3b15343b1b341) = box19941_31_gram514_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x63b8b653653263b8b6326381b6716152653263816152653243b163816183615265326381615265326381b73181b36183b253b1536152653263816571b34181b36183b153b251b34181b3b15343b1b341 box19941_31_gram514_run0_eq (box19941_31_gram514_run32_eq)

private def box19941_31_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram514_run32 0 0 1 11 (148979266362948) false).map Grid.toRows)
private def box19941_31_gram514_left : Option (Grid 12) := box19941_31_gram514_leftRows.map Grid.ofRows
private theorem box19941_31_gram514_left_eq : splitChild? row19941Orientation.signs box19941_31_gram514_run32 0 0 1 11 (148979266362948) false = box19941_31_gram514_left := by decide +kernel

private def box19941_31_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram514_run32 0 0 1 11 (148979266362948) true).map Grid.toRows)
private def box19941_31_gram514_right : Option (Grid 12) := box19941_31_gram514_rightRows.map Grid.ofRows
private theorem box19941_31_gram514_right_eq : splitChild? row19941Orientation.signs box19941_31_gram514_run32 0 0 1 11 (148979266362948) true = box19941_31_gram514_right := by decide +kernel

private def box19941_31_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram514_left.bind (run row19941Orientation.signs 32 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b65361526532978163b887b381b3b6536532b34143ba63b8b6a791a4a974a6b3b683b653a65365324351b34174ba63b8a3b7a5b4a1b4b653653254b143b1b051b341b731))).map Grid.toRows)
private def box19941_31_gram515_run0 : Option (Grid 12) := box19941_31_gram515_run0Rows.map Grid.ofRows
private theorem box19941_31_gram515_run0_eq : (box19941_31_gram514_left.bind (run row19941Orientation.signs 32 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b65361526532978163b887b381b3b6536532b34143ba63b8b6a791a4a974a6b3b683b653a65365324351b34174ba63b8a3b7a5b4a1b4b653653254b143b1b051b341b731)) = box19941_31_gram515_run0 := by decide +kernel

private def box19941_31_gram515_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram515_run0.bind (run row19941Orientation.signs 24 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b6536152))).map Grid.toRows)
private def box19941_31_gram515_run32 : Option (Grid 12) := box19941_31_gram515_run32Rows.map Grid.ofRows
private theorem box19941_31_gram515_run32_eq : (box19941_31_gram515_run0.bind (run row19941Orientation.signs 24 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b6536152)) = box19941_31_gram515_run32 := by decide +kernel

private theorem box19941_31_gram515_run : box19941_31_gram514_left.bind (run row19941Orientation.signs 56 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b65361526532978163b887b381b3b6536532b34143ba63b8b6a791a4a974a6b3b683b653a65365324351b34174ba63b8a3b7a5b4a1b4b653653254b143b1b051b341b731) = box19941_31_gram515_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b65361526532978163b887b381b3b6536532b34143ba63b8b6a791a4a974a6b3b683b653a65365324351b34174ba63b8a3b7a5b4a1b4b653653254b143b1b051b341b731 box19941_31_gram515_run0_eq (box19941_31_gram515_run32_eq)

private def box19941_31_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram515_run32 0 0 4 11 (97653386698533) false).map Grid.toRows)
private def box19941_31_gram515_left : Option (Grid 12) := box19941_31_gram515_leftRows.map Grid.ofRows
private theorem box19941_31_gram515_left_eq : splitChild? row19941Orientation.signs box19941_31_gram515_run32 0 0 4 11 (97653386698533) false = box19941_31_gram515_left := by decide +kernel

private def box19941_31_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram515_run32 0 0 4 11 (97653386698533) true).map Grid.toRows)
private def box19941_31_gram515_right : Option (Grid 12) := box19941_31_gram515_rightRows.map Grid.ofRows
private theorem box19941_31_gram515_right_eq : splitChild? row19941Orientation.signs box19941_31_gram515_run32 0 0 4 11 (97653386698533) true = box19941_31_gram515_right := by decide +kernel

private def box19941_31_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram515_left.bind (run row19941Orientation.signs 15 0x63ba63a5a365a6b3a5b3b6536532b341a34143ba63b8a1b4b65343b1b341))).map Grid.toRows)
private def box19941_31_gram516_run0 : Option (Grid 12) := box19941_31_gram516_run0Rows.map Grid.ofRows
private theorem box19941_31_gram516_run0_eq : (box19941_31_gram515_left.bind (run row19941Orientation.signs 15 0x63ba63a5a365a6b3a5b3b6536532b341a34143ba63b8a1b4b65343b1b341)) = box19941_31_gram516_run0 := by decide +kernel

private theorem box19941_31_gram516_run : box19941_31_gram515_left.bind (run row19941Orientation.signs 15 0x63ba63a5a365a6b3a5b3b6536532b341a34143ba63b8a1b4b65343b1b341) = box19941_31_gram516_run0 :=
  box19941_31_gram516_run0_eq

def box19941_31_gram516 : Tree 12 := .close 15 0x63ba63a5a365a6b3a5b3b6536532b341a34143ba63b8a1b4b65343b1b341
private theorem box19941_31_gram516_checked : box19941_31_gram516.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram515_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram516_run (by decide +kernel)

private def box19941_31_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram515_right.bind (run row19941Orientation.signs 32 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b864972196a57661b561b49174b65390626052653264b1502192b097402130321063b86497a296219661b561b460b470949174b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074a6b3b263b653b25390626052653264b19761502192b02130321063b86497219661b561b460b49174b653b25390626052653264b19761502192b02130321063b86497219661b561b491749074b6539062653264b19761b031403143ba63b8a3b761b561b460b4917492b3b263b653b253653264b1908193719761b3419041403193b863b861b561b4b974a9749174b653653264b17561435174ba43ba63b861b5a9b461b4b653653264b154b1))).map Grid.toRows)
private def box19941_31_gram517_run0 : Option (Grid 12) := box19941_31_gram517_run0Rows.map Grid.ofRows
private theorem box19941_31_gram517_run0_eq : (box19941_31_gram515_right.bind (run row19941Orientation.signs 32 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b864972196a57661b561b49174b65390626052653264b1502192b097402130321063b86497a296219661b561b460b470949174b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074a6b3b263b653b25390626052653264b19761502192b02130321063b86497219661b561b460b49174b653b25390626052653264b19761502192b02130321063b86497219661b561b491749074b6539062653264b19761b031403143ba63b8a3b761b561b460b4917492b3b263b653b253653264b1908193719761b3419041403193b863b861b561b4b974a9749174b653653264b17561435174ba43ba63b861b5a9b461b4b653653264b154b1)) = box19941_31_gram517_run0 := by decide +kernel

private def box19941_31_gram517_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram517_run0.bind (run row19941Orientation.signs 32 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b864972196a57661b561b49174b65390626052653264b1502192b097402130321063b86497a296219661b561b460b470949174b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074a6b3b263b653b25390626052653264b19761502192b02130321063b86497219661b561b460b49174b653b25390626052653264b19761502192b02130321063b86497219661b561b491749074b6539062653264b19761b031403143ba63b8a3b761b561b460b4917492b3b263))).map Grid.toRows)
private def box19941_31_gram517_run32 : Option (Grid 12) := box19941_31_gram517_run32Rows.map Grid.ofRows
private theorem box19941_31_gram517_run32_eq : (box19941_31_gram517_run0.bind (run row19941Orientation.signs 32 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b864972196a57661b561b49174b65390626052653264b1502192b097402130321063b86497a296219661b561b460b470949174b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074a6b3b263b653b25390626052653264b19761502192b02130321063b86497219661b561b460b49174b653b25390626052653264b19761502192b02130321063b86497219661b561b491749074b6539062653264b19761b031403143ba63b8a3b761b561b460b4917492b3b263)) = box19941_31_gram517_run32 := by decide +kernel

private def box19941_31_gram517_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram517_run32.bind (run row19941Orientation.signs 32 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b864972196a57661b561b49174b65390626052653264b1502192b097402130321063b86497a296219661b561b460b470949174b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074a6b3b263b653b25390626052653264b19761502192b02130321063b86497219661b561b460b49174b653b253))).map Grid.toRows)
private def box19941_31_gram517_run64 : Option (Grid 12) := box19941_31_gram517_run64Rows.map Grid.ofRows
private theorem box19941_31_gram517_run64_eq : (box19941_31_gram517_run32.bind (run row19941Orientation.signs 32 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b864972196a57661b561b49174b65390626052653264b1502192b097402130321063b86497a296219661b561b460b470949174b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074a6b3b263b653b25390626052653264b19761502192b02130321063b86497219661b561b460b49174b653b253)) = box19941_31_gram517_run64 := by decide +kernel

private def box19941_31_gram517_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram517_run64.bind (run row19941Orientation.signs 32 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b864972196a57661b561b49174b65390626052653264b1502192b097402130321063b86497a296219661b561b460b470949174b653b25390626052653264b19761502192b0))).map Grid.toRows)
private def box19941_31_gram517_run96 : Option (Grid 12) := box19941_31_gram517_run96Rows.map Grid.ofRows
private theorem box19941_31_gram517_run96_eq : (box19941_31_gram517_run64.bind (run row19941Orientation.signs 32 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b864972196a57661b561b49174b65390626052653264b1502192b097402130321063b86497a296219661b561b460b470949174b653b25390626052653264b19761502192b0)) = box19941_31_gram517_run96 := by decide +kernel

private def box19941_31_gram517_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram517_run96.bind (run row19941Orientation.signs 27 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b864972196))).map Grid.toRows)
private def box19941_31_gram517_run128 : Option (Grid 12) := box19941_31_gram517_run128Rows.map Grid.ofRows
private theorem box19941_31_gram517_run128_eq : (box19941_31_gram517_run96.bind (run row19941Orientation.signs 27 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b864972196)) = box19941_31_gram517_run128 := by decide +kernel

private theorem box19941_31_gram517_run : box19941_31_gram515_right.bind (run row19941Orientation.signs 155 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b864972196a57661b561b49174b65390626052653264b1502192b097402130321063b86497a296219661b561b460b470949174b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074a6b3b263b653b25390626052653264b19761502192b02130321063b86497219661b561b460b49174b653b25390626052653264b19761502192b02130321063b86497219661b561b491749074b6539062653264b19761b031403143ba63b8a3b761b561b460b4917492b3b263b653b253653264b1908193719761b3419041403193b863b861b561b4b974a9749174b653653264b17561435174ba43ba63b861b5a9b461b4b653653264b154b1) = box19941_31_gram517_run128 :=
  run_from_eq row19941Orientation.signs 32 123 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b864972196a57661b561b49174b65390626052653264b1502192b097402130321063b86497a296219661b561b460b470949174b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074a6b3b263b653b25390626052653264b19761502192b02130321063b86497219661b561b460b49174b653b25390626052653264b19761502192b02130321063b86497219661b561b491749074b6539062653264b19761b031403143ba63b8a3b761b561b460b4917492b3b263b653b253653264b1908193719761b3419041403193b863b861b561b4b974a9749174b653653264b17561435174ba43ba63b861b5a9b461b4b653653264b154b1 box19941_31_gram517_run0_eq (run_from_eq row19941Orientation.signs 32 91 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b864972196a57661b561b49174b65390626052653264b1502192b097402130321063b86497a296219661b561b460b470949174b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074a6b3b263b653b25390626052653264b19761502192b02130321063b86497219661b561b460b49174b653b25390626052653264b19761502192b02130321063b86497219661b561b491749074b6539062653264b19761b031403143ba63b8a3b761b561b460b4917492b3b263 box19941_31_gram517_run32_eq (run_from_eq row19941Orientation.signs 32 59 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b864972196a57661b561b49174b65390626052653264b1502192b097402130321063b86497a296219661b561b460b470949174b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074a6b3b263b653b25390626052653264b19761502192b02130321063b86497219661b561b460b49174b653b253 box19941_31_gram517_run64_eq (run_from_eq row19941Orientation.signs 32 27 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b864972196a57661b561b49174b65390626052653264b1502192b097402130321063b86497a296219661b561b460b470949174b653b25390626052653264b19761502192b0 box19941_31_gram517_run96_eq (box19941_31_gram517_run128_eq))))

def box19941_31_gram517 : Tree 12 := .close 155 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b864972196a57661b561b49174b65390626052653264b1502192b097402130321063b86497a296219661b561b460b470949174b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074a6b3b263b653b25390626052653264b19761502192b02130321063b86497219661b561b460b49174b653b25390626052653264b19761502192b02130321063b86497219661b561b491749074b6539062653264b19761b031403143ba63b8a3b761b561b460b4917492b3b263b653b253653264b1908193719761b3419041403193b863b861b561b4b974a9749174b653653264b17561435174ba43ba63b861b5a9b461b4b653653264b154b1
private theorem box19941_31_gram517_checked : box19941_31_gram517.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram515_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram517_run (by decide +kernel)

def box19941_31_gram515 : Tree 12 := .split 56 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b65361526532978163b887b381b3b6536532b34143ba63b8b6a791a4a974a6b3b683b653a65365324351b34174ba63b8a3b7a5b4a1b4b653653254b143b1b051b341b731 4 11 (97653386698533) box19941_31_gram516 box19941_31_gram517
private theorem box19941_31_gram515_checked : box19941_31_gram515.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram514_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram515_run box19941_31_gram515_left_eq box19941_31_gram515_right_eq box19941_31_gram516_checked box19941_31_gram517_checked

private def box19941_31_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram514_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_31_gram518_run0 : Option (Grid 12) := box19941_31_gram518_run0Rows.map Grid.ofRows
private theorem box19941_31_gram518_run0_eq : (box19941_31_gram514_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_31_gram518_run0 := by decide +kernel

private theorem box19941_31_gram518_run : box19941_31_gram514_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_31_gram518_run0 :=
  box19941_31_gram518_run0_eq

def box19941_31_gram518 : Tree 12 := .close 1 0xb031
private theorem box19941_31_gram518_checked : box19941_31_gram518.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram514_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram518_run (by decide +kernel)

def box19941_31_gram514 : Tree 12 := .split 40 0x63b8b653653263b8b6326381b6716152653263816152653243b163816183615265326381615265326381b73181b36183b253b1536152653263816571b34181b36183b153b251b34181b3b15343b1b341 1 11 (148979266362948) box19941_31_gram515 box19941_31_gram518
private theorem box19941_31_gram514_checked : box19941_31_gram514.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram508_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram514_run box19941_31_gram514_left_eq box19941_31_gram514_right_eq box19941_31_gram515_checked box19941_31_gram518_checked

def box19941_31_gram508 : Tree 12 := .split 6 0xa2b5b15343b1b251b341b153 4 11 (75244292508352) box19941_31_gram509 box19941_31_gram514
private theorem box19941_31_gram508_checked : box19941_31_gram508.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram507_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram508_run box19941_31_gram508_left_eq box19941_31_gram508_right_eq box19941_31_gram509_checked box19941_31_gram514_checked

private def box19941_31_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram507_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253))).map Grid.toRows)
private def box19941_31_gram519_run0 : Option (Grid 12) := box19941_31_gram519_run0Rows.map Grid.ofRows
private theorem box19941_31_gram519_run0_eq : (box19941_31_gram507_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253)) = box19941_31_gram519_run0 := by decide +kernel

private theorem box19941_31_gram519_run : box19941_31_gram507_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253) = box19941_31_gram519_run0 :=
  box19941_31_gram519_run0_eq

private def box19941_31_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram519_run0 0 0 1 11 (164880669269076) false).map Grid.toRows)
private def box19941_31_gram519_left : Option (Grid 12) := box19941_31_gram519_leftRows.map Grid.ofRows
private theorem box19941_31_gram519_left_eq : splitChild? row19941Orientation.signs box19941_31_gram519_run0 0 0 1 11 (164880669269076) false = box19941_31_gram519_left := by decide +kernel

private def box19941_31_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram519_run0 0 0 1 11 (164880669269076) true).map Grid.toRows)
private def box19941_31_gram519_right : Option (Grid 12) := box19941_31_gram519_rightRows.map Grid.ofRows
private theorem box19941_31_gram519_right_eq : splitChild? row19941Orientation.signs box19941_31_gram519_run0 0 0 1 11 (164880669269076) true = box19941_31_gram519_right := by decide +kernel

private def box19941_31_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram519_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_31_gram520_run0 : Option (Grid 12) := box19941_31_gram520_run0Rows.map Grid.ofRows
private theorem box19941_31_gram520_run0_eq : (box19941_31_gram519_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_31_gram520_run0 := by decide +kernel

private theorem box19941_31_gram520_run : box19941_31_gram519_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_31_gram520_run0 :=
  box19941_31_gram520_run0_eq

private def box19941_31_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram520_run0 0 0 4 11 (75244292508352) false).map Grid.toRows)
private def box19941_31_gram520_left : Option (Grid 12) := box19941_31_gram520_leftRows.map Grid.ofRows
private theorem box19941_31_gram520_left_eq : splitChild? row19941Orientation.signs box19941_31_gram520_run0 0 0 4 11 (75244292508352) false = box19941_31_gram520_left := by decide +kernel

private def box19941_31_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram520_run0 0 0 4 11 (75244292508352) true).map Grid.toRows)
private def box19941_31_gram520_right : Option (Grid 12) := box19941_31_gram520_rightRows.map Grid.ofRows
private theorem box19941_31_gram520_right_eq : splitChild? row19941Orientation.signs box19941_31_gram520_run0 0 0 4 11 (75244292508352) true = box19941_31_gram520_right := by decide +kernel

private def box19941_31_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram520_left.bind (run row19941Orientation.signs 32 0x3062635260526532603253415041403163b0b630b6206320321054ba43bab6a765a763a7b4a575b4b754b354b054a5b3b7a3b4a374a3a653b2532153605265326032a35143515341b04150415431403165206320321075ba54ba53ba43baa3b5b4a5b3a5a5b321536052a532a3415341504143ba43b5b35454b3a2b3b7a3a341a5315431403143ba43b5a1b454b1))).map Grid.toRows)
private def box19941_31_gram521_run0 : Option (Grid 12) := box19941_31_gram521_run0Rows.map Grid.ofRows
private theorem box19941_31_gram521_run0_eq : (box19941_31_gram520_left.bind (run row19941Orientation.signs 32 0x3062635260526532603253415041403163b0b630b6206320321054ba43bab6a765a763a7b4a575b4b754b354b054a5b3b7a3b4a374a3a653b2532153605265326032a35143515341b04150415431403165206320321075ba54ba53ba43baa3b5b4a5b3a5a5b321536052a532a3415341504143ba43b5b35454b3a2b3b7a3a341a5315431403143ba43b5a1b454b1)) = box19941_31_gram521_run0 := by decide +kernel

private def box19941_31_gram521_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram521_run0.bind (run row19941Orientation.signs 32 0x3062635260526532603253415041403163b0b630b6206320321054ba43bab6a765a763a7b4a575b4b754b354b054a5b3b7a3b4a374a3a653b2532153605265326032a35143515341b04150415431))).map Grid.toRows)
private def box19941_31_gram521_run32 : Option (Grid 12) := box19941_31_gram521_run32Rows.map Grid.ofRows
private theorem box19941_31_gram521_run32_eq : (box19941_31_gram521_run0.bind (run row19941Orientation.signs 32 0x3062635260526532603253415041403163b0b630b6206320321054ba43bab6a765a763a7b4a575b4b754b354b054a5b3b7a3b4a374a3a653b2532153605265326032a35143515341b04150415431)) = box19941_31_gram521_run32 := by decide +kernel

private def box19941_31_gram521_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram521_run32.bind (run row19941Orientation.signs 7 0x3062635260526532603253415041))).map Grid.toRows)
private def box19941_31_gram521_run64 : Option (Grid 12) := box19941_31_gram521_run64Rows.map Grid.ofRows
private theorem box19941_31_gram521_run64_eq : (box19941_31_gram521_run32.bind (run row19941Orientation.signs 7 0x3062635260526532603253415041)) = box19941_31_gram521_run64 := by decide +kernel

private theorem box19941_31_gram521_run : box19941_31_gram520_left.bind (run row19941Orientation.signs 71 0x3062635260526532603253415041403163b0b630b6206320321054ba43bab6a765a763a7b4a575b4b754b354b054a5b3b7a3b4a374a3a653b2532153605265326032a35143515341b04150415431403165206320321075ba54ba53ba43baa3b5b4a5b3a5a5b321536052a532a3415341504143ba43b5b35454b3a2b3b7a3a341a5315431403143ba43b5a1b454b1) = box19941_31_gram521_run64 :=
  run_from_eq row19941Orientation.signs 32 39 0x3062635260526532603253415041403163b0b630b6206320321054ba43bab6a765a763a7b4a575b4b754b354b054a5b3b7a3b4a374a3a653b2532153605265326032a35143515341b04150415431403165206320321075ba54ba53ba43baa3b5b4a5b3a5a5b321536052a532a3415341504143ba43b5b35454b3a2b3b7a3a341a5315431403143ba43b5a1b454b1 box19941_31_gram521_run0_eq (run_from_eq row19941Orientation.signs 32 7 0x3062635260526532603253415041403163b0b630b6206320321054ba43bab6a765a763a7b4a575b4b754b354b054a5b3b7a3b4a374a3a653b2532153605265326032a35143515341b04150415431 box19941_31_gram521_run32_eq (box19941_31_gram521_run64_eq))

def box19941_31_gram521 : Tree 12 := .close 71 0x3062635260526532603253415041403163b0b630b6206320321054ba43bab6a765a763a7b4a575b4b754b354b054a5b3b7a3b4a374a3a653b2532153605265326032a35143515341b04150415431403165206320321075ba54ba53ba43baa3b5b4a5b3a5a5b321536052a532a3415341504143ba43b5b35454b3a2b3b7a3a341a5315431403143ba43b5a1b454b1
private theorem box19941_31_gram521_checked : box19941_31_gram521.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram520_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram521_run (by decide +kernel)

private theorem box19941_31_gram522_run : box19941_31_gram520_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram520_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram520_right

private def box19941_31_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram520_right 0 0 3 11 (-54011106957043) false).map Grid.toRows)
private def box19941_31_gram522_left : Option (Grid 12) := box19941_31_gram522_leftRows.map Grid.ofRows
private theorem box19941_31_gram522_left_eq : splitChild? row19941Orientation.signs box19941_31_gram520_right 0 0 3 11 (-54011106957043) false = box19941_31_gram522_left := by decide +kernel

private def box19941_31_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram520_right 0 0 3 11 (-54011106957043) true).map Grid.toRows)
private def box19941_31_gram522_right : Option (Grid 12) := box19941_31_gram522_rightRows.map Grid.ofRows
private theorem box19941_31_gram522_right_eq : splitChild? row19941Orientation.signs box19941_31_gram520_right 0 0 3 11 (-54011106957043) true = box19941_31_gram522_right := by decide +kernel

private def box19941_31_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram522_left.bind (run row19941Orientation.signs 2 0x43ba81b3))).map Grid.toRows)
private def box19941_31_gram523_run0 : Option (Grid 12) := box19941_31_gram523_run0Rows.map Grid.ofRows
private theorem box19941_31_gram523_run0_eq : (box19941_31_gram522_left.bind (run row19941Orientation.signs 2 0x43ba81b3)) = box19941_31_gram523_run0 := by decide +kernel

private theorem box19941_31_gram523_run : box19941_31_gram522_left.bind (run row19941Orientation.signs 2 0x43ba81b3) = box19941_31_gram523_run0 :=
  box19941_31_gram523_run0_eq

private def box19941_31_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram523_run0 0 0 1 11 (142471575078895) false).map Grid.toRows)
private def box19941_31_gram523_left : Option (Grid 12) := box19941_31_gram523_leftRows.map Grid.ofRows
private theorem box19941_31_gram523_left_eq : splitChild? row19941Orientation.signs box19941_31_gram523_run0 0 0 1 11 (142471575078895) false = box19941_31_gram523_left := by decide +kernel

private def box19941_31_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram523_run0 0 0 1 11 (142471575078895) true).map Grid.toRows)
private def box19941_31_gram523_right : Option (Grid 12) := box19941_31_gram523_rightRows.map Grid.ofRows
private theorem box19941_31_gram523_right_eq : splitChild? row19941Orientation.signs box19941_31_gram523_run0 0 0 1 11 (142471575078895) true = box19941_31_gram523_right := by decide +kernel

private def box19941_31_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram523_left.bind (run row19941Orientation.signs 7 0x70814351754187b354b1b051b731))).map Grid.toRows)
private def box19941_31_gram524_run0 : Option (Grid 12) := box19941_31_gram524_run0Rows.map Grid.ofRows
private theorem box19941_31_gram524_run0_eq : (box19941_31_gram523_left.bind (run row19941Orientation.signs 7 0x70814351754187b354b1b051b731)) = box19941_31_gram524_run0 := by decide +kernel

private theorem box19941_31_gram524_run : box19941_31_gram523_left.bind (run row19941Orientation.signs 7 0x70814351754187b354b1b051b731) = box19941_31_gram524_run0 :=
  box19941_31_gram524_run0_eq

private def box19941_31_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram524_run0 0 0 4 11 (97653386698533) false).map Grid.toRows)
private def box19941_31_gram524_left : Option (Grid 12) := box19941_31_gram524_leftRows.map Grid.ofRows
private theorem box19941_31_gram524_left_eq : splitChild? row19941Orientation.signs box19941_31_gram524_run0 0 0 4 11 (97653386698533) false = box19941_31_gram524_left := by decide +kernel

private def box19941_31_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram524_run0 0 0 4 11 (97653386698533) true).map Grid.toRows)
private def box19941_31_gram524_right : Option (Grid 12) := box19941_31_gram524_rightRows.map Grid.ofRows
private theorem box19941_31_gram524_right_eq : splitChild? row19941Orientation.signs box19941_31_gram524_run0 0 0 4 11 (97653386698533) true = box19941_31_gram524_right := by decide +kernel

private def box19941_31_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram524_left.bind (run row19941Orientation.signs 26 0x70b4b7a3a35174baa5b360526532b7306520632060526571a3415341b041504140316120605243515041403143baa5b4a1b454b1))).map Grid.toRows)
private def box19941_31_gram525_run0 : Option (Grid 12) := box19941_31_gram525_run0Rows.map Grid.ofRows
private theorem box19941_31_gram525_run0_eq : (box19941_31_gram524_left.bind (run row19941Orientation.signs 26 0x70b4b7a3a35174baa5b360526532b7306520632060526571a3415341b041504140316120605243515041403143baa5b4a1b454b1)) = box19941_31_gram525_run0 := by decide +kernel

private theorem box19941_31_gram525_run : box19941_31_gram524_left.bind (run row19941Orientation.signs 26 0x70b4b7a3a35174baa5b360526532b7306520632060526571a3415341b041504140316120605243515041403143baa5b4a1b454b1) = box19941_31_gram525_run0 :=
  box19941_31_gram525_run0_eq

private def box19941_31_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram525_run0 0 0 3 11 (-65803608371569) false).map Grid.toRows)
private def box19941_31_gram525_left : Option (Grid 12) := box19941_31_gram525_leftRows.map Grid.ofRows
private theorem box19941_31_gram525_left_eq : splitChild? row19941Orientation.signs box19941_31_gram525_run0 0 0 3 11 (-65803608371569) false = box19941_31_gram525_left := by decide +kernel

private def box19941_31_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram525_run0 0 0 3 11 (-65803608371569) true).map Grid.toRows)
private def box19941_31_gram525_right : Option (Grid 12) := box19941_31_gram525_rightRows.map Grid.ofRows
private theorem box19941_31_gram525_right_eq : splitChild? row19941Orientation.signs box19941_31_gram525_run0 0 0 3 11 (-65803608371569) true = box19941_31_gram525_right := by decide +kernel

private def box19941_31_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram525_left.bind (run row19941Orientation.signs 32 0xa351618074bab6a786a7a8b387b3a5b3b7a3a632a35153415431b73063203210a5b3a2b3a653b253215360526532a3515341b0415041543140316320321043baa5b32153))).map Grid.toRows)
private def box19941_31_gram526_run0 : Option (Grid 12) := box19941_31_gram526_run0Rows.map Grid.ofRows
private theorem box19941_31_gram526_run0_eq : (box19941_31_gram525_left.bind (run row19941Orientation.signs 32 0xa351618074bab6a786a7a8b387b3a5b3b7a3a632a35153415431b73063203210a5b3a2b3a653b253215360526532a3515341b0415041543140316320321043baa5b32153)) = box19941_31_gram526_run0 := by decide +kernel

private def box19941_31_gram526_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram526_run0.bind (run row19941Orientation.signs 2 0xa3516180))).map Grid.toRows)
private def box19941_31_gram526_run32 : Option (Grid 12) := box19941_31_gram526_run32Rows.map Grid.ofRows
private theorem box19941_31_gram526_run32_eq : (box19941_31_gram526_run0.bind (run row19941Orientation.signs 2 0xa3516180)) = box19941_31_gram526_run32 := by decide +kernel

private theorem box19941_31_gram526_run : box19941_31_gram525_left.bind (run row19941Orientation.signs 34 0xa351618074bab6a786a7a8b387b3a5b3b7a3a632a35153415431b73063203210a5b3a2b3a653b253215360526532a3515341b0415041543140316320321043baa5b32153) = box19941_31_gram526_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0xa351618074bab6a786a7a8b387b3a5b3b7a3a632a35153415431b73063203210a5b3a2b3a653b253215360526532a3515341b0415041543140316320321043baa5b32153 box19941_31_gram526_run0_eq (box19941_31_gram526_run32_eq)

private def box19941_31_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram526_run32 0 0 1 11 (131267027983804) false).map Grid.toRows)
private def box19941_31_gram526_left : Option (Grid 12) := box19941_31_gram526_leftRows.map Grid.ofRows
private theorem box19941_31_gram526_left_eq : splitChild? row19941Orientation.signs box19941_31_gram526_run32 0 0 1 11 (131267027983804) false = box19941_31_gram526_left := by decide +kernel

private def box19941_31_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram526_run32 0 0 1 11 (131267027983804) true).map Grid.toRows)
private def box19941_31_gram526_right : Option (Grid 12) := box19941_31_gram526_rightRows.map Grid.ofRows
private theorem box19941_31_gram526_right_eq : splitChild? row19941Orientation.signs box19941_31_gram526_run32 0 0 1 11 (131267027983804) true = box19941_31_gram526_right := by decide +kernel

private def box19941_31_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram526_left.bind (run row19941Orientation.signs 13 0xa36263b06052b6326032b6715041b7306320321021b554b1b051))).map Grid.toRows)
private def box19941_31_gram527_run0 : Option (Grid 12) := box19941_31_gram527_run0Rows.map Grid.ofRows
private theorem box19941_31_gram527_run0_eq : (box19941_31_gram526_left.bind (run row19941Orientation.signs 13 0xa36263b06052b6326032b6715041b7306320321021b554b1b051)) = box19941_31_gram527_run0 := by decide +kernel

private theorem box19941_31_gram527_run : box19941_31_gram526_left.bind (run row19941Orientation.signs 13 0xa36263b06052b6326032b6715041b7306320321021b554b1b051) = box19941_31_gram527_run0 :=
  box19941_31_gram527_run0_eq

def box19941_31_gram527 : Tree 12 := .close 13 0xa36263b06052b6326032b6715041b7306320321021b554b1b051
private theorem box19941_31_gram527_checked : box19941_31_gram527.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram526_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram527_run (by decide +kernel)

private def box19941_31_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram526_right.bind (run row19941Orientation.signs 20 0x50625041403143ba65a775b460b4a5b3b7a3b63254b153b143b140b1b671b051b341b041b73164b0))).map Grid.toRows)
private def box19941_31_gram528_run0 : Option (Grid 12) := box19941_31_gram528_run0Rows.map Grid.ofRows
private theorem box19941_31_gram528_run0_eq : (box19941_31_gram526_right.bind (run row19941Orientation.signs 20 0x50625041403143ba65a775b460b4a5b3b7a3b63254b153b143b140b1b671b051b341b041b73164b0)) = box19941_31_gram528_run0 := by decide +kernel

private theorem box19941_31_gram528_run : box19941_31_gram526_right.bind (run row19941Orientation.signs 20 0x50625041403143ba65a775b460b4a5b3b7a3b63254b153b143b140b1b671b051b341b041b73164b0) = box19941_31_gram528_run0 :=
  box19941_31_gram528_run0_eq

def box19941_31_gram528 : Tree 12 := .close 20 0x50625041403143ba65a775b460b4a5b3b7a3b63254b153b143b140b1b671b051b341b041b73164b0
private theorem box19941_31_gram528_checked : box19941_31_gram528.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram526_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram528_run (by decide +kernel)

def box19941_31_gram526 : Tree 12 := .split 34 0xa351618074bab6a786a7a8b387b3a5b3b7a3a632a35153415431b73063203210a5b3a2b3a653b253215360526532a3515341b0415041543140316320321043baa5b32153 1 11 (131267027983804) box19941_31_gram527 box19941_31_gram528
private theorem box19941_31_gram526_checked : box19941_31_gram526.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram525_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram526_run box19941_31_gram526_left_eq box19941_31_gram526_right_eq box19941_31_gram527_checked box19941_31_gram528_checked

private def box19941_31_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram525_right.bind (run row19941Orientation.signs 16 0x5362534154316320321043ba65a721b575b4a5b3b7a3a653b2536532b7306320))).map Grid.toRows)
private def box19941_31_gram529_run0 : Option (Grid 12) := box19941_31_gram529_run0Rows.map Grid.ofRows
private theorem box19941_31_gram529_run0_eq : (box19941_31_gram525_right.bind (run row19941Orientation.signs 16 0x5362534154316320321043ba65a721b575b4a5b3b7a3a653b2536532b7306320)) = box19941_31_gram529_run0 := by decide +kernel

private theorem box19941_31_gram529_run : box19941_31_gram525_right.bind (run row19941Orientation.signs 16 0x5362534154316320321043ba65a721b575b4a5b3b7a3a653b2536532b7306320) = box19941_31_gram529_run0 :=
  box19941_31_gram529_run0_eq

def box19941_31_gram529 : Tree 12 := .close 16 0x5362534154316320321043ba65a721b575b4a5b3b7a3a653b2536532b7306320
private theorem box19941_31_gram529_checked : box19941_31_gram529.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram525_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram529_run (by decide +kernel)

def box19941_31_gram525 : Tree 12 := .split 26 0x70b4b7a3a35174baa5b360526532b7306520632060526571a3415341b041504140316120605243515041403143baa5b4a1b454b1 3 11 (-65803608371569) box19941_31_gram526 box19941_31_gram529
private theorem box19941_31_gram525_checked : box19941_31_gram525.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram524_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram525_run box19941_31_gram525_left_eq box19941_31_gram525_right_eq box19941_31_gram526_checked box19941_31_gram529_checked

private def box19941_31_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram524_right.bind (run row19941Orientation.signs 8 0x70b491a4a97474ba4031b73043baa1b4))).map Grid.toRows)
private def box19941_31_gram530_run0 : Option (Grid 12) := box19941_31_gram530_run0Rows.map Grid.ofRows
private theorem box19941_31_gram530_run0_eq : (box19941_31_gram524_right.bind (run row19941Orientation.signs 8 0x70b491a4a97474ba4031b73043baa1b4)) = box19941_31_gram530_run0 := by decide +kernel

private theorem box19941_31_gram530_run : box19941_31_gram524_right.bind (run row19941Orientation.signs 8 0x70b491a4a97474ba4031b73043baa1b4) = box19941_31_gram530_run0 :=
  box19941_31_gram530_run0_eq

private def box19941_31_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram530_run0 0 0 3 11 (-65803608371569) false).map Grid.toRows)
private def box19941_31_gram530_left : Option (Grid 12) := box19941_31_gram530_leftRows.map Grid.ofRows
private theorem box19941_31_gram530_left_eq : splitChild? row19941Orientation.signs box19941_31_gram530_run0 0 0 3 11 (-65803608371569) false = box19941_31_gram530_left := by decide +kernel

private def box19941_31_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram530_run0 0 0 3 11 (-65803608371569) true).map Grid.toRows)
private def box19941_31_gram530_right : Option (Grid 12) := box19941_31_gram530_rightRows.map Grid.ofRows
private theorem box19941_31_gram530_right_eq : splitChild? row19941Orientation.signs box19941_31_gram530_run0 0 0 3 11 (-65803608371569) true = box19941_31_gram530_right := by decide +kernel

private def box19941_31_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram530_left.bind (run row19941Orientation.signs 3 0x74bab253b730))).map Grid.toRows)
private def box19941_31_gram531_run0 : Option (Grid 12) := box19941_31_gram531_run0Rows.map Grid.ofRows
private theorem box19941_31_gram531_run0_eq : (box19941_31_gram530_left.bind (run row19941Orientation.signs 3 0x74bab253b730)) = box19941_31_gram531_run0 := by decide +kernel

private theorem box19941_31_gram531_run : box19941_31_gram530_left.bind (run row19941Orientation.signs 3 0x74bab253b730) = box19941_31_gram531_run0 :=
  box19941_31_gram531_run0_eq

private def box19941_31_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram531_run0 0 0 1 11 (131267027983804) false).map Grid.toRows)
private def box19941_31_gram531_left : Option (Grid 12) := box19941_31_gram531_leftRows.map Grid.ofRows
private theorem box19941_31_gram531_left_eq : splitChild? row19941Orientation.signs box19941_31_gram531_run0 0 0 1 11 (131267027983804) false = box19941_31_gram531_left := by decide +kernel

private def box19941_31_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram531_run0 0 0 1 11 (131267027983804) true).map Grid.toRows)
private def box19941_31_gram531_right : Option (Grid 12) := box19941_31_gram531_rightRows.map Grid.ofRows
private theorem box19941_31_gram531_right_eq : splitChild? row19941Orientation.signs box19941_31_gram531_run0 0 0 1 11 (131267027983804) true = box19941_31_gram531_right := by decide +kernel

private def box19941_31_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram531_left.bind (run row19941Orientation.signs 32 0xa362a632321063b821b5a2b3a653b2535362b632b671b7416120321074ba63b821b5b2535362605265326032b671b741502121306120321074ba63b821b5a3546052a5b154b150b1b671b741))).map Grid.toRows)
private def box19941_31_gram532_run0 : Option (Grid 12) := box19941_31_gram532_run0Rows.map Grid.ofRows
private theorem box19941_31_gram532_run0_eq : (box19941_31_gram531_left.bind (run row19941Orientation.signs 32 0xa362a632321063b821b5a2b3a653b2535362b632b671b7416120321074ba63b821b5b2535362605265326032b671b741502121306120321074ba63b821b5a3546052a5b154b150b1b671b741)) = box19941_31_gram532_run0 := by decide +kernel

private def box19941_31_gram532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram532_run0.bind (run row19941Orientation.signs 6 0xa362a632321063b821b5a2b3))).map Grid.toRows)
private def box19941_31_gram532_run32 : Option (Grid 12) := box19941_31_gram532_run32Rows.map Grid.ofRows
private theorem box19941_31_gram532_run32_eq : (box19941_31_gram532_run0.bind (run row19941Orientation.signs 6 0xa362a632321063b821b5a2b3)) = box19941_31_gram532_run32 := by decide +kernel

private theorem box19941_31_gram532_run : box19941_31_gram531_left.bind (run row19941Orientation.signs 38 0xa362a632321063b821b5a2b3a653b2535362b632b671b7416120321074ba63b821b5b2535362605265326032b671b741502121306120321074ba63b821b5a3546052a5b154b150b1b671b741) = box19941_31_gram532_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0xa362a632321063b821b5a2b3a653b2535362b632b671b7416120321074ba63b821b5b2535362605265326032b671b741502121306120321074ba63b821b5a3546052a5b154b150b1b671b741 box19941_31_gram532_run0_eq (box19941_31_gram532_run32_eq)

def box19941_31_gram532 : Tree 12 := .close 38 0xa362a632321063b821b5a2b3a653b2535362b632b671b7416120321074ba63b821b5b2535362605265326032b671b741502121306120321074ba63b821b5a3546052a5b154b150b1b671b741
private theorem box19941_31_gram532_checked : box19941_31_gram532.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram531_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram532_run (by decide +kernel)

private def box19941_31_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram531_right.bind (run row19941Orientation.signs 26 0xa362a63263b032b0a354a6b3a2b360b3b683b2536052b63265324351b34132b063b8a35454b153b143b150b1b671b051b731b031))).map Grid.toRows)
private def box19941_31_gram533_run0 : Option (Grid 12) := box19941_31_gram533_run0Rows.map Grid.ofRows
private theorem box19941_31_gram533_run0_eq : (box19941_31_gram531_right.bind (run row19941Orientation.signs 26 0xa362a63263b032b0a354a6b3a2b360b3b683b2536052b63265324351b34132b063b8a35454b153b143b150b1b671b051b731b031)) = box19941_31_gram533_run0 := by decide +kernel

private theorem box19941_31_gram533_run : box19941_31_gram531_right.bind (run row19941Orientation.signs 26 0xa362a63263b032b0a354a6b3a2b360b3b683b2536052b63265324351b34132b063b8a35454b153b143b150b1b671b051b731b031) = box19941_31_gram533_run0 :=
  box19941_31_gram533_run0_eq

def box19941_31_gram533 : Tree 12 := .close 26 0xa362a63263b032b0a354a6b3a2b360b3b683b2536052b63265324351b34132b063b8a35454b153b143b150b1b671b051b731b031
private theorem box19941_31_gram533_checked : box19941_31_gram533.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram531_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram533_run (by decide +kernel)

def box19941_31_gram531 : Tree 12 := .split 3 0x74bab253b730 1 11 (131267027983804) box19941_31_gram532 box19941_31_gram533
private theorem box19941_31_gram531_checked : box19941_31_gram531.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram530_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram531_run box19941_31_gram531_left_eq box19941_31_gram531_right_eq box19941_31_gram532_checked box19941_31_gram533_checked

private def box19941_31_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram530_right.bind (run row19941Orientation.signs 32 0xb632321063b821b5b683b2535362b63263912130b6206120321093b821b5b97491749783b2535362605265326132603250b1b671b73021306120321074ba93b863b821b5b97487b3b783b083b253b671b730))).map Grid.toRows)
private def box19941_31_gram534_run0 : Option (Grid 12) := box19941_31_gram534_run0Rows.map Grid.ofRows
private theorem box19941_31_gram534_run0_eq : (box19941_31_gram530_right.bind (run row19941Orientation.signs 32 0xb632321063b821b5b683b2535362b63263912130b6206120321093b821b5b97491749783b2535362605265326132603250b1b671b73021306120321074ba93b863b821b5b97487b3b783b083b253b671b730)) = box19941_31_gram534_run0 := by decide +kernel

private def box19941_31_gram534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram534_run0.bind (run row19941Orientation.signs 9 0xb632321063b821b5b683b2535362b6326391))).map Grid.toRows)
private def box19941_31_gram534_run32 : Option (Grid 12) := box19941_31_gram534_run32Rows.map Grid.ofRows
private theorem box19941_31_gram534_run32_eq : (box19941_31_gram534_run0.bind (run row19941Orientation.signs 9 0xb632321063b821b5b683b2535362b6326391)) = box19941_31_gram534_run32 := by decide +kernel

private theorem box19941_31_gram534_run : box19941_31_gram530_right.bind (run row19941Orientation.signs 41 0xb632321063b821b5b683b2535362b63263912130b6206120321093b821b5b97491749783b2535362605265326132603250b1b671b73021306120321074ba93b863b821b5b97487b3b783b083b253b671b730) = box19941_31_gram534_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0xb632321063b821b5b683b2535362b63263912130b6206120321093b821b5b97491749783b2535362605265326132603250b1b671b73021306120321074ba93b863b821b5b97487b3b783b083b253b671b730 box19941_31_gram534_run0_eq (box19941_31_gram534_run32_eq)

def box19941_31_gram534 : Tree 12 := .close 41 0xb632321063b821b5b683b2535362b63263912130b6206120321093b821b5b97491749783b2535362605265326132603250b1b671b73021306120321074ba93b863b821b5b97487b3b783b083b253b671b730
private theorem box19941_31_gram534_checked : box19941_31_gram534.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram530_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram534_run (by decide +kernel)

def box19941_31_gram530 : Tree 12 := .split 8 0x70b491a4a97474ba4031b73043baa1b4 3 11 (-65803608371569) box19941_31_gram531 box19941_31_gram534
private theorem box19941_31_gram530_checked : box19941_31_gram530.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram524_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram530_run box19941_31_gram530_left_eq box19941_31_gram530_right_eq box19941_31_gram531_checked box19941_31_gram534_checked

def box19941_31_gram524 : Tree 12 := .split 7 0x70814351754187b354b1b051b731 4 11 (97653386698533) box19941_31_gram525 box19941_31_gram530
private theorem box19941_31_gram524_checked : box19941_31_gram524.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram523_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram524_run box19941_31_gram524_left_eq box19941_31_gram524_right_eq box19941_31_gram525_checked box19941_31_gram530_checked

private def box19941_31_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram523_right.bind (run row19941Orientation.signs 21 0x63ba63b8a6b3b6326381b341a341612043baa1b481b361b3b683b253605243b150b1b671b341b731b031))).map Grid.toRows)
private def box19941_31_gram535_run0 : Option (Grid 12) := box19941_31_gram535_run0Rows.map Grid.ofRows
private theorem box19941_31_gram535_run0_eq : (box19941_31_gram523_right.bind (run row19941Orientation.signs 21 0x63ba63b8a6b3b6326381b341a341612043baa1b481b361b3b683b253605243b150b1b671b341b731b031)) = box19941_31_gram535_run0 := by decide +kernel

private theorem box19941_31_gram535_run : box19941_31_gram523_right.bind (run row19941Orientation.signs 21 0x63ba63b8a6b3b6326381b341a341612043baa1b481b361b3b683b253605243b150b1b671b341b731b031) = box19941_31_gram535_run0 :=
  box19941_31_gram535_run0_eq

def box19941_31_gram535 : Tree 12 := .close 21 0x63ba63b8a6b3b6326381b341a341612043baa1b481b361b3b683b253605243b150b1b671b341b731b031
private theorem box19941_31_gram535_checked : box19941_31_gram535.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram523_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram535_run (by decide +kernel)

def box19941_31_gram523 : Tree 12 := .split 2 0x43ba81b3 1 11 (142471575078895) box19941_31_gram524 box19941_31_gram535
private theorem box19941_31_gram523_checked : box19941_31_gram523.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram522_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram523_run box19941_31_gram523_left_eq box19941_31_gram523_right_eq box19941_31_gram524_checked box19941_31_gram535_checked

private def box19941_31_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram522_right.bind (run row19941Orientation.signs 18 0x607363b260b2b652653265206320b2536052603250b1708132b087b381b3b683b083b253))).map Grid.toRows)
private def box19941_31_gram536_run0 : Option (Grid 12) := box19941_31_gram536_run0Rows.map Grid.ofRows
private theorem box19941_31_gram536_run0_eq : (box19941_31_gram522_right.bind (run row19941Orientation.signs 18 0x607363b260b2b652653265206320b2536052603250b1708132b087b381b3b683b083b253)) = box19941_31_gram536_run0 := by decide +kernel

private theorem box19941_31_gram536_run : box19941_31_gram522_right.bind (run row19941Orientation.signs 18 0x607363b260b2b652653265206320b2536052603250b1708132b087b381b3b683b083b253) = box19941_31_gram536_run0 :=
  box19941_31_gram536_run0_eq

def box19941_31_gram536 : Tree 12 := .close 18 0x607363b260b2b652653265206320b2536052603250b1708132b087b381b3b683b083b253
private theorem box19941_31_gram536_checked : box19941_31_gram536.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram522_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram536_run (by decide +kernel)

def box19941_31_gram522 : Tree 12 := .split 0 0x0 3 11 (-54011106957043) box19941_31_gram523 box19941_31_gram536
private theorem box19941_31_gram522_checked : box19941_31_gram522.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram520_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram522_run box19941_31_gram522_left_eq box19941_31_gram522_right_eq box19941_31_gram523_checked box19941_31_gram536_checked

def box19941_31_gram520 : Tree 12 := .split 1 0xb051 4 11 (75244292508352) box19941_31_gram521 box19941_31_gram522
private theorem box19941_31_gram520_checked : box19941_31_gram520.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram519_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram520_run box19941_31_gram520_left_eq box19941_31_gram520_right_eq box19941_31_gram521_checked box19941_31_gram522_checked

private def box19941_31_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram519_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_31_gram537_run0 : Option (Grid 12) := box19941_31_gram537_run0Rows.map Grid.ofRows
private theorem box19941_31_gram537_run0_eq : (box19941_31_gram519_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_31_gram537_run0 := by decide +kernel

private theorem box19941_31_gram537_run : box19941_31_gram519_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_31_gram537_run0 :=
  box19941_31_gram537_run0_eq

def box19941_31_gram537 : Tree 12 := .close 1 0xb031
private theorem box19941_31_gram537_checked : box19941_31_gram537.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram519_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram537_run (by decide +kernel)

def box19941_31_gram519 : Tree 12 := .split 3 0xa2b5b083b253 1 11 (164880669269076) box19941_31_gram520 box19941_31_gram537
private theorem box19941_31_gram519_checked : box19941_31_gram519.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram507_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram519_run box19941_31_gram519_left_eq box19941_31_gram519_right_eq box19941_31_gram520_checked box19941_31_gram537_checked

def box19941_31_gram507 : Tree 12 := .split 0 0x0 3 11 (-77596109786095) box19941_31_gram508 box19941_31_gram519
theorem box19941_31_gram507_checked : box19941_31_gram507.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram506_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram507_run box19941_31_gram507_left_eq box19941_31_gram507_right_eq box19941_31_gram508_checked box19941_31_gram519_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
