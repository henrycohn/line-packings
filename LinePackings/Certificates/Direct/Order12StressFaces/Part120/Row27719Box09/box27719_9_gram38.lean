module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box09.Bounds

/-! # Gram checks for row 27719 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_9_gram38_run : box27719_9_gram8_right.bind (run row27719Orientation.signs 0 0x0) = box27719_9_gram8_right :=
  run_from_zero row27719Orientation.signs 0 box27719_9_gram8_right

private def box27719_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram8_right 0 0 0 6 (161441033371359) false).map Grid.toRows)
private def box27719_9_gram38_left : Option (Grid 12) := box27719_9_gram38_leftRows.map Grid.ofRows
private theorem box27719_9_gram38_left_eq : splitChild? row27719Orientation.signs box27719_9_gram8_right 0 0 0 6 (161441033371359) false = box27719_9_gram38_left := by decide +kernel

private def box27719_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram8_right 0 0 0 6 (161441033371359) true).map Grid.toRows)
private def box27719_9_gram38_right : Option (Grid 12) := box27719_9_gram38_rightRows.map Grid.ofRows
private theorem box27719_9_gram38_right_eq : splitChild? row27719Orientation.signs box27719_9_gram8_right 0 0 0 6 (161441033371359) true = box27719_9_gram38_right := by decide +kernel

private theorem box27719_9_gram39_run : box27719_9_gram38_left.bind (run row27719Orientation.signs 0 0x0) = box27719_9_gram38_left :=
  run_from_zero row27719Orientation.signs 0 box27719_9_gram38_left

private def box27719_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram38_left 0 0 1 6 (162505405643904) false).map Grid.toRows)
private def box27719_9_gram39_left : Option (Grid 12) := box27719_9_gram39_leftRows.map Grid.ofRows
private theorem box27719_9_gram39_left_eq : splitChild? row27719Orientation.signs box27719_9_gram38_left 0 0 1 6 (162505405643904) false = box27719_9_gram39_left := by decide +kernel

private def box27719_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram38_left 0 0 1 6 (162505405643904) true).map Grid.toRows)
private def box27719_9_gram39_right : Option (Grid 12) := box27719_9_gram39_rightRows.map Grid.ofRows
private theorem box27719_9_gram39_right_eq : splitChild? row27719Orientation.signs box27719_9_gram38_left 0 0 1 6 (162505405643904) true = box27719_9_gram39_right := by decide +kernel

private def box27719_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram39_left.bind (run row27719Orientation.signs 8 0x645184b954b1b4905490b165b0655061))).map Grid.toRows)
private def box27719_9_gram40_run0 : Option (Grid 12) := box27719_9_gram40_run0Rows.map Grid.ofRows
private theorem box27719_9_gram40_run0_eq : (box27719_9_gram39_left.bind (run row27719Orientation.signs 8 0x645184b954b1b4905490b165b0655061)) = box27719_9_gram40_run0 := by decide +kernel

private theorem box27719_9_gram40_run : box27719_9_gram39_left.bind (run row27719Orientation.signs 8 0x645184b954b1b4905490b165b0655061) = box27719_9_gram40_run0 :=
  box27719_9_gram40_run0_eq

private def box27719_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram40_run0 0 0 0 6 (138420428953118) false).map Grid.toRows)
private def box27719_9_gram40_left : Option (Grid 12) := box27719_9_gram40_leftRows.map Grid.ofRows
private theorem box27719_9_gram40_left_eq : splitChild? row27719Orientation.signs box27719_9_gram40_run0 0 0 0 6 (138420428953118) false = box27719_9_gram40_left := by decide +kernel

private def box27719_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram40_run0 0 0 0 6 (138420428953118) true).map Grid.toRows)
private def box27719_9_gram40_right : Option (Grid 12) := box27719_9_gram40_rightRows.map Grid.ofRows
private theorem box27719_9_gram40_right_eq : splitChild? row27719Orientation.signs box27719_9_gram40_run0 0 0 0 6 (138420428953118) true = box27719_9_gram40_right := by decide +kernel

private def box27719_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram40_left.bind (run row27719Orientation.signs 7 0x64b1b4903210a386b06121606310))).map Grid.toRows)
private def box27719_9_gram41_run0 : Option (Grid 12) := box27719_9_gram41_run0Rows.map Grid.ofRows
private theorem box27719_9_gram41_run0_eq : (box27719_9_gram40_left.bind (run row27719Orientation.signs 7 0x64b1b4903210a386b06121606310)) = box27719_9_gram41_run0 := by decide +kernel

private theorem box27719_9_gram41_run : box27719_9_gram40_left.bind (run row27719Orientation.signs 7 0x64b1b4903210a386b06121606310) = box27719_9_gram41_run0 :=
  box27719_9_gram41_run0_eq

private def box27719_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram41_run0 0 0 1 6 (140016987361936) false).map Grid.toRows)
private def box27719_9_gram41_left : Option (Grid 12) := box27719_9_gram41_leftRows.map Grid.ofRows
private theorem box27719_9_gram41_left_eq : splitChild? row27719Orientation.signs box27719_9_gram41_run0 0 0 1 6 (140016987361936) false = box27719_9_gram41_left := by decide +kernel

private def box27719_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram41_run0 0 0 1 6 (140016987361936) true).map Grid.toRows)
private def box27719_9_gram41_right : Option (Grid 12) := box27719_9_gram41_rightRows.map Grid.ofRows
private theorem box27719_9_gram41_right_eq : splitChild? row27719Orientation.signs box27719_9_gram41_run0 0 0 1 6 (140016987361936) true = box27719_9_gram41_right := by decide +kernel

private def box27719_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram41_left.bind (run row27719Orientation.signs 20 0x642042a7a486a26386b184b164b140b1b061b4903250a386b165526340b15261b061506121606310))).map Grid.toRows)
private def box27719_9_gram42_run0 : Option (Grid 12) := box27719_9_gram42_run0Rows.map Grid.ofRows
private theorem box27719_9_gram42_run0_eq : (box27719_9_gram41_left.bind (run row27719Orientation.signs 20 0x642042a7a486a26386b184b164b140b1b061b4903250a386b165526340b15261b061506121606310)) = box27719_9_gram42_run0 := by decide +kernel

private theorem box27719_9_gram42_run : box27719_9_gram41_left.bind (run row27719Orientation.signs 20 0x642042a7a486a26386b184b164b140b1b061b4903250a386b165526340b15261b061506121606310) = box27719_9_gram42_run0 :=
  box27719_9_gram42_run0_eq

def box27719_9_gram42 : Tree 12 := .close 20 0x642042a7a486a26386b184b164b140b1b061b4903250a386b165526340b15261b061506121606310
private theorem box27719_9_gram42_checked : box27719_9_gram42.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram41_left = true :=
  Tree.checkToFrom_close_eq box27719_9_gram42_run (by decide +kernel)

private def box27719_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram41_right.bind (run row27719Orientation.signs 11 0x604264b1b461642042a7b165a463a263426064106310))).map Grid.toRows)
private def box27719_9_gram43_run0 : Option (Grid 12) := box27719_9_gram43_run0Rows.map Grid.ofRows
private theorem box27719_9_gram43_run0_eq : (box27719_9_gram41_right.bind (run row27719Orientation.signs 11 0x604264b1b461642042a7b165a463a263426064106310)) = box27719_9_gram43_run0 := by decide +kernel

private theorem box27719_9_gram43_run : box27719_9_gram41_right.bind (run row27719Orientation.signs 11 0x604264b1b461642042a7b165a463a263426064106310) = box27719_9_gram43_run0 :=
  box27719_9_gram43_run0_eq

def box27719_9_gram43 : Tree 12 := .close 11 0x604264b1b461642042a7b165a463a263426064106310
private theorem box27719_9_gram43_checked : box27719_9_gram43.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram41_right = true :=
  Tree.checkToFrom_close_eq box27719_9_gram43_run (by decide +kernel)

def box27719_9_gram41 : Tree 12 := .split 7 0x64b1b4903210a386b06121606310 1 6 (140016987361936) box27719_9_gram42 box27719_9_gram43
private theorem box27719_9_gram41_checked : box27719_9_gram41.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram40_left = true :=
  Tree.checkToFrom_split_eq box27719_9_gram41_run box27719_9_gram41_left_eq box27719_9_gram41_right_eq box27719_9_gram42_checked box27719_9_gram43_checked

private theorem box27719_9_gram44_run : box27719_9_gram40_right.bind (run row27719Orientation.signs 0 0x0) = box27719_9_gram40_right :=
  run_from_zero row27719Orientation.signs 0 box27719_9_gram40_right

private def box27719_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram40_right 0 0 1 6 (140016987361936) false).map Grid.toRows)
private def box27719_9_gram44_left : Option (Grid 12) := box27719_9_gram44_leftRows.map Grid.ofRows
private theorem box27719_9_gram44_left_eq : splitChild? row27719Orientation.signs box27719_9_gram40_right 0 0 1 6 (140016987361936) false = box27719_9_gram44_left := by decide +kernel

private def box27719_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram40_right 0 0 1 6 (140016987361936) true).map Grid.toRows)
private def box27719_9_gram44_right : Option (Grid 12) := box27719_9_gram44_rightRows.map Grid.ofRows
private theorem box27719_9_gram44_right_eq : splitChild? row27719Orientation.signs box27719_9_gram40_right 0 0 1 6 (140016987361936) true = box27719_9_gram44_right := by decide +kernel

private def box27719_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram44_left.bind (run row27719Orientation.signs 17 0x642042a7a486a26386b184b164b142b1b4903250a386b2615261b061506121606310))).map Grid.toRows)
private def box27719_9_gram45_run0 : Option (Grid 12) := box27719_9_gram45_run0Rows.map Grid.ofRows
private theorem box27719_9_gram45_run0_eq : (box27719_9_gram44_left.bind (run row27719Orientation.signs 17 0x642042a7a486a26386b184b164b142b1b4903250a386b2615261b061506121606310)) = box27719_9_gram45_run0 := by decide +kernel

private theorem box27719_9_gram45_run : box27719_9_gram44_left.bind (run row27719Orientation.signs 17 0x642042a7a486a26386b184b164b142b1b4903250a386b2615261b061506121606310) = box27719_9_gram45_run0 :=
  box27719_9_gram45_run0_eq

def box27719_9_gram45 : Tree 12 := .close 17 0x642042a7a486a26386b184b164b142b1b4903250a386b2615261b061506121606310
private theorem box27719_9_gram45_checked : box27719_9_gram45.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram44_left = true :=
  Tree.checkToFrom_close_eq box27719_9_gram45_run (by decide +kernel)

private def box27719_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram44_right.bind (run row27719Orientation.signs 14 0x642042a7a486a26386b184b164b1b4903210a386b165b06121606310))).map Grid.toRows)
private def box27719_9_gram46_run0 : Option (Grid 12) := box27719_9_gram46_run0Rows.map Grid.ofRows
private theorem box27719_9_gram46_run0_eq : (box27719_9_gram44_right.bind (run row27719Orientation.signs 14 0x642042a7a486a26386b184b164b1b4903210a386b165b06121606310)) = box27719_9_gram46_run0 := by decide +kernel

private theorem box27719_9_gram46_run : box27719_9_gram44_right.bind (run row27719Orientation.signs 14 0x642042a7a486a26386b184b164b1b4903210a386b165b06121606310) = box27719_9_gram46_run0 :=
  box27719_9_gram46_run0_eq

def box27719_9_gram46 : Tree 12 := .close 14 0x642042a7a486a26386b184b164b1b4903210a386b165b06121606310
private theorem box27719_9_gram46_checked : box27719_9_gram46.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box27719_9_gram46_run (by decide +kernel)

def box27719_9_gram44 : Tree 12 := .split 0 0x0 1 6 (140016987361936) box27719_9_gram45 box27719_9_gram46
private theorem box27719_9_gram44_checked : box27719_9_gram44.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram40_right = true :=
  Tree.checkToFrom_split_eq box27719_9_gram44_run box27719_9_gram44_left_eq box27719_9_gram44_right_eq box27719_9_gram45_checked box27719_9_gram46_checked

def box27719_9_gram40 : Tree 12 := .split 8 0x645184b954b1b4905490b165b0655061 0 6 (138420428953118) box27719_9_gram41 box27719_9_gram44
private theorem box27719_9_gram40_checked : box27719_9_gram40.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram39_left = true :=
  Tree.checkToFrom_split_eq box27719_9_gram40_run box27719_9_gram40_left_eq box27719_9_gram40_right_eq box27719_9_gram41_checked box27719_9_gram44_checked

private def box27719_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram39_right.bind (run row27719Orientation.signs 25 0x32502130526332505263325052633250526332505263325052633210645154b15490526021303210b165b065506121606310))).map Grid.toRows)
private def box27719_9_gram47_run0 : Option (Grid 12) := box27719_9_gram47_run0Rows.map Grid.ofRows
private theorem box27719_9_gram47_run0_eq : (box27719_9_gram39_right.bind (run row27719Orientation.signs 25 0x32502130526332505263325052633250526332505263325052633210645154b15490526021303210b165b065506121606310)) = box27719_9_gram47_run0 := by decide +kernel

private theorem box27719_9_gram47_run : box27719_9_gram39_right.bind (run row27719Orientation.signs 25 0x32502130526332505263325052633250526332505263325052633210645154b15490526021303210b165b065506121606310) = box27719_9_gram47_run0 :=
  box27719_9_gram47_run0_eq

private def box27719_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram47_run0 0 0 0 6 (138420428953118) false).map Grid.toRows)
private def box27719_9_gram47_left : Option (Grid 12) := box27719_9_gram47_leftRows.map Grid.ofRows
private theorem box27719_9_gram47_left_eq : splitChild? row27719Orientation.signs box27719_9_gram47_run0 0 0 0 6 (138420428953118) false = box27719_9_gram47_left := by decide +kernel

private def box27719_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram47_run0 0 0 0 6 (138420428953118) true).map Grid.toRows)
private def box27719_9_gram47_right : Option (Grid 12) := box27719_9_gram47_rightRows.map Grid.ofRows
private theorem box27719_9_gram47_right_eq : splitChild? row27719Orientation.signs box27719_9_gram47_run0 0 0 0 6 (138420428953118) true = box27719_9_gram47_right := by decide +kernel

private def box27719_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram47_left.bind (run row27719Orientation.signs 32 0x4031432121304310321043b942a7b365a463a26340b1645153215460435021306320612064103210a386b165b06540b1b06150616451546021602130612064106310))).map Grid.toRows)
private def box27719_9_gram48_run0 : Option (Grid 12) := box27719_9_gram48_run0Rows.map Grid.ofRows
private theorem box27719_9_gram48_run0_eq : (box27719_9_gram47_left.bind (run row27719Orientation.signs 32 0x4031432121304310321043b942a7b365a463a26340b1645153215460435021306320612064103210a386b165b06540b1b06150616451546021602130612064106310)) = box27719_9_gram48_run0 := by decide +kernel

private def box27719_9_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram48_run0.bind (run row27719Orientation.signs 1 0x4031))).map Grid.toRows)
private def box27719_9_gram48_run32 : Option (Grid 12) := box27719_9_gram48_run32Rows.map Grid.ofRows
private theorem box27719_9_gram48_run32_eq : (box27719_9_gram48_run0.bind (run row27719Orientation.signs 1 0x4031)) = box27719_9_gram48_run32 := by decide +kernel

private theorem box27719_9_gram48_run : box27719_9_gram47_left.bind (run row27719Orientation.signs 33 0x4031432121304310321043b942a7b365a463a26340b1645153215460435021306320612064103210a386b165b06540b1b06150616451546021602130612064106310) = box27719_9_gram48_run32 :=
  run_from_eq row27719Orientation.signs 32 1 0x4031432121304310321043b942a7b365a463a26340b1645153215460435021306320612064103210a386b165b06540b1b06150616451546021602130612064106310 box27719_9_gram48_run0_eq (box27719_9_gram48_run32_eq)

def box27719_9_gram48 : Tree 12 := .close 33 0x4031432121304310321043b942a7b365a463a26340b1645153215460435021306320612064103210a386b165b06540b1b06150616451546021602130612064106310
private theorem box27719_9_gram48_checked : box27719_9_gram48.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram47_left = true :=
  Tree.checkToFrom_close_eq box27719_9_gram48_run (by decide +kernel)

private def box27719_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram47_right.bind (run row27719Orientation.signs 4 0x21303210a3862160))).map Grid.toRows)
private def box27719_9_gram49_run0 : Option (Grid 12) := box27719_9_gram49_run0Rows.map Grid.ofRows
private theorem box27719_9_gram49_run0_eq : (box27719_9_gram47_right.bind (run row27719Orientation.signs 4 0x21303210a3862160)) = box27719_9_gram49_run0 := by decide +kernel

private theorem box27719_9_gram49_run : box27719_9_gram47_right.bind (run row27719Orientation.signs 4 0x21303210a3862160) = box27719_9_gram49_run0 :=
  box27719_9_gram49_run0_eq

private def box27719_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram49_run0 0 0 1 6 (184993823925872) false).map Grid.toRows)
private def box27719_9_gram49_left : Option (Grid 12) := box27719_9_gram49_leftRows.map Grid.ofRows
private theorem box27719_9_gram49_left_eq : splitChild? row27719Orientation.signs box27719_9_gram49_run0 0 0 1 6 (184993823925872) false = box27719_9_gram49_left := by decide +kernel

private def box27719_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram49_run0 0 0 1 6 (184993823925872) true).map Grid.toRows)
private def box27719_9_gram49_right : Option (Grid 12) := box27719_9_gram49_rightRows.map Grid.ofRows
private theorem box27719_9_gram49_right_eq : splitChild? row27719Orientation.signs box27719_9_gram49_run0 0 0 1 6 (184993823925872) true = box27719_9_gram49_right := by decide +kernel

private def box27719_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram49_left.bind (run row27719Orientation.signs 16 0x642042a7a463a26364b140b1b061b490642042a7a386b165a463a26364516310))).map Grid.toRows)
private def box27719_9_gram50_run0 : Option (Grid 12) := box27719_9_gram50_run0Rows.map Grid.ofRows
private theorem box27719_9_gram50_run0_eq : (box27719_9_gram49_left.bind (run row27719Orientation.signs 16 0x642042a7a463a26364b140b1b061b490642042a7a386b165a463a26364516310)) = box27719_9_gram50_run0 := by decide +kernel

private theorem box27719_9_gram50_run : box27719_9_gram49_left.bind (run row27719Orientation.signs 16 0x642042a7a463a26364b140b1b061b490642042a7a386b165a463a26364516310) = box27719_9_gram50_run0 :=
  box27719_9_gram50_run0_eq

def box27719_9_gram50 : Tree 12 := .close 16 0x642042a7a463a26364b140b1b061b490642042a7a386b165a463a26364516310
private theorem box27719_9_gram50_checked : box27719_9_gram50.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram49_left = true :=
  Tree.checkToFrom_close_eq box27719_9_gram50_run (by decide +kernel)

private def box27719_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram49_right.bind (run row27719Orientation.signs 25 0x432121304310321043b942a7b365a463a26340b164515321213063205410321043a6a386b165b06550616451216064106310))).map Grid.toRows)
private def box27719_9_gram51_run0 : Option (Grid 12) := box27719_9_gram51_run0Rows.map Grid.ofRows
private theorem box27719_9_gram51_run0_eq : (box27719_9_gram49_right.bind (run row27719Orientation.signs 25 0x432121304310321043b942a7b365a463a26340b164515321213063205410321043a6a386b165b06550616451216064106310)) = box27719_9_gram51_run0 := by decide +kernel

private theorem box27719_9_gram51_run : box27719_9_gram49_right.bind (run row27719Orientation.signs 25 0x432121304310321043b942a7b365a463a26340b164515321213063205410321043a6a386b165b06550616451216064106310) = box27719_9_gram51_run0 :=
  box27719_9_gram51_run0_eq

def box27719_9_gram51 : Tree 12 := .close 25 0x432121304310321043b942a7b365a463a26340b164515321213063205410321043a6a386b165b06550616451216064106310
private theorem box27719_9_gram51_checked : box27719_9_gram51.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram49_right = true :=
  Tree.checkToFrom_close_eq box27719_9_gram51_run (by decide +kernel)

def box27719_9_gram49 : Tree 12 := .split 4 0x21303210a3862160 1 6 (184993823925872) box27719_9_gram50 box27719_9_gram51
private theorem box27719_9_gram49_checked : box27719_9_gram49.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram47_right = true :=
  Tree.checkToFrom_split_eq box27719_9_gram49_run box27719_9_gram49_left_eq box27719_9_gram49_right_eq box27719_9_gram50_checked box27719_9_gram51_checked

def box27719_9_gram47 : Tree 12 := .split 25 0x32502130526332505263325052633250526332505263325052633210645154b15490526021303210b165b065506121606310 0 6 (138420428953118) box27719_9_gram48 box27719_9_gram49
private theorem box27719_9_gram47_checked : box27719_9_gram47.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram39_right = true :=
  Tree.checkToFrom_split_eq box27719_9_gram47_run box27719_9_gram47_left_eq box27719_9_gram47_right_eq box27719_9_gram48_checked box27719_9_gram49_checked

def box27719_9_gram39 : Tree 12 := .split 0 0x0 1 6 (162505405643904) box27719_9_gram40 box27719_9_gram47
private theorem box27719_9_gram39_checked : box27719_9_gram39.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram38_left = true :=
  Tree.checkToFrom_split_eq box27719_9_gram39_run box27719_9_gram39_left_eq box27719_9_gram39_right_eq box27719_9_gram40_checked box27719_9_gram47_checked

private theorem box27719_9_gram52_run : box27719_9_gram38_right.bind (run row27719Orientation.signs 0 0x0) = box27719_9_gram38_right :=
  run_from_zero row27719Orientation.signs 0 box27719_9_gram38_right

private def box27719_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram38_right 0 0 1 6 (162505405643904) false).map Grid.toRows)
private def box27719_9_gram52_left : Option (Grid 12) := box27719_9_gram52_leftRows.map Grid.ofRows
private theorem box27719_9_gram52_left_eq : splitChild? row27719Orientation.signs box27719_9_gram38_right 0 0 1 6 (162505405643904) false = box27719_9_gram52_left := by decide +kernel

private def box27719_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram38_right 0 0 1 6 (162505405643904) true).map Grid.toRows)
private def box27719_9_gram52_right : Option (Grid 12) := box27719_9_gram52_rightRows.map Grid.ofRows
private theorem box27719_9_gram52_right_eq : splitChild? row27719Orientation.signs box27719_9_gram38_right 0 0 1 6 (162505405643904) true = box27719_9_gram52_right := by decide +kernel

private def box27719_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram52_left.bind (run row27719Orientation.signs 2 0x54b1b165))).map Grid.toRows)
private def box27719_9_gram53_run0 : Option (Grid 12) := box27719_9_gram53_run0Rows.map Grid.ofRows
private theorem box27719_9_gram53_run0_eq : (box27719_9_gram52_left.bind (run row27719Orientation.signs 2 0x54b1b165)) = box27719_9_gram53_run0 := by decide +kernel

private theorem box27719_9_gram53_run : box27719_9_gram52_left.bind (run row27719Orientation.signs 2 0x54b1b165) = box27719_9_gram53_run0 :=
  box27719_9_gram53_run0_eq

private def box27719_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram53_run0 0 0 0 6 (184461637789600) false).map Grid.toRows)
private def box27719_9_gram53_left : Option (Grid 12) := box27719_9_gram53_leftRows.map Grid.ofRows
private theorem box27719_9_gram53_left_eq : splitChild? row27719Orientation.signs box27719_9_gram53_run0 0 0 0 6 (184461637789600) false = box27719_9_gram53_left := by decide +kernel

private def box27719_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram53_run0 0 0 0 6 (184461637789600) true).map Grid.toRows)
private def box27719_9_gram53_right : Option (Grid 12) := box27719_9_gram53_rightRows.map Grid.ofRows
private theorem box27719_9_gram53_right_eq : splitChild? row27719Orientation.signs box27719_9_gram53_run0 0 0 0 6 (184461637789600) true = box27719_9_gram53_right := by decide +kernel

private def box27719_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram53_left.bind (run row27719Orientation.signs 8 0x84b9b490b410b0615490b06550612160))).map Grid.toRows)
private def box27719_9_gram54_run0 : Option (Grid 12) := box27719_9_gram54_run0Rows.map Grid.ofRows
private theorem box27719_9_gram54_run0_eq : (box27719_9_gram53_left.bind (run row27719Orientation.signs 8 0x84b9b490b410b0615490b06550612160)) = box27719_9_gram54_run0 := by decide +kernel

private theorem box27719_9_gram54_run : box27719_9_gram53_left.bind (run row27719Orientation.signs 8 0x84b9b490b410b0615490b06550612160) = box27719_9_gram54_run0 :=
  box27719_9_gram54_run0_eq

private def box27719_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram54_run0 0 0 1 6 (140016987361936) false).map Grid.toRows)
private def box27719_9_gram54_left : Option (Grid 12) := box27719_9_gram54_leftRows.map Grid.ofRows
private theorem box27719_9_gram54_left_eq : splitChild? row27719Orientation.signs box27719_9_gram54_run0 0 0 1 6 (140016987361936) false = box27719_9_gram54_left := by decide +kernel

private def box27719_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram54_run0 0 0 1 6 (140016987361936) true).map Grid.toRows)
private def box27719_9_gram54_right : Option (Grid 12) := box27719_9_gram54_rightRows.map Grid.ofRows
private theorem box27719_9_gram54_right_eq : splitChild? row27719Orientation.signs box27719_9_gram54_run0 0 0 1 6 (140016987361936) true = box27719_9_gram54_right := by decide +kernel

private def box27719_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram54_left.bind (run row27719Orientation.signs 17 0x642042a7a486a26384b164b142b1b261b4903250a386b1655261b061506164516310))).map Grid.toRows)
private def box27719_9_gram55_run0 : Option (Grid 12) := box27719_9_gram55_run0Rows.map Grid.ofRows
private theorem box27719_9_gram55_run0_eq : (box27719_9_gram54_left.bind (run row27719Orientation.signs 17 0x642042a7a486a26384b164b142b1b261b4903250a386b1655261b061506164516310)) = box27719_9_gram55_run0 := by decide +kernel

private theorem box27719_9_gram55_run : box27719_9_gram54_left.bind (run row27719Orientation.signs 17 0x642042a7a486a26384b164b142b1b261b4903250a386b1655261b061506164516310) = box27719_9_gram55_run0 :=
  box27719_9_gram55_run0_eq

def box27719_9_gram55 : Tree 12 := .close 17 0x642042a7a486a26384b164b142b1b261b4903250a386b1655261b061506164516310
private theorem box27719_9_gram55_checked : box27719_9_gram55.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram54_left = true :=
  Tree.checkToFrom_close_eq box27719_9_gram55_run (by decide +kernel)

private def box27719_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram54_right.bind (run row27719Orientation.signs 14 0x642042a7a486a26384b164b1b4903250a3865261b061506164516310))).map Grid.toRows)
private def box27719_9_gram56_run0 : Option (Grid 12) := box27719_9_gram56_run0Rows.map Grid.ofRows
private theorem box27719_9_gram56_run0_eq : (box27719_9_gram54_right.bind (run row27719Orientation.signs 14 0x642042a7a486a26384b164b1b4903250a3865261b061506164516310)) = box27719_9_gram56_run0 := by decide +kernel

private theorem box27719_9_gram56_run : box27719_9_gram54_right.bind (run row27719Orientation.signs 14 0x642042a7a486a26384b164b1b4903250a3865261b061506164516310) = box27719_9_gram56_run0 :=
  box27719_9_gram56_run0_eq

def box27719_9_gram56 : Tree 12 := .close 14 0x642042a7a486a26384b164b1b4903250a3865261b061506164516310
private theorem box27719_9_gram56_checked : box27719_9_gram56.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram54_right = true :=
  Tree.checkToFrom_close_eq box27719_9_gram56_run (by decide +kernel)

def box27719_9_gram54 : Tree 12 := .split 8 0x84b9b490b410b0615490b06550612160 1 6 (140016987361936) box27719_9_gram55 box27719_9_gram56
private theorem box27719_9_gram54_checked : box27719_9_gram54.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram53_left = true :=
  Tree.checkToFrom_split_eq box27719_9_gram54_run box27719_9_gram54_left_eq box27719_9_gram54_right_eq box27719_9_gram55_checked box27719_9_gram56_checked

private def box27719_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram53_right.bind (run row27719Orientation.signs 2 0xb0655061))).map Grid.toRows)
private def box27719_9_gram57_run0 : Option (Grid 12) := box27719_9_gram57_run0Rows.map Grid.ofRows
private theorem box27719_9_gram57_run0_eq : (box27719_9_gram53_right.bind (run row27719Orientation.signs 2 0xb0655061)) = box27719_9_gram57_run0 := by decide +kernel

private theorem box27719_9_gram57_run : box27719_9_gram53_right.bind (run row27719Orientation.signs 2 0xb0655061) = box27719_9_gram57_run0 :=
  box27719_9_gram57_run0_eq

private def box27719_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram57_run0 0 0 1 6 (140016987361936) false).map Grid.toRows)
private def box27719_9_gram57_left : Option (Grid 12) := box27719_9_gram57_leftRows.map Grid.ofRows
private theorem box27719_9_gram57_left_eq : splitChild? row27719Orientation.signs box27719_9_gram57_run0 0 0 1 6 (140016987361936) false = box27719_9_gram57_left := by decide +kernel

private def box27719_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram57_run0 0 0 1 6 (140016987361936) true).map Grid.toRows)
private def box27719_9_gram57_right : Option (Grid 12) := box27719_9_gram57_rightRows.map Grid.ofRows
private theorem box27719_9_gram57_right_eq : splitChild? row27719Orientation.signs box27719_9_gram57_run0 0 0 1 6 (140016987361936) true = box27719_9_gram57_right := by decide +kernel

private def box27719_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram57_left.bind (run row27719Orientation.signs 32 0xb420b21042a7a48621b4b094406284b164b142b1b241b42142a7a486a26384b164b1b49084b9a38686b1b261b0616451b4905490b4103210b165b061506121606310))).map Grid.toRows)
private def box27719_9_gram58_run0 : Option (Grid 12) := box27719_9_gram58_run0Rows.map Grid.ofRows
private theorem box27719_9_gram58_run0_eq : (box27719_9_gram57_left.bind (run row27719Orientation.signs 32 0xb420b21042a7a48621b4b094406284b164b142b1b241b42142a7a486a26384b164b1b49084b9a38686b1b261b0616451b4905490b4103210b165b061506121606310)) = box27719_9_gram58_run0 := by decide +kernel

private def box27719_9_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram58_run0.bind (run row27719Orientation.signs 1 0xb420))).map Grid.toRows)
private def box27719_9_gram58_run32 : Option (Grid 12) := box27719_9_gram58_run32Rows.map Grid.ofRows
private theorem box27719_9_gram58_run32_eq : (box27719_9_gram58_run0.bind (run row27719Orientation.signs 1 0xb420)) = box27719_9_gram58_run32 := by decide +kernel

private theorem box27719_9_gram58_run : box27719_9_gram57_left.bind (run row27719Orientation.signs 33 0xb420b21042a7a48621b4b094406284b164b142b1b241b42142a7a486a26384b164b1b49084b9a38686b1b261b0616451b4905490b4103210b165b061506121606310) = box27719_9_gram58_run32 :=
  run_from_eq row27719Orientation.signs 32 1 0xb420b21042a7a48621b4b094406284b164b142b1b241b42142a7a486a26384b164b1b49084b9a38686b1b261b0616451b4905490b4103210b165b061506121606310 box27719_9_gram58_run0_eq (box27719_9_gram58_run32_eq)

def box27719_9_gram58 : Tree 12 := .close 33 0xb420b21042a7a48621b4b094406284b164b142b1b241b42142a7a486a26384b164b1b49084b9a38686b1b261b0616451b4905490b4103210b165b061506121606310
private theorem box27719_9_gram58_checked : box27719_9_gram58.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram57_left = true :=
  Tree.checkToFrom_close_eq box27719_9_gram58_run (by decide +kernel)

private def box27719_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram57_right.bind (run row27719Orientation.signs 28 0x604264b142b1b241b421b24042a7a486a26384b164b142b1b49084b9a386b261b0616451b49054903250b410b1655261b061506121606310))).map Grid.toRows)
private def box27719_9_gram59_run0 : Option (Grid 12) := box27719_9_gram59_run0Rows.map Grid.ofRows
private theorem box27719_9_gram59_run0_eq : (box27719_9_gram57_right.bind (run row27719Orientation.signs 28 0x604264b142b1b241b421b24042a7a486a26384b164b142b1b49084b9a386b261b0616451b49054903250b410b1655261b061506121606310)) = box27719_9_gram59_run0 := by decide +kernel

private theorem box27719_9_gram59_run : box27719_9_gram57_right.bind (run row27719Orientation.signs 28 0x604264b142b1b241b421b24042a7a486a26384b164b142b1b49084b9a386b261b0616451b49054903250b410b1655261b061506121606310) = box27719_9_gram59_run0 :=
  box27719_9_gram59_run0_eq

def box27719_9_gram59 : Tree 12 := .close 28 0x604264b142b1b241b421b24042a7a486a26384b164b142b1b49084b9a386b261b0616451b49054903250b410b1655261b061506121606310
private theorem box27719_9_gram59_checked : box27719_9_gram59.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram57_right = true :=
  Tree.checkToFrom_close_eq box27719_9_gram59_run (by decide +kernel)

def box27719_9_gram57 : Tree 12 := .split 2 0xb0655061 1 6 (140016987361936) box27719_9_gram58 box27719_9_gram59
private theorem box27719_9_gram57_checked : box27719_9_gram57.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram53_right = true :=
  Tree.checkToFrom_split_eq box27719_9_gram57_run box27719_9_gram57_left_eq box27719_9_gram57_right_eq box27719_9_gram58_checked box27719_9_gram59_checked

def box27719_9_gram53 : Tree 12 := .split 2 0x54b1b165 0 6 (184461637789600) box27719_9_gram54 box27719_9_gram57
private theorem box27719_9_gram53_checked : box27719_9_gram53.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram52_left = true :=
  Tree.checkToFrom_split_eq box27719_9_gram53_run box27719_9_gram53_left_eq box27719_9_gram53_right_eq box27719_9_gram54_checked box27719_9_gram57_checked

private def box27719_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram52_right.bind (run row27719Orientation.signs 6 0x54b1a3b8b365b16550616310))).map Grid.toRows)
private def box27719_9_gram60_run0 : Option (Grid 12) := box27719_9_gram60_run0Rows.map Grid.ofRows
private theorem box27719_9_gram60_run0_eq : (box27719_9_gram52_right.bind (run row27719Orientation.signs 6 0x54b1a3b8b365b16550616310)) = box27719_9_gram60_run0 := by decide +kernel

private theorem box27719_9_gram60_run : box27719_9_gram52_right.bind (run row27719Orientation.signs 6 0x54b1a3b8b365b16550616310) = box27719_9_gram60_run0 :=
  box27719_9_gram60_run0_eq

private def box27719_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram60_run0 0 0 0 6 (184461637789600) false).map Grid.toRows)
private def box27719_9_gram60_left : Option (Grid 12) := box27719_9_gram60_leftRows.map Grid.ofRows
private theorem box27719_9_gram60_left_eq : splitChild? row27719Orientation.signs box27719_9_gram60_run0 0 0 0 6 (184461637789600) false = box27719_9_gram60_left := by decide +kernel

private def box27719_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram60_run0 0 0 0 6 (184461637789600) true).map Grid.toRows)
private def box27719_9_gram60_right : Option (Grid 12) := box27719_9_gram60_rightRows.map Grid.ofRows
private theorem box27719_9_gram60_right_eq : splitChild? row27719Orientation.signs box27719_9_gram60_run0 0 0 0 6 (184461637789600) true = box27719_9_gram60_right := by decide +kernel

private def box27719_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram60_left.bind (run row27719Orientation.signs 10 0x3250526332505263325052603210b06550616310))).map Grid.toRows)
private def box27719_9_gram61_run0 : Option (Grid 12) := box27719_9_gram61_run0Rows.map Grid.ofRows
private theorem box27719_9_gram61_run0_eq : (box27719_9_gram60_left.bind (run row27719Orientation.signs 10 0x3250526332505263325052603210b06550616310)) = box27719_9_gram61_run0 := by decide +kernel

private theorem box27719_9_gram61_run : box27719_9_gram60_left.bind (run row27719Orientation.signs 10 0x3250526332505263325052603210b06550616310) = box27719_9_gram61_run0 :=
  box27719_9_gram61_run0_eq

private def box27719_9_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram61_run0 0 0 1 6 (184993823925872) false).map Grid.toRows)
private def box27719_9_gram61_left : Option (Grid 12) := box27719_9_gram61_leftRows.map Grid.ofRows
private theorem box27719_9_gram61_left_eq : splitChild? row27719Orientation.signs box27719_9_gram61_run0 0 0 1 6 (184993823925872) false = box27719_9_gram61_left := by decide +kernel

private def box27719_9_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram61_run0 0 0 1 6 (184993823925872) true).map Grid.toRows)
private def box27719_9_gram61_right : Option (Grid 12) := box27719_9_gram61_rightRows.map Grid.ofRows
private theorem box27719_9_gram61_right_eq : splitChild? row27719Orientation.signs box27719_9_gram61_run0 0 0 1 6 (184993823925872) true = box27719_9_gram61_right := by decide +kernel

private def box27719_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram61_left.bind (run row27719Orientation.signs 19 0x642042a7a4634062642042a7a463a26364b16451b49054903250a386b1655263b06150616310))).map Grid.toRows)
private def box27719_9_gram62_run0 : Option (Grid 12) := box27719_9_gram62_run0Rows.map Grid.ofRows
private theorem box27719_9_gram62_run0_eq : (box27719_9_gram61_left.bind (run row27719Orientation.signs 19 0x642042a7a4634062642042a7a463a26364b16451b49054903250a386b1655263b06150616310)) = box27719_9_gram62_run0 := by decide +kernel

private theorem box27719_9_gram62_run : box27719_9_gram61_left.bind (run row27719Orientation.signs 19 0x642042a7a4634062642042a7a463a26364b16451b49054903250a386b1655263b06150616310) = box27719_9_gram62_run0 :=
  box27719_9_gram62_run0_eq

def box27719_9_gram62 : Tree 12 := .close 19 0x642042a7a4634062642042a7a463a26364b16451b49054903250a386b1655263b06150616310
private theorem box27719_9_gram62_checked : box27719_9_gram62.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram61_left = true :=
  Tree.checkToFrom_close_eq box27719_9_gram62_run (by decide +kernel)

private def box27719_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram61_right.bind (run row27719Orientation.signs 32 0x642042a7a4868463a25340624352604264514251534121306420542042a7a4868463526364515341642042a7a463a26354b140b16451b490642042a7a4634352b04254323250642042a7b265a463a26352636451b25142315321b490435032502130642042a721658493a463a263526398b184b154b1b0616451b041549043503250a386b165526350616310))).map Grid.toRows)
private def box27719_9_gram63_run0 : Option (Grid 12) := box27719_9_gram63_run0Rows.map Grid.ofRows
private theorem box27719_9_gram63_run0_eq : (box27719_9_gram61_right.bind (run row27719Orientation.signs 32 0x642042a7a4868463a25340624352604264514251534121306420542042a7a4868463526364515341642042a7a463a26354b140b16451b490642042a7a4634352b04254323250642042a7b265a463a26352636451b25142315321b490435032502130642042a721658493a463a263526398b184b154b1b0616451b041549043503250a386b165526350616310)) = box27719_9_gram63_run0 := by decide +kernel

private def box27719_9_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram63_run0.bind (run row27719Orientation.signs 32 0x642042a7a4868463a25340624352604264514251534121306420542042a7a4868463526364515341642042a7a463a26354b140b16451b490642042a7a4634352b04254323250642042a7b265))).map Grid.toRows)
private def box27719_9_gram63_run32 : Option (Grid 12) := box27719_9_gram63_run32Rows.map Grid.ofRows
private theorem box27719_9_gram63_run32_eq : (box27719_9_gram63_run0.bind (run row27719Orientation.signs 32 0x642042a7a4868463a25340624352604264514251534121306420542042a7a4868463526364515341642042a7a463a26354b140b16451b490642042a7a4634352b04254323250642042a7b265)) = box27719_9_gram63_run32 := by decide +kernel

private def box27719_9_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram63_run32.bind (run row27719Orientation.signs 6 0x642042a7a4868463a2534062))).map Grid.toRows)
private def box27719_9_gram63_run64 : Option (Grid 12) := box27719_9_gram63_run64Rows.map Grid.ofRows
private theorem box27719_9_gram63_run64_eq : (box27719_9_gram63_run32.bind (run row27719Orientation.signs 6 0x642042a7a4868463a2534062)) = box27719_9_gram63_run64 := by decide +kernel

private theorem box27719_9_gram63_run : box27719_9_gram61_right.bind (run row27719Orientation.signs 70 0x642042a7a4868463a25340624352604264514251534121306420542042a7a4868463526364515341642042a7a463a26354b140b16451b490642042a7a4634352b04254323250642042a7b265a463a26352636451b25142315321b490435032502130642042a721658493a463a263526398b184b154b1b0616451b041549043503250a386b165526350616310) = box27719_9_gram63_run64 :=
  run_from_eq row27719Orientation.signs 32 38 0x642042a7a4868463a25340624352604264514251534121306420542042a7a4868463526364515341642042a7a463a26354b140b16451b490642042a7a4634352b04254323250642042a7b265a463a26352636451b25142315321b490435032502130642042a721658493a463a263526398b184b154b1b0616451b041549043503250a386b165526350616310 box27719_9_gram63_run0_eq (run_from_eq row27719Orientation.signs 32 6 0x642042a7a4868463a25340624352604264514251534121306420542042a7a4868463526364515341642042a7a463a26354b140b16451b490642042a7a4634352b04254323250642042a7b265 box27719_9_gram63_run32_eq (box27719_9_gram63_run64_eq))

def box27719_9_gram63 : Tree 12 := .close 70 0x642042a7a4868463a25340624352604264514251534121306420542042a7a4868463526364515341642042a7a463a26354b140b16451b490642042a7a4634352b04254323250642042a7b265a463a26352636451b25142315321b490435032502130642042a721658493a463a263526398b184b154b1b0616451b041549043503250a386b165526350616310
private theorem box27719_9_gram63_checked : box27719_9_gram63.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram61_right = true :=
  Tree.checkToFrom_close_eq box27719_9_gram63_run (by decide +kernel)

def box27719_9_gram61 : Tree 12 := .split 10 0x3250526332505263325052603210b06550616310 1 6 (184993823925872) box27719_9_gram62 box27719_9_gram63
private theorem box27719_9_gram61_checked : box27719_9_gram61.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram60_left = true :=
  Tree.checkToFrom_split_eq box27719_9_gram61_run box27719_9_gram61_left_eq box27719_9_gram61_right_eq box27719_9_gram62_checked box27719_9_gram63_checked

private def box27719_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram60_right.bind (run row27719Orientation.signs 8 0xb0655062526352603210506221606310))).map Grid.toRows)
private def box27719_9_gram64_run0 : Option (Grid 12) := box27719_9_gram64_run0Rows.map Grid.ofRows
private theorem box27719_9_gram64_run0_eq : (box27719_9_gram60_right.bind (run row27719Orientation.signs 8 0xb0655062526352603210506221606310)) = box27719_9_gram64_run0 := by decide +kernel

private theorem box27719_9_gram64_run : box27719_9_gram60_right.bind (run row27719Orientation.signs 8 0xb0655062526352603210506221606310) = box27719_9_gram64_run0 :=
  box27719_9_gram64_run0_eq

private def box27719_9_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram64_run0 0 0 1 6 (184993823925872) false).map Grid.toRows)
private def box27719_9_gram64_left : Option (Grid 12) := box27719_9_gram64_leftRows.map Grid.ofRows
private theorem box27719_9_gram64_left_eq : splitChild? row27719Orientation.signs box27719_9_gram64_run0 0 0 1 6 (184993823925872) false = box27719_9_gram64_left := by decide +kernel

private def box27719_9_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram64_run0 0 0 1 6 (184993823925872) true).map Grid.toRows)
private def box27719_9_gram64_right : Option (Grid 12) := box27719_9_gram64_rightRows.map Grid.ofRows
private theorem box27719_9_gram64_right_eq : splitChild? row27719Orientation.signs box27719_9_gram64_run0 0 0 1 6 (184993823925872) true = box27719_9_gram64_right := by decide +kernel

private def box27719_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram64_left.bind (run row27719Orientation.signs 14 0x2165325084b9b490526354b1b0613250b410b1655263b06150616310))).map Grid.toRows)
private def box27719_9_gram65_run0 : Option (Grid 12) := box27719_9_gram65_run0Rows.map Grid.ofRows
private theorem box27719_9_gram65_run0_eq : (box27719_9_gram64_left.bind (run row27719Orientation.signs 14 0x2165325084b9b490526354b1b0613250b410b1655263b06150616310)) = box27719_9_gram65_run0 := by decide +kernel

private theorem box27719_9_gram65_run : box27719_9_gram64_left.bind (run row27719Orientation.signs 14 0x2165325084b9b490526354b1b0613250b410b1655263b06150616310) = box27719_9_gram65_run0 :=
  box27719_9_gram65_run0_eq

private def box27719_9_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram65_run0 0 0 0 6 (195971939998720) false).map Grid.toRows)
private def box27719_9_gram65_left : Option (Grid 12) := box27719_9_gram65_leftRows.map Grid.ofRows
private theorem box27719_9_gram65_left_eq : splitChild? row27719Orientation.signs box27719_9_gram65_run0 0 0 0 6 (195971939998720) false = box27719_9_gram65_left := by decide +kernel

private def box27719_9_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram65_run0 0 0 0 6 (195971939998720) true).map Grid.toRows)
private def box27719_9_gram65_right : Option (Grid 12) := box27719_9_gram65_rightRows.map Grid.ofRows
private theorem box27719_9_gram65_right_eq : splitChild? row27719Orientation.signs box27719_9_gram65_run0 0 0 0 6 (195971939998720) true = box27719_9_gram65_right := by decide +kernel

private def box27719_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram65_left.bind (run row27719Orientation.signs 21 0x42a7a463a263a65364b1645142315321b49054904350325043b9a386b3659053b0615061532121606310))).map Grid.toRows)
private def box27719_9_gram66_run0 : Option (Grid 12) := box27719_9_gram66_run0Rows.map Grid.ofRows
private theorem box27719_9_gram66_run0_eq : (box27719_9_gram65_left.bind (run row27719Orientation.signs 21 0x42a7a463a263a65364b1645142315321b49054904350325043b9a386b3659053b0615061532121606310)) = box27719_9_gram66_run0 := by decide +kernel

private theorem box27719_9_gram66_run : box27719_9_gram65_left.bind (run row27719Orientation.signs 21 0x42a7a463a263a65364b1645142315321b49054904350325043b9a386b3659053b0615061532121606310) = box27719_9_gram66_run0 :=
  box27719_9_gram66_run0_eq

def box27719_9_gram66 : Tree 12 := .close 21 0x42a7a463a263a65364b1645142315321b49054904350325043b9a386b3659053b0615061532121606310
private theorem box27719_9_gram66_checked : box27719_9_gram66.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram65_left = true :=
  Tree.checkToFrom_close_eq box27719_9_gram66_run (by decide +kernel)

private def box27719_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram65_right.bind (run row27719Orientation.signs 21 0x642042a7a486a263a65384b164b164515321b49054903250a3862165b065526390535062532121606310))).map Grid.toRows)
private def box27719_9_gram67_run0 : Option (Grid 12) := box27719_9_gram67_run0Rows.map Grid.ofRows
private theorem box27719_9_gram67_run0_eq : (box27719_9_gram65_right.bind (run row27719Orientation.signs 21 0x642042a7a486a263a65384b164b164515321b49054903250a3862165b065526390535062532121606310)) = box27719_9_gram67_run0 := by decide +kernel

private theorem box27719_9_gram67_run : box27719_9_gram65_right.bind (run row27719Orientation.signs 21 0x642042a7a486a263a65384b164b164515321b49054903250a3862165b065526390535062532121606310) = box27719_9_gram67_run0 :=
  box27719_9_gram67_run0_eq

def box27719_9_gram67 : Tree 12 := .close 21 0x642042a7a486a263a65384b164b164515321b49054903250a3862165b065526390535062532121606310
private theorem box27719_9_gram67_checked : box27719_9_gram67.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram65_right = true :=
  Tree.checkToFrom_close_eq box27719_9_gram67_run (by decide +kernel)

def box27719_9_gram65 : Tree 12 := .split 14 0x2165325084b9b490526354b1b0613250b410b1655263b06150616310 0 6 (195971939998720) box27719_9_gram66 box27719_9_gram67
private theorem box27719_9_gram65_checked : box27719_9_gram65.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram64_left = true :=
  Tree.checkToFrom_split_eq box27719_9_gram65_run box27719_9_gram65_left_eq box27719_9_gram65_right_eq box27719_9_gram66_checked box27719_9_gram67_checked

private def box27719_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram64_right.bind (run row27719Orientation.signs 15 0x2165b0655263506232102165526354b1b4103210b1652165b06550616310))).map Grid.toRows)
private def box27719_9_gram68_run0 : Option (Grid 12) := box27719_9_gram68_run0Rows.map Grid.ofRows
private theorem box27719_9_gram68_run0_eq : (box27719_9_gram64_right.bind (run row27719Orientation.signs 15 0x2165b0655263506232102165526354b1b4103210b1652165b06550616310)) = box27719_9_gram68_run0 := by decide +kernel

private theorem box27719_9_gram68_run : box27719_9_gram64_right.bind (run row27719Orientation.signs 15 0x2165b0655263506232102165526354b1b4103210b1652165b06550616310) = box27719_9_gram68_run0 :=
  box27719_9_gram68_run0_eq

private def box27719_9_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram68_run0 0 0 0 6 (195971939998720) false).map Grid.toRows)
private def box27719_9_gram68_left : Option (Grid 12) := box27719_9_gram68_leftRows.map Grid.ofRows
private theorem box27719_9_gram68_left_eq : splitChild? row27719Orientation.signs box27719_9_gram68_run0 0 0 0 6 (195971939998720) false = box27719_9_gram68_left := by decide +kernel

private def box27719_9_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram68_run0 0 0 0 6 (195971939998720) true).map Grid.toRows)
private def box27719_9_gram68_right : Option (Grid 12) := box27719_9_gram68_rightRows.map Grid.ofRows
private theorem box27719_9_gram68_right_eq : splitChild? row27719Orientation.signs box27719_9_gram68_run0 0 0 0 6 (195971939998720) true = box27719_9_gram68_right := by decide +kernel

private def box27719_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram68_left.bind (run row27719Orientation.signs 25 0x60426451542042a7a486a25384b164515321b4905490321084b9a3862165b0655263905350625061b0515321b49021606310))).map Grid.toRows)
private def box27719_9_gram69_run0 : Option (Grid 12) := box27719_9_gram69_run0Rows.map Grid.ofRows
private theorem box27719_9_gram69_run0_eq : (box27719_9_gram68_left.bind (run row27719Orientation.signs 25 0x60426451542042a7a486a25384b164515321b4905490321084b9a3862165b0655263905350625061b0515321b49021606310)) = box27719_9_gram69_run0 := by decide +kernel

private theorem box27719_9_gram69_run : box27719_9_gram68_left.bind (run row27719Orientation.signs 25 0x60426451542042a7a486a25384b164515321b4905490321084b9a3862165b0655263905350625061b0515321b49021606310) = box27719_9_gram69_run0 :=
  box27719_9_gram69_run0_eq

def box27719_9_gram69 : Tree 12 := .close 25 0x60426451542042a7a486a25384b164515321b4905490321084b9a3862165b0655263905350625061b0515321b49021606310
private theorem box27719_9_gram69_checked : box27719_9_gram69.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram68_left = true :=
  Tree.checkToFrom_close_eq box27719_9_gram69_run (by decide +kernel)

private def box27719_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram68_right.bind (run row27719Orientation.signs 28 0xb24142b0b240b420b21042a7a486b2655263a25384b164514251b051b4905490321084b9a3862165b0655263905350625321b49021606310))).map Grid.toRows)
private def box27719_9_gram70_run0 : Option (Grid 12) := box27719_9_gram70_run0Rows.map Grid.ofRows
private theorem box27719_9_gram70_run0_eq : (box27719_9_gram68_right.bind (run row27719Orientation.signs 28 0xb24142b0b240b420b21042a7a486b2655263a25384b164514251b051b4905490321084b9a3862165b0655263905350625321b49021606310)) = box27719_9_gram70_run0 := by decide +kernel

private theorem box27719_9_gram70_run : box27719_9_gram68_right.bind (run row27719Orientation.signs 28 0xb24142b0b240b420b21042a7a486b2655263a25384b164514251b051b4905490321084b9a3862165b0655263905350625321b49021606310) = box27719_9_gram70_run0 :=
  box27719_9_gram70_run0_eq

def box27719_9_gram70 : Tree 12 := .close 28 0xb24142b0b240b420b21042a7a486b2655263a25384b164514251b051b4905490321084b9a3862165b0655263905350625321b49021606310
private theorem box27719_9_gram70_checked : box27719_9_gram70.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram68_right = true :=
  Tree.checkToFrom_close_eq box27719_9_gram70_run (by decide +kernel)

def box27719_9_gram68 : Tree 12 := .split 15 0x2165b0655263506232102165526354b1b4103210b1652165b06550616310 0 6 (195971939998720) box27719_9_gram69 box27719_9_gram70
private theorem box27719_9_gram68_checked : box27719_9_gram68.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram64_right = true :=
  Tree.checkToFrom_split_eq box27719_9_gram68_run box27719_9_gram68_left_eq box27719_9_gram68_right_eq box27719_9_gram69_checked box27719_9_gram70_checked

def box27719_9_gram64 : Tree 12 := .split 8 0xb0655062526352603210506221606310 1 6 (184993823925872) box27719_9_gram65 box27719_9_gram68
private theorem box27719_9_gram64_checked : box27719_9_gram64.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram60_right = true :=
  Tree.checkToFrom_split_eq box27719_9_gram64_run box27719_9_gram64_left_eq box27719_9_gram64_right_eq box27719_9_gram65_checked box27719_9_gram68_checked

def box27719_9_gram60 : Tree 12 := .split 6 0x54b1a3b8b365b16550616310 0 6 (184461637789600) box27719_9_gram61 box27719_9_gram64
private theorem box27719_9_gram60_checked : box27719_9_gram60.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram52_right = true :=
  Tree.checkToFrom_split_eq box27719_9_gram60_run box27719_9_gram60_left_eq box27719_9_gram60_right_eq box27719_9_gram61_checked box27719_9_gram64_checked

def box27719_9_gram52 : Tree 12 := .split 0 0x0 1 6 (162505405643904) box27719_9_gram53 box27719_9_gram60
private theorem box27719_9_gram52_checked : box27719_9_gram52.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram38_right = true :=
  Tree.checkToFrom_split_eq box27719_9_gram52_run box27719_9_gram52_left_eq box27719_9_gram52_right_eq box27719_9_gram53_checked box27719_9_gram60_checked

def box27719_9_gram38 : Tree 12 := .split 0 0x0 0 6 (161441033371359) box27719_9_gram39 box27719_9_gram52
theorem box27719_9_gram38_checked : box27719_9_gram38.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box27719_9_gram38_run box27719_9_gram38_left_eq box27719_9_gram38_right_eq box27719_9_gram39_checked box27719_9_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
