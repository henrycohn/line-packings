module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5674 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5674_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5674Pattern row5674Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box5674_15_start : Option (Grid 12) := box5674_15_startRows.map Grid.ofRows
theorem box5674_15_start_eq : (some (angleStart row5674Pattern row5674Cuts (209329421742506, 209698857649439))) = box5674_15_start := by decide +kernel

def box5674_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_start.bind (run row5674Orientation.signs 7 0x21303210b1636592326121303210))).map Grid.toRows)
def box5674_15_gram0_run0 : Option (Grid 12) := box5674_15_gram0_run0Rows.map Grid.ofRows
theorem box5674_15_gram0_run0_eq : (box5674_15_start.bind (run row5674Orientation.signs 7 0x21303210b1636592326121303210)) = box5674_15_gram0_run0 := by decide +kernel

theorem box5674_15_gram0_run : box5674_15_start.bind (run row5674Orientation.signs 7 0x21303210b1636592326121303210) = box5674_15_gram0_run0 :=
  box5674_15_gram0_run0_eq

def box5674_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram0_run0 0 0 7 9 (-119787614801521) false).map Grid.toRows)
def box5674_15_gram0_left : Option (Grid 12) := box5674_15_gram0_leftRows.map Grid.ofRows
theorem box5674_15_gram0_left_eq : splitChild? row5674Orientation.signs box5674_15_gram0_run0 0 0 7 9 (-119787614801521) false = box5674_15_gram0_left := by decide +kernel

def box5674_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram0_run0 0 0 7 9 (-119787614801521) true).map Grid.toRows)
def box5674_15_gram0_right : Option (Grid 12) := box5674_15_gram0_rightRows.map Grid.ofRows
theorem box5674_15_gram0_right_eq : splitChild? row5674Orientation.signs box5674_15_gram0_run0 0 0 7 9 (-119787614801521) true = box5674_15_gram0_right := by decide +kernel

def box5674_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram0_left.bind (run row5674Orientation.signs 8 0x32102130321091623261213032106032326121303210326121303210326121303210326121303210))).map Grid.toRows)
def box5674_15_gram1_run0 : Option (Grid 12) := box5674_15_gram1_run0Rows.map Grid.ofRows
theorem box5674_15_gram1_run0_eq : (box5674_15_gram0_left.bind (run row5674Orientation.signs 8 0x32102130321091623261213032106032326121303210326121303210326121303210326121303210)) = box5674_15_gram1_run0 := by decide +kernel

def box5674_15_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram1_run0.bind (run row5674Orientation.signs 8 0x321021303210916232612130321060323261213032103261))).map Grid.toRows)
def box5674_15_gram1_run8 : Option (Grid 12) := box5674_15_gram1_run8Rows.map Grid.ofRows
theorem box5674_15_gram1_run8_eq : (box5674_15_gram1_run0.bind (run row5674Orientation.signs 8 0x321021303210916232612130321060323261213032103261)) = box5674_15_gram1_run8 := by decide +kernel

def box5674_15_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram1_run8.bind (run row5674Orientation.signs 4 0x3210213032109162))).map Grid.toRows)
def box5674_15_gram1_run16 : Option (Grid 12) := box5674_15_gram1_run16Rows.map Grid.ofRows
theorem box5674_15_gram1_run16_eq : (box5674_15_gram1_run8.bind (run row5674Orientation.signs 4 0x3210213032109162)) = box5674_15_gram1_run16 := by decide +kernel

theorem box5674_15_gram1_run : box5674_15_gram0_left.bind (run row5674Orientation.signs 20 0x32102130321091623261213032106032326121303210326121303210326121303210326121303210) = box5674_15_gram1_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0x32102130321091623261213032106032326121303210326121303210326121303210326121303210 box5674_15_gram1_run0_eq (run_from_eq row5674Orientation.signs 8 4 0x321021303210916232612130321060323261213032103261 box5674_15_gram1_run8_eq (box5674_15_gram1_run16_eq))

def box5674_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram1_run16 0 0 1 9 (109629557595389) false).map Grid.toRows)
def box5674_15_gram1_left : Option (Grid 12) := box5674_15_gram1_leftRows.map Grid.ofRows
theorem box5674_15_gram1_left_eq : splitChild? row5674Orientation.signs box5674_15_gram1_run16 0 0 1 9 (109629557595389) false = box5674_15_gram1_left := by decide +kernel

def box5674_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram1_run16 0 0 1 9 (109629557595389) true).map Grid.toRows)
def box5674_15_gram1_right : Option (Grid 12) := box5674_15_gram1_rightRows.map Grid.ofRows
theorem box5674_15_gram1_right_eq : splitChild? row5674Orientation.signs box5674_15_gram1_run16 0 0 1 9 (109629557595389) true = box5674_15_gram1_right := by decide +kernel

def box5674_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram0_right.bind (run row5674Orientation.signs 8 0x32109162723021303261213032103261213032106032326121303210326121303210))).map Grid.toRows)
def box5674_15_gram38_run0 : Option (Grid 12) := box5674_15_gram38_run0Rows.map Grid.ofRows
theorem box5674_15_gram38_run0_eq : (box5674_15_gram0_right.bind (run row5674Orientation.signs 8 0x32109162723021303261213032103261213032106032326121303210326121303210)) = box5674_15_gram38_run0 := by decide +kernel

def box5674_15_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram38_run0.bind (run row5674Orientation.signs 8 0x321091627230213032612130321032612130))).map Grid.toRows)
def box5674_15_gram38_run8 : Option (Grid 12) := box5674_15_gram38_run8Rows.map Grid.ofRows
theorem box5674_15_gram38_run8_eq : (box5674_15_gram38_run0.bind (run row5674Orientation.signs 8 0x321091627230213032612130321032612130)) = box5674_15_gram38_run8 := by decide +kernel

def box5674_15_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram38_run8.bind (run row5674Orientation.signs 1 0x3210))).map Grid.toRows)
def box5674_15_gram38_run16 : Option (Grid 12) := box5674_15_gram38_run16Rows.map Grid.ofRows
theorem box5674_15_gram38_run16_eq : (box5674_15_gram38_run8.bind (run row5674Orientation.signs 1 0x3210)) = box5674_15_gram38_run16 := by decide +kernel

theorem box5674_15_gram38_run : box5674_15_gram0_right.bind (run row5674Orientation.signs 17 0x32109162723021303261213032103261213032106032326121303210326121303210) = box5674_15_gram38_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0x32109162723021303261213032103261213032106032326121303210326121303210 box5674_15_gram38_run0_eq (run_from_eq row5674Orientation.signs 8 1 0x321091627230213032612130321032612130 box5674_15_gram38_run8_eq (box5674_15_gram38_run16_eq))

def box5674_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram38_run16 0 0 1 9 (109629557595389) false).map Grid.toRows)
def box5674_15_gram38_left : Option (Grid 12) := box5674_15_gram38_leftRows.map Grid.ofRows
theorem box5674_15_gram38_left_eq : splitChild? row5674Orientation.signs box5674_15_gram38_run16 0 0 1 9 (109629557595389) false = box5674_15_gram38_left := by decide +kernel

def box5674_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram38_run16 0 0 1 9 (109629557595389) true).map Grid.toRows)
def box5674_15_gram38_right : Option (Grid 12) := box5674_15_gram38_rightRows.map Grid.ofRows
theorem box5674_15_gram38_right_eq : splitChild? row5674Orientation.signs box5674_15_gram38_run16 0 0 1 9 (109629557595389) true = box5674_15_gram38_right := by decide +kernel

theorem box5674_15_gram39_run : box5674_15_gram38_left.bind (run row5674Orientation.signs 0 0x0) = box5674_15_gram38_left :=
  run_from_zero row5674Orientation.signs 0 box5674_15_gram38_left

def box5674_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram38_left 0 0 3 9 (-130443187753286) false).map Grid.toRows)
def box5674_15_gram39_left : Option (Grid 12) := box5674_15_gram39_leftRows.map Grid.ofRows
theorem box5674_15_gram39_left_eq : splitChild? row5674Orientation.signs box5674_15_gram38_left 0 0 3 9 (-130443187753286) false = box5674_15_gram39_left := by decide +kernel

def box5674_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram38_left 0 0 3 9 (-130443187753286) true).map Grid.toRows)
def box5674_15_gram39_right : Option (Grid 12) := box5674_15_gram39_rightRows.map Grid.ofRows
theorem box5674_15_gram39_right_eq : splitChild? row5674Orientation.signs box5674_15_gram38_left 0 0 3 9 (-130443187753286) true = box5674_15_gram39_right := by decide +kernel

theorem box5674_15_gram40_run : box5674_15_gram39_left.bind (run row5674Orientation.signs 0 0x0) = box5674_15_gram39_left :=
  run_from_zero row5674Orientation.signs 0 box5674_15_gram39_left

def box5674_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram39_left 0 0 7 9 (-74831993377562) false).map Grid.toRows)
def box5674_15_gram40_left : Option (Grid 12) := box5674_15_gram40_leftRows.map Grid.ofRows
theorem box5674_15_gram40_left_eq : splitChild? row5674Orientation.signs box5674_15_gram39_left 0 0 7 9 (-74831993377562) false = box5674_15_gram40_left := by decide +kernel

def box5674_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram39_left 0 0 7 9 (-74831993377562) true).map Grid.toRows)
def box5674_15_gram40_right : Option (Grid 12) := box5674_15_gram40_rightRows.map Grid.ofRows
theorem box5674_15_gram40_right_eq : splitChild? row5674Orientation.signs box5674_15_gram39_left 0 0 7 9 (-74831993377562) true = box5674_15_gram40_right := by decide +kernel

theorem box5674_15_gram41_run : box5674_15_gram40_left.bind (run row5674Orientation.signs 0 0x0) = box5674_15_gram40_left :=
  run_from_zero row5674Orientation.signs 0 box5674_15_gram40_left

def box5674_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram40_left 0 0 3 9 (-170071022701363) false).map Grid.toRows)
def box5674_15_gram41_left : Option (Grid 12) := box5674_15_gram41_leftRows.map Grid.ofRows
theorem box5674_15_gram41_left_eq : splitChild? row5674Orientation.signs box5674_15_gram40_left 0 0 3 9 (-170071022701363) false = box5674_15_gram41_left := by decide +kernel

def box5674_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram40_left 0 0 3 9 (-170071022701363) true).map Grid.toRows)
def box5674_15_gram41_right : Option (Grid 12) := box5674_15_gram41_rightRows.map Grid.ofRows
theorem box5674_15_gram41_right_eq : splitChild? row5674Orientation.signs box5674_15_gram40_left 0 0 3 9 (-170071022701363) true = box5674_15_gram41_right := by decide +kernel

def box5674_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram41_right.bind (run row5674Orientation.signs 3 0x716376939063))).map Grid.toRows)
def box5674_15_gram43_run0 : Option (Grid 12) := box5674_15_gram43_run0Rows.map Grid.ofRows
theorem box5674_15_gram43_run0_eq : (box5674_15_gram41_right.bind (run row5674Orientation.signs 3 0x716376939063)) = box5674_15_gram43_run0 := by decide +kernel

theorem box5674_15_gram43_run : box5674_15_gram41_right.bind (run row5674Orientation.signs 3 0x716376939063) = box5674_15_gram43_run0 :=
  box5674_15_gram43_run0_eq

def box5674_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram43_run0 0 0 1 9 (61360076819693) false).map Grid.toRows)
def box5674_15_gram43_left : Option (Grid 12) := box5674_15_gram43_leftRows.map Grid.ofRows
theorem box5674_15_gram43_left_eq : splitChild? row5674Orientation.signs box5674_15_gram43_run0 0 0 1 9 (61360076819693) false = box5674_15_gram43_left := by decide +kernel

def box5674_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram43_run0 0 0 1 9 (61360076819693) true).map Grid.toRows)
def box5674_15_gram43_right : Option (Grid 12) := box5674_15_gram43_rightRows.map Grid.ofRows
theorem box5674_15_gram43_right_eq : splitChild? row5674Orientation.signs box5674_15_gram43_run0 0 0 1 9 (61360076819693) true = box5674_15_gram43_right := by decide +kernel

def box5674_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram43_left.bind (run row5674Orientation.signs 4 0x8041403180434391))).map Grid.toRows)
def box5674_15_gram44_run0 : Option (Grid 12) := box5674_15_gram44_run0Rows.map Grid.ofRows
theorem box5674_15_gram44_run0_eq : (box5674_15_gram43_left.bind (run row5674Orientation.signs 4 0x8041403180434391)) = box5674_15_gram44_run0 := by decide +kernel

theorem box5674_15_gram44_run : box5674_15_gram43_left.bind (run row5674Orientation.signs 4 0x8041403180434391) = box5674_15_gram44_run0 :=
  box5674_15_gram44_run0_eq

def box5674_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram44_run0 0 0 7 9 (-97309804089542) false).map Grid.toRows)
def box5674_15_gram44_left : Option (Grid 12) := box5674_15_gram44_leftRows.map Grid.ofRows
theorem box5674_15_gram44_left_eq : splitChild? row5674Orientation.signs box5674_15_gram44_run0 0 0 7 9 (-97309804089542) false = box5674_15_gram44_left := by decide +kernel

def box5674_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram44_run0 0 0 7 9 (-97309804089542) true).map Grid.toRows)
def box5674_15_gram44_right : Option (Grid 12) := box5674_15_gram44_rightRows.map Grid.ofRows
theorem box5674_15_gram44_right_eq : splitChild? row5674Orientation.signs box5674_15_gram44_run0 0 0 7 9 (-97309804089542) true = box5674_15_gram44_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
