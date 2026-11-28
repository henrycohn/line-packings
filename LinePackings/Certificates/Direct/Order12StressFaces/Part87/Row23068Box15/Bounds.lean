module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23068 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23068_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23068Pattern row23068Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box23068_15_start : Option (Grid 12) := box23068_15_startRows.map Grid.ofRows
theorem box23068_15_start_eq : (some (angleStart row23068Pattern row23068Cuts (209329421742506, 209698857649439))) = box23068_15_start := by decide +kernel

def box23068_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_start.bind (run row23068Orientation.signs 6 0xa2738273ba81a581b4814390))).map Grid.toRows)
def box23068_15_gram0_run0 : Option (Grid 12) := box23068_15_gram0_run0Rows.map Grid.ofRows
theorem box23068_15_gram0_run0_eq : (box23068_15_start.bind (run row23068Orientation.signs 6 0xa2738273ba81a581b4814390)) = box23068_15_gram0_run0 := by decide +kernel

theorem box23068_15_gram0_run : box23068_15_start.bind (run row23068Orientation.signs 6 0xa2738273ba81a581b4814390) = box23068_15_gram0_run0 :=
  box23068_15_gram0_run0_eq

def box23068_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram0_run0 0 0 1 11 (84736158885912) false).map Grid.toRows)
def box23068_15_gram0_left : Option (Grid 12) := box23068_15_gram0_leftRows.map Grid.ofRows
theorem box23068_15_gram0_left_eq : splitChild? row23068Orientation.signs box23068_15_gram0_run0 0 0 1 11 (84736158885912) false = box23068_15_gram0_left := by decide +kernel

def box23068_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram0_run0 0 0 1 11 (84736158885912) true).map Grid.toRows)
def box23068_15_gram0_right : Option (Grid 12) := box23068_15_gram0_rightRows.map Grid.ofRows
theorem box23068_15_gram0_right_eq : splitChild? row23068Orientation.signs box23068_15_gram0_run0 0 0 1 11 (84736158885912) true = box23068_15_gram0_right := by decide +kernel

def box23068_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram0_left.bind (run row23068Orientation.signs 14 0x50212130712032102153703221303210215321303210215321303210))).map Grid.toRows)
def box23068_15_gram1_run0 : Option (Grid 12) := box23068_15_gram1_run0Rows.map Grid.ofRows
theorem box23068_15_gram1_run0_eq : (box23068_15_gram0_left.bind (run row23068Orientation.signs 14 0x50212130712032102153703221303210215321303210215321303210)) = box23068_15_gram1_run0 := by decide +kernel

theorem box23068_15_gram1_run : box23068_15_gram0_left.bind (run row23068Orientation.signs 14 0x50212130712032102153703221303210215321303210215321303210) = box23068_15_gram1_run0 :=
  box23068_15_gram1_run0_eq

def box23068_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram1_run0 0 0 0 5 (166723579363958) false).map Grid.toRows)
def box23068_15_gram1_left : Option (Grid 12) := box23068_15_gram1_leftRows.map Grid.ofRows
theorem box23068_15_gram1_left_eq : splitChild? row23068Orientation.signs box23068_15_gram1_run0 0 0 0 5 (166723579363958) false = box23068_15_gram1_left := by decide +kernel

def box23068_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram1_run0 0 0 0 5 (166723579363958) true).map Grid.toRows)
def box23068_15_gram1_right : Option (Grid 12) := box23068_15_gram1_rightRows.map Grid.ofRows
theorem box23068_15_gram1_right_eq : splitChild? row23068Orientation.signs box23068_15_gram1_run0 0 0 0 5 (166723579363958) true = box23068_15_gram1_right := by decide +kernel

theorem box23068_15_gram3_run : box23068_15_gram1_right.bind (run row23068Orientation.signs 0 0x0) = box23068_15_gram1_right :=
  run_from_zero row23068Orientation.signs 0 box23068_15_gram1_right

def box23068_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram1_right 0 0 1 11 (57306265419757) false).map Grid.toRows)
def box23068_15_gram3_left : Option (Grid 12) := box23068_15_gram3_leftRows.map Grid.ofRows
theorem box23068_15_gram3_left_eq : splitChild? row23068Orientation.signs box23068_15_gram1_right 0 0 1 11 (57306265419757) false = box23068_15_gram3_left := by decide +kernel

def box23068_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram1_right 0 0 1 11 (57306265419757) true).map Grid.toRows)
def box23068_15_gram3_right : Option (Grid 12) := box23068_15_gram3_rightRows.map Grid.ofRows
theorem box23068_15_gram3_right_eq : splitChild? row23068Orientation.signs box23068_15_gram1_right 0 0 1 11 (57306265419757) true = box23068_15_gram3_right := by decide +kernel

theorem box23068_15_gram4_run : box23068_15_gram3_left.bind (run row23068Orientation.signs 0 0x0) = box23068_15_gram3_left :=
  run_from_zero row23068Orientation.signs 0 box23068_15_gram3_left

def box23068_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram3_left 0 0 0 5 (188211218506698) false).map Grid.toRows)
def box23068_15_gram4_left : Option (Grid 12) := box23068_15_gram4_leftRows.map Grid.ofRows
theorem box23068_15_gram4_left_eq : splitChild? row23068Orientation.signs box23068_15_gram3_left 0 0 0 5 (188211218506698) false = box23068_15_gram4_left := by decide +kernel

def box23068_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram3_left 0 0 0 5 (188211218506698) true).map Grid.toRows)
def box23068_15_gram4_right : Option (Grid 12) := box23068_15_gram4_rightRows.map Grid.ofRows
theorem box23068_15_gram4_right_eq : splitChild? row23068Orientation.signs box23068_15_gram3_left 0 0 0 5 (188211218506698) true = box23068_15_gram4_right := by decide +kernel

def box23068_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram4_left.bind (run row23068Orientation.signs 32 0x439040517132703254b1b460605240516570213032107094703254b1b460746021303210763270324051213032106352615254b1b9416570b460213032107032b0513250715021505310))).map Grid.toRows)
def box23068_15_gram5_run0 : Option (Grid 12) := box23068_15_gram5_run0Rows.map Grid.ofRows
theorem box23068_15_gram5_run0_eq : (box23068_15_gram4_left.bind (run row23068Orientation.signs 32 0x439040517132703254b1b460605240516570213032107094703254b1b460746021303210763270324051213032106352615254b1b9416570b460213032107032b0513250715021505310)) = box23068_15_gram5_run0 := by decide +kernel

def box23068_15_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram5_run0.bind (run row23068Orientation.signs 5 0x439040517132703254b1))).map Grid.toRows)
def box23068_15_gram5_run32 : Option (Grid 12) := box23068_15_gram5_run32Rows.map Grid.ofRows
theorem box23068_15_gram5_run32_eq : (box23068_15_gram5_run0.bind (run row23068Orientation.signs 5 0x439040517132703254b1)) = box23068_15_gram5_run32 := by decide +kernel

theorem box23068_15_gram5_run : box23068_15_gram4_left.bind (run row23068Orientation.signs 37 0x439040517132703254b1b460605240516570213032107094703254b1b460746021303210763270324051213032106352615254b1b9416570b460213032107032b0513250715021505310) = box23068_15_gram5_run32 :=
  run_from_eq row23068Orientation.signs 32 5 0x439040517132703254b1b460605240516570213032107094703254b1b460746021303210763270324051213032106352615254b1b9416570b460213032107032b0513250715021505310 box23068_15_gram5_run0_eq (box23068_15_gram5_run32_eq)

def box23068_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram5_run32 0 0 1 11 (43591318686679) false).map Grid.toRows)
def box23068_15_gram5_left : Option (Grid 12) := box23068_15_gram5_leftRows.map Grid.ofRows
theorem box23068_15_gram5_left_eq : splitChild? row23068Orientation.signs box23068_15_gram5_run32 0 0 1 11 (43591318686679) false = box23068_15_gram5_left := by decide +kernel

def box23068_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram5_run32 0 0 1 11 (43591318686679) true).map Grid.toRows)
def box23068_15_gram5_right : Option (Grid 12) := box23068_15_gram5_rightRows.map Grid.ofRows
theorem box23068_15_gram5_right_eq : splitChild? row23068Orientation.signs box23068_15_gram5_run32 0 0 1 11 (43591318686679) true = box23068_15_gram5_right := by decide +kernel

theorem box23068_15_gram9_run : box23068_15_gram5_right.bind (run row23068Orientation.signs 0 0x0) = box23068_15_gram5_right :=
  run_from_zero row23068Orientation.signs 0 box23068_15_gram5_right

def box23068_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram5_right 0 0 0 5 (177467398935328) false).map Grid.toRows)
def box23068_15_gram9_left : Option (Grid 12) := box23068_15_gram9_leftRows.map Grid.ofRows
theorem box23068_15_gram9_left_eq : splitChild? row23068Orientation.signs box23068_15_gram5_right 0 0 0 5 (177467398935328) false = box23068_15_gram9_left := by decide +kernel

def box23068_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram5_right 0 0 0 5 (177467398935328) true).map Grid.toRows)
def box23068_15_gram9_right : Option (Grid 12) := box23068_15_gram9_rightRows.map Grid.ofRows
theorem box23068_15_gram9_right_eq : splitChild? row23068Orientation.signs box23068_15_gram5_right 0 0 0 5 (177467398935328) true = box23068_15_gram9_right := by decide +kernel

def box23068_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram4_right.bind (run row23068Orientation.signs 3 0xb460b0512150))).map Grid.toRows)
def box23068_15_gram22_run0 : Option (Grid 12) := box23068_15_gram22_run0Rows.map Grid.ofRows
theorem box23068_15_gram22_run0_eq : (box23068_15_gram4_right.bind (run row23068Orientation.signs 3 0xb460b0512150)) = box23068_15_gram22_run0 := by decide +kernel

theorem box23068_15_gram22_run : box23068_15_gram4_right.bind (run row23068Orientation.signs 3 0xb460b0512150) = box23068_15_gram22_run0 :=
  box23068_15_gram22_run0_eq

def box23068_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram22_run0 0 0 1 11 (43591318686679) false).map Grid.toRows)
def box23068_15_gram22_left : Option (Grid 12) := box23068_15_gram22_leftRows.map Grid.ofRows
theorem box23068_15_gram22_left_eq : splitChild? row23068Orientation.signs box23068_15_gram22_run0 0 0 1 11 (43591318686679) false = box23068_15_gram22_left := by decide +kernel

def box23068_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram22_run0 0 0 1 11 (43591318686679) true).map Grid.toRows)
def box23068_15_gram22_right : Option (Grid 12) := box23068_15_gram22_rightRows.map Grid.ofRows
theorem box23068_15_gram22_right_eq : splitChild? row23068Orientation.signs box23068_15_gram22_run0 0 0 1 11 (43591318686679) true = box23068_15_gram22_right := by decide +kernel

def box23068_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram22_right.bind (run row23068Orientation.signs 10 0x763263b954b191b0b960b460b940b31061b5b051))).map Grid.toRows)
def box23068_15_gram26_run0 : Option (Grid 12) := box23068_15_gram26_run0Rows.map Grid.ofRows
theorem box23068_15_gram26_run0_eq : (box23068_15_gram22_right.bind (run row23068Orientation.signs 10 0x763263b954b191b0b960b460b940b31061b5b051)) = box23068_15_gram26_run0 := by decide +kernel

theorem box23068_15_gram26_run : box23068_15_gram22_right.bind (run row23068Orientation.signs 10 0x763263b954b191b0b960b460b940b31061b5b051) = box23068_15_gram26_run0 :=
  box23068_15_gram26_run0_eq

def box23068_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram26_run0 0 0 0 5 (198955038078068) false).map Grid.toRows)
def box23068_15_gram26_left : Option (Grid 12) := box23068_15_gram26_leftRows.map Grid.ofRows
theorem box23068_15_gram26_left_eq : splitChild? row23068Orientation.signs box23068_15_gram26_run0 0 0 0 5 (198955038078068) false = box23068_15_gram26_left := by decide +kernel

def box23068_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram26_run0 0 0 0 5 (198955038078068) true).map Grid.toRows)
def box23068_15_gram26_right : Option (Grid 12) := box23068_15_gram26_rightRows.map Grid.ofRows
theorem box23068_15_gram26_right_eq : splitChild? row23068Orientation.signs box23068_15_gram26_run0 0 0 0 5 (198955038078068) true = box23068_15_gram26_right := by decide +kernel

def box23068_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram3_right.bind (run row23068Orientation.signs 2 0x85b1ba81))).map Grid.toRows)
def box23068_15_gram37_run0 : Option (Grid 12) := box23068_15_gram37_run0Rows.map Grid.ofRows
theorem box23068_15_gram37_run0_eq : (box23068_15_gram3_right.bind (run row23068Orientation.signs 2 0x85b1ba81)) = box23068_15_gram37_run0 := by decide +kernel

theorem box23068_15_gram37_run : box23068_15_gram3_right.bind (run row23068Orientation.signs 2 0x85b1ba81) = box23068_15_gram37_run0 :=
  box23068_15_gram37_run0_eq

def box23068_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram37_run0 0 0 0 5 (188211218506698) false).map Grid.toRows)
def box23068_15_gram37_left : Option (Grid 12) := box23068_15_gram37_leftRows.map Grid.ofRows
theorem box23068_15_gram37_left_eq : splitChild? row23068Orientation.signs box23068_15_gram37_run0 0 0 0 5 (188211218506698) false = box23068_15_gram37_left := by decide +kernel

def box23068_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram37_run0 0 0 0 5 (188211218506698) true).map Grid.toRows)
def box23068_15_gram37_right : Option (Grid 12) := box23068_15_gram37_rightRows.map Grid.ofRows
theorem box23068_15_gram37_right_eq : splitChild? row23068Orientation.signs box23068_15_gram37_run0 0 0 0 5 (188211218506698) true = box23068_15_gram37_right := by decide +kernel

def box23068_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram37_left.bind (run row23068Orientation.signs 1 0x8051))).map Grid.toRows)
def box23068_15_gram38_run0 : Option (Grid 12) := box23068_15_gram38_run0Rows.map Grid.ofRows
theorem box23068_15_gram38_run0_eq : (box23068_15_gram37_left.bind (run row23068Orientation.signs 1 0x8051)) = box23068_15_gram38_run0 := by decide +kernel

theorem box23068_15_gram38_run : box23068_15_gram37_left.bind (run row23068Orientation.signs 1 0x8051) = box23068_15_gram38_run0 :=
  box23068_15_gram38_run0_eq

def box23068_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram38_run0 0 0 1 11 (71021212152834) false).map Grid.toRows)
def box23068_15_gram38_left : Option (Grid 12) := box23068_15_gram38_leftRows.map Grid.ofRows
theorem box23068_15_gram38_left_eq : splitChild? row23068Orientation.signs box23068_15_gram38_run0 0 0 1 11 (71021212152834) false = box23068_15_gram38_left := by decide +kernel

def box23068_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram38_run0 0 0 1 11 (71021212152834) true).map Grid.toRows)
def box23068_15_gram38_right : Option (Grid 12) := box23068_15_gram38_rightRows.map Grid.ofRows
theorem box23068_15_gram38_right_eq : splitChild? row23068Orientation.signs box23068_15_gram38_run0 0 0 1 11 (71021212152834) true = box23068_15_gram38_right := by decide +kernel

def box23068_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram38_left.bind (run row23068Orientation.signs 1 0x61b5))).map Grid.toRows)
def box23068_15_gram39_run0 : Option (Grid 12) := box23068_15_gram39_run0Rows.map Grid.ofRows
theorem box23068_15_gram39_run0_eq : (box23068_15_gram38_left.bind (run row23068Orientation.signs 1 0x61b5)) = box23068_15_gram39_run0 := by decide +kernel

theorem box23068_15_gram39_run : box23068_15_gram38_left.bind (run row23068Orientation.signs 1 0x61b5) = box23068_15_gram39_run0 :=
  box23068_15_gram39_run0_eq

def box23068_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram39_run0 0 0 0 5 (177467398935328) false).map Grid.toRows)
def box23068_15_gram39_left : Option (Grid 12) := box23068_15_gram39_leftRows.map Grid.ofRows
theorem box23068_15_gram39_left_eq : splitChild? row23068Orientation.signs box23068_15_gram39_run0 0 0 0 5 (177467398935328) false = box23068_15_gram39_left := by decide +kernel

def box23068_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram39_run0 0 0 0 5 (177467398935328) true).map Grid.toRows)
def box23068_15_gram39_right : Option (Grid 12) := box23068_15_gram39_rightRows.map Grid.ofRows
theorem box23068_15_gram39_right_eq : splitChild? row23068Orientation.signs box23068_15_gram39_run0 0 0 0 5 (177467398935328) true = box23068_15_gram39_right := by decide +kernel

def box23068_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram38_right.bind (run row23068Orientation.signs 4 0x805185b1b781b051))).map Grid.toRows)
def box23068_15_gram60_run0 : Option (Grid 12) := box23068_15_gram60_run0Rows.map Grid.ofRows
theorem box23068_15_gram60_run0_eq : (box23068_15_gram38_right.bind (run row23068Orientation.signs 4 0x805185b1b781b051)) = box23068_15_gram60_run0 := by decide +kernel

theorem box23068_15_gram60_run : box23068_15_gram38_right.bind (run row23068Orientation.signs 4 0x805185b1b781b051) = box23068_15_gram60_run0 :=
  box23068_15_gram60_run0_eq

def box23068_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram60_run0 0 0 0 5 (177467398935328) false).map Grid.toRows)
def box23068_15_gram60_left : Option (Grid 12) := box23068_15_gram60_leftRows.map Grid.ofRows
theorem box23068_15_gram60_left_eq : splitChild? row23068Orientation.signs box23068_15_gram60_run0 0 0 0 5 (177467398935328) false = box23068_15_gram60_left := by decide +kernel

def box23068_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram60_run0 0 0 0 5 (177467398935328) true).map Grid.toRows)
def box23068_15_gram60_right : Option (Grid 12) := box23068_15_gram60_rightRows.map Grid.ofRows
theorem box23068_15_gram60_right_eq : splitChild? row23068Orientation.signs box23068_15_gram60_run0 0 0 0 5 (177467398935328) true = box23068_15_gram60_right := by decide +kernel

def box23068_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram60_right.bind (run row23068Orientation.signs 3 0x61b5605265b0))).map Grid.toRows)
def box23068_15_gram72_run0 : Option (Grid 12) := box23068_15_gram72_run0Rows.map Grid.ofRows
theorem box23068_15_gram72_run0_eq : (box23068_15_gram60_right.bind (run row23068Orientation.signs 3 0x61b5605265b0)) = box23068_15_gram72_run0 := by decide +kernel

theorem box23068_15_gram72_run : box23068_15_gram60_right.bind (run row23068Orientation.signs 3 0x61b5605265b0) = box23068_15_gram72_run0 :=
  box23068_15_gram72_run0_eq

def box23068_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram72_run0 0 0 1 11 (77878685519373) false).map Grid.toRows)
def box23068_15_gram72_left : Option (Grid 12) := box23068_15_gram72_leftRows.map Grid.ofRows
theorem box23068_15_gram72_left_eq : splitChild? row23068Orientation.signs box23068_15_gram72_run0 0 0 1 11 (77878685519373) false = box23068_15_gram72_left := by decide +kernel

def box23068_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram72_run0 0 0 1 11 (77878685519373) true).map Grid.toRows)
def box23068_15_gram72_right : Option (Grid 12) := box23068_15_gram72_rightRows.map Grid.ofRows
theorem box23068_15_gram72_right_eq : splitChild? row23068Orientation.signs box23068_15_gram72_run0 0 0 1 11 (77878685519373) true = box23068_15_gram72_right := by decide +kernel

def box23068_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram37_right.bind (run row23068Orientation.signs 2 0x61b57150))).map Grid.toRows)
def box23068_15_gram91_run0 : Option (Grid 12) := box23068_15_gram91_run0Rows.map Grid.ofRows
theorem box23068_15_gram91_run0_eq : (box23068_15_gram37_right.bind (run row23068Orientation.signs 2 0x61b57150)) = box23068_15_gram91_run0 := by decide +kernel

theorem box23068_15_gram91_run : box23068_15_gram37_right.bind (run row23068Orientation.signs 2 0x61b57150) = box23068_15_gram91_run0 :=
  box23068_15_gram91_run0_eq

def box23068_15_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram91_run0 0 0 1 11 (71021212152834) false).map Grid.toRows)
def box23068_15_gram91_left : Option (Grid 12) := box23068_15_gram91_leftRows.map Grid.ofRows
theorem box23068_15_gram91_left_eq : splitChild? row23068Orientation.signs box23068_15_gram91_run0 0 0 1 11 (71021212152834) false = box23068_15_gram91_left := by decide +kernel

def box23068_15_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram91_run0 0 0 1 11 (71021212152834) true).map Grid.toRows)
def box23068_15_gram91_right : Option (Grid 12) := box23068_15_gram91_rightRows.map Grid.ofRows
theorem box23068_15_gram91_right_eq : splitChild? row23068Orientation.signs box23068_15_gram91_run0 0 0 1 11 (71021212152834) true = box23068_15_gram91_right := by decide +kernel

theorem box23068_15_gram92_run : box23068_15_gram91_left.bind (run row23068Orientation.signs 0 0x0) = box23068_15_gram91_left :=
  run_from_zero row23068Orientation.signs 0 box23068_15_gram91_left

def box23068_15_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram91_left 0 0 0 5 (198955038078068) false).map Grid.toRows)
def box23068_15_gram92_left : Option (Grid 12) := box23068_15_gram92_leftRows.map Grid.ofRows
theorem box23068_15_gram92_left_eq : splitChild? row23068Orientation.signs box23068_15_gram91_left 0 0 0 5 (198955038078068) false = box23068_15_gram92_left := by decide +kernel

def box23068_15_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram91_left 0 0 0 5 (198955038078068) true).map Grid.toRows)
def box23068_15_gram92_right : Option (Grid 12) := box23068_15_gram92_rightRows.map Grid.ofRows
theorem box23068_15_gram92_right_eq : splitChild? row23068Orientation.signs box23068_15_gram91_left 0 0 0 5 (198955038078068) true = box23068_15_gram92_right := by decide +kernel

def box23068_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram92_left.bind (run row23068Orientation.signs 4 0x54b1b460b0515310))).map Grid.toRows)
def box23068_15_gram93_run0 : Option (Grid 12) := box23068_15_gram93_run0Rows.map Grid.ofRows
theorem box23068_15_gram93_run0_eq : (box23068_15_gram92_left.bind (run row23068Orientation.signs 4 0x54b1b460b0515310)) = box23068_15_gram93_run0 := by decide +kernel

theorem box23068_15_gram93_run : box23068_15_gram92_left.bind (run row23068Orientation.signs 4 0x54b1b460b0515310) = box23068_15_gram93_run0 :=
  box23068_15_gram93_run0_eq

def box23068_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram93_run0 0 0 1 11 (64163738786295) false).map Grid.toRows)
def box23068_15_gram93_left : Option (Grid 12) := box23068_15_gram93_leftRows.map Grid.ofRows
theorem box23068_15_gram93_left_eq : splitChild? row23068Orientation.signs box23068_15_gram93_run0 0 0 1 11 (64163738786295) false = box23068_15_gram93_left := by decide +kernel

def box23068_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram93_run0 0 0 1 11 (64163738786295) true).map Grid.toRows)
def box23068_15_gram93_right : Option (Grid 12) := box23068_15_gram93_rightRows.map Grid.ofRows
theorem box23068_15_gram93_right_eq : splitChild? row23068Orientation.signs box23068_15_gram93_run0 0 0 1 11 (64163738786295) true = box23068_15_gram93_right := by decide +kernel

def box23068_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram91_right.bind (run row23068Orientation.signs 2 0x805185b1))).map Grid.toRows)
def box23068_15_gram111_run0 : Option (Grid 12) := box23068_15_gram111_run0Rows.map Grid.ofRows
theorem box23068_15_gram111_run0_eq : (box23068_15_gram91_right.bind (run row23068Orientation.signs 2 0x805185b1)) = box23068_15_gram111_run0 := by decide +kernel

theorem box23068_15_gram111_run : box23068_15_gram91_right.bind (run row23068Orientation.signs 2 0x805185b1) = box23068_15_gram111_run0 :=
  box23068_15_gram111_run0_eq

def box23068_15_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram111_run0 0 0 0 5 (198955038078068) false).map Grid.toRows)
def box23068_15_gram111_left : Option (Grid 12) := box23068_15_gram111_leftRows.map Grid.ofRows
theorem box23068_15_gram111_left_eq : splitChild? row23068Orientation.signs box23068_15_gram111_run0 0 0 0 5 (198955038078068) false = box23068_15_gram111_left := by decide +kernel

def box23068_15_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram111_run0 0 0 0 5 (198955038078068) true).map Grid.toRows)
def box23068_15_gram111_right : Option (Grid 12) := box23068_15_gram111_rightRows.map Grid.ofRows
theorem box23068_15_gram111_right_eq : splitChild? row23068Orientation.signs box23068_15_gram111_run0 0 0 0 5 (198955038078068) true = box23068_15_gram111_right := by decide +kernel

def box23068_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram111_left.bind (run row23068Orientation.signs 1 0xb781))).map Grid.toRows)
def box23068_15_gram112_run0 : Option (Grid 12) := box23068_15_gram112_run0Rows.map Grid.ofRows
theorem box23068_15_gram112_run0_eq : (box23068_15_gram111_left.bind (run row23068Orientation.signs 1 0xb781)) = box23068_15_gram112_run0 := by decide +kernel

theorem box23068_15_gram112_run : box23068_15_gram111_left.bind (run row23068Orientation.signs 1 0xb781) = box23068_15_gram112_run0 :=
  box23068_15_gram112_run0_eq

def box23068_15_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram112_run0 0 0 1 11 (77878685519373) false).map Grid.toRows)
def box23068_15_gram112_left : Option (Grid 12) := box23068_15_gram112_leftRows.map Grid.ofRows
theorem box23068_15_gram112_left_eq : splitChild? row23068Orientation.signs box23068_15_gram112_run0 0 0 1 11 (77878685519373) false = box23068_15_gram112_left := by decide +kernel

def box23068_15_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram112_run0 0 0 1 11 (77878685519373) true).map Grid.toRows)
def box23068_15_gram112_right : Option (Grid 12) := box23068_15_gram112_rightRows.map Grid.ofRows
theorem box23068_15_gram112_right_eq : splitChild? row23068Orientation.signs box23068_15_gram112_run0 0 0 1 11 (77878685519373) true = box23068_15_gram112_right := by decide +kernel

def box23068_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram112_right.bind (run row23068Orientation.signs 10 0x9541605254b165b043b091b0b960b460b310b051))).map Grid.toRows)
def box23068_15_gram120_run0 : Option (Grid 12) := box23068_15_gram120_run0Rows.map Grid.ofRows
theorem box23068_15_gram120_run0_eq : (box23068_15_gram112_right.bind (run row23068Orientation.signs 10 0x9541605254b165b043b091b0b960b460b310b051)) = box23068_15_gram120_run0 := by decide +kernel

theorem box23068_15_gram120_run : box23068_15_gram112_right.bind (run row23068Orientation.signs 10 0x9541605254b165b043b091b0b960b460b310b051) = box23068_15_gram120_run0 :=
  box23068_15_gram120_run0_eq

def box23068_15_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram120_run0 0 0 0 5 (193583128292383) false).map Grid.toRows)
def box23068_15_gram120_left : Option (Grid 12) := box23068_15_gram120_leftRows.map Grid.ofRows
theorem box23068_15_gram120_left_eq : splitChild? row23068Orientation.signs box23068_15_gram120_run0 0 0 0 5 (193583128292383) false = box23068_15_gram120_left := by decide +kernel

def box23068_15_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram120_run0 0 0 0 5 (193583128292383) true).map Grid.toRows)
def box23068_15_gram120_right : Option (Grid 12) := box23068_15_gram120_rightRows.map Grid.ofRows
theorem box23068_15_gram120_right_eq : splitChild? row23068Orientation.signs box23068_15_gram120_run0 0 0 0 5 (193583128292383) true = box23068_15_gram120_right := by decide +kernel

def box23068_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram111_right.bind (run row23068Orientation.signs 1 0x5310))).map Grid.toRows)
def box23068_15_gram133_run0 : Option (Grid 12) := box23068_15_gram133_run0Rows.map Grid.ofRows
theorem box23068_15_gram133_run0_eq : (box23068_15_gram111_right.bind (run row23068Orientation.signs 1 0x5310)) = box23068_15_gram133_run0 := by decide +kernel

theorem box23068_15_gram133_run : box23068_15_gram111_right.bind (run row23068Orientation.signs 1 0x5310) = box23068_15_gram133_run0 :=
  box23068_15_gram133_run0_eq

def box23068_15_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram133_run0 0 0 1 11 (77878685519373) false).map Grid.toRows)
def box23068_15_gram133_left : Option (Grid 12) := box23068_15_gram133_leftRows.map Grid.ofRows
theorem box23068_15_gram133_left_eq : splitChild? row23068Orientation.signs box23068_15_gram133_run0 0 0 1 11 (77878685519373) false = box23068_15_gram133_left := by decide +kernel

def box23068_15_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram133_run0 0 0 1 11 (77878685519373) true).map Grid.toRows)
def box23068_15_gram133_right : Option (Grid 12) := box23068_15_gram133_rightRows.map Grid.ofRows
theorem box23068_15_gram133_right_eq : splitChild? row23068Orientation.signs box23068_15_gram133_run0 0 0 1 11 (77878685519373) true = box23068_15_gram133_right := by decide +kernel

def box23068_15_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram0_right.bind (run row23068Orientation.signs 14 0x50212130321021532130712032102153213032102153703221303210))).map Grid.toRows)
def box23068_15_gram144_run0 : Option (Grid 12) := box23068_15_gram144_run0Rows.map Grid.ofRows
theorem box23068_15_gram144_run0_eq : (box23068_15_gram0_right.bind (run row23068Orientation.signs 14 0x50212130321021532130712032102153213032102153703221303210)) = box23068_15_gram144_run0 := by decide +kernel

theorem box23068_15_gram144_run : box23068_15_gram0_right.bind (run row23068Orientation.signs 14 0x50212130321021532130712032102153213032102153703221303210) = box23068_15_gram144_run0 :=
  box23068_15_gram144_run0_eq

def box23068_15_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram144_run0 0 0 0 5 (166723579363958) false).map Grid.toRows)
def box23068_15_gram144_left : Option (Grid 12) := box23068_15_gram144_leftRows.map Grid.ofRows
theorem box23068_15_gram144_left_eq : splitChild? row23068Orientation.signs box23068_15_gram144_run0 0 0 0 5 (166723579363958) false = box23068_15_gram144_left := by decide +kernel

def box23068_15_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram144_run0 0 0 0 5 (166723579363958) true).map Grid.toRows)
def box23068_15_gram144_right : Option (Grid 12) := box23068_15_gram144_rightRows.map Grid.ofRows
theorem box23068_15_gram144_right_eq : splitChild? row23068Orientation.signs box23068_15_gram144_run0 0 0 0 5 (166723579363958) true = box23068_15_gram144_right := by decide +kernel

theorem box23068_15_gram146_run : box23068_15_gram144_right.bind (run row23068Orientation.signs 0 0x0) = box23068_15_gram144_right :=
  run_from_zero row23068Orientation.signs 0 box23068_15_gram144_right

def box23068_15_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram144_right 0 0 1 11 (111136658480499) false).map Grid.toRows)
def box23068_15_gram146_left : Option (Grid 12) := box23068_15_gram146_leftRows.map Grid.ofRows
theorem box23068_15_gram146_left_eq : splitChild? row23068Orientation.signs box23068_15_gram144_right 0 0 1 11 (111136658480499) false = box23068_15_gram146_left := by decide +kernel

def box23068_15_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram144_right 0 0 1 11 (111136658480499) true).map Grid.toRows)
def box23068_15_gram146_right : Option (Grid 12) := box23068_15_gram146_rightRows.map Grid.ofRows
theorem box23068_15_gram146_right_eq : splitChild? row23068Orientation.signs box23068_15_gram144_right 0 0 1 11 (111136658480499) true = box23068_15_gram146_right := by decide +kernel

theorem box23068_15_gram147_run : box23068_15_gram146_left.bind (run row23068Orientation.signs 0 0x0) = box23068_15_gram146_left :=
  run_from_zero row23068Orientation.signs 0 box23068_15_gram146_left

def box23068_15_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram146_left 0 0 0 5 (188211218506698) false).map Grid.toRows)
def box23068_15_gram147_left : Option (Grid 12) := box23068_15_gram147_leftRows.map Grid.ofRows
theorem box23068_15_gram147_left_eq : splitChild? row23068Orientation.signs box23068_15_gram146_left 0 0 0 5 (188211218506698) false = box23068_15_gram147_left := by decide +kernel

def box23068_15_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram146_left 0 0 0 5 (188211218506698) true).map Grid.toRows)
def box23068_15_gram147_right : Option (Grid 12) := box23068_15_gram147_rightRows.map Grid.ofRows
theorem box23068_15_gram147_right_eq : splitChild? row23068Orientation.signs box23068_15_gram146_left 0 0 0 5 (188211218506698) true = box23068_15_gram147_right := by decide +kernel

def box23068_15_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram147_left.bind (run row23068Orientation.signs 9 0x605265106052651061b5605265b061b0b051))).map Grid.toRows)
def box23068_15_gram148_run0 : Option (Grid 12) := box23068_15_gram148_run0Rows.map Grid.ofRows
theorem box23068_15_gram148_run0_eq : (box23068_15_gram147_left.bind (run row23068Orientation.signs 9 0x605265106052651061b5605265b061b0b051)) = box23068_15_gram148_run0 := by decide +kernel

theorem box23068_15_gram148_run : box23068_15_gram147_left.bind (run row23068Orientation.signs 9 0x605265106052651061b5605265b061b0b051) = box23068_15_gram148_run0 :=
  box23068_15_gram148_run0_eq

def box23068_15_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram148_run0 0 0 1 11 (97936408683205) false).map Grid.toRows)
def box23068_15_gram148_left : Option (Grid 12) := box23068_15_gram148_leftRows.map Grid.ofRows
theorem box23068_15_gram148_left_eq : splitChild? row23068Orientation.signs box23068_15_gram148_run0 0 0 1 11 (97936408683205) false = box23068_15_gram148_left := by decide +kernel

def box23068_15_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram148_run0 0 0 1 11 (97936408683205) true).map Grid.toRows)
def box23068_15_gram148_right : Option (Grid 12) := box23068_15_gram148_rightRows.map Grid.ofRows
theorem box23068_15_gram148_right_eq : splitChild? row23068Orientation.signs box23068_15_gram148_run0 0 0 1 11 (97936408683205) true = box23068_15_gram148_right := by decide +kernel

def box23068_15_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram148_left.bind (run row23068Orientation.signs 6 0x6510b7968051b96061b585b1))).map Grid.toRows)
def box23068_15_gram149_run0 : Option (Grid 12) := box23068_15_gram149_run0Rows.map Grid.ofRows
theorem box23068_15_gram149_run0_eq : (box23068_15_gram148_left.bind (run row23068Orientation.signs 6 0x6510b7968051b96061b585b1)) = box23068_15_gram149_run0 := by decide +kernel

theorem box23068_15_gram149_run : box23068_15_gram148_left.bind (run row23068Orientation.signs 6 0x6510b7968051b96061b585b1) = box23068_15_gram149_run0 :=
  box23068_15_gram149_run0_eq

def box23068_15_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram149_run0 0 0 0 5 (177467398935328) false).map Grid.toRows)
def box23068_15_gram149_left : Option (Grid 12) := box23068_15_gram149_leftRows.map Grid.ofRows
theorem box23068_15_gram149_left_eq : splitChild? row23068Orientation.signs box23068_15_gram149_run0 0 0 0 5 (177467398935328) false = box23068_15_gram149_left := by decide +kernel

def box23068_15_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram149_run0 0 0 0 5 (177467398935328) true).map Grid.toRows)
def box23068_15_gram149_right : Option (Grid 12) := box23068_15_gram149_rightRows.map Grid.ofRows
theorem box23068_15_gram149_right_eq : splitChild? row23068Orientation.signs box23068_15_gram149_run0 0 0 0 5 (177467398935328) true = box23068_15_gram149_right := by decide +kernel

def box23068_15_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram149_right.bind (run row23068Orientation.signs 5 0x75327032321021505310))).map Grid.toRows)
def box23068_15_gram157_run0 : Option (Grid 12) := box23068_15_gram157_run0Rows.map Grid.ofRows
theorem box23068_15_gram157_run0_eq : (box23068_15_gram149_right.bind (run row23068Orientation.signs 5 0x75327032321021505310)) = box23068_15_gram157_run0 := by decide +kernel

theorem box23068_15_gram157_run : box23068_15_gram149_right.bind (run row23068Orientation.signs 5 0x75327032321021505310) = box23068_15_gram157_run0 :=
  box23068_15_gram157_run0_eq

def box23068_15_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram157_run0 0 0 1 11 (91336283784558) false).map Grid.toRows)
def box23068_15_gram157_left : Option (Grid 12) := box23068_15_gram157_leftRows.map Grid.ofRows
theorem box23068_15_gram157_left_eq : splitChild? row23068Orientation.signs box23068_15_gram157_run0 0 0 1 11 (91336283784558) false = box23068_15_gram157_left := by decide +kernel

def box23068_15_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram157_run0 0 0 1 11 (91336283784558) true).map Grid.toRows)
def box23068_15_gram157_right : Option (Grid 12) := box23068_15_gram157_rightRows.map Grid.ofRows
theorem box23068_15_gram157_right_eq : splitChild? row23068Orientation.signs box23068_15_gram157_run0 0 0 1 11 (91336283784558) true = box23068_15_gram157_right := by decide +kernel

def box23068_15_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram147_right.bind (run row23068Orientation.signs 2 0xb7817150))).map Grid.toRows)
def box23068_15_gram183_run0 : Option (Grid 12) := box23068_15_gram183_run0Rows.map Grid.ofRows
theorem box23068_15_gram183_run0_eq : (box23068_15_gram147_right.bind (run row23068Orientation.signs 2 0xb7817150)) = box23068_15_gram183_run0 := by decide +kernel

theorem box23068_15_gram183_run : box23068_15_gram147_right.bind (run row23068Orientation.signs 2 0xb7817150) = box23068_15_gram183_run0 :=
  box23068_15_gram183_run0_eq

def box23068_15_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram183_run0 0 0 1 11 (97936408683205) false).map Grid.toRows)
def box23068_15_gram183_left : Option (Grid 12) := box23068_15_gram183_leftRows.map Grid.ofRows
theorem box23068_15_gram183_left_eq : splitChild? row23068Orientation.signs box23068_15_gram183_run0 0 0 1 11 (97936408683205) false = box23068_15_gram183_left := by decide +kernel

def box23068_15_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram183_run0 0 0 1 11 (97936408683205) true).map Grid.toRows)
def box23068_15_gram183_right : Option (Grid 12) := box23068_15_gram183_rightRows.map Grid.ofRows
theorem box23068_15_gram183_right_eq : splitChild? row23068Orientation.signs box23068_15_gram183_run0 0 0 1 11 (97936408683205) true = box23068_15_gram183_right := by decide +kernel

def box23068_15_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram183_left.bind (run row23068Orientation.signs 1 0x85b1))).map Grid.toRows)
def box23068_15_gram184_run0 : Option (Grid 12) := box23068_15_gram184_run0Rows.map Grid.ofRows
theorem box23068_15_gram184_run0_eq : (box23068_15_gram183_left.bind (run row23068Orientation.signs 1 0x85b1)) = box23068_15_gram184_run0 := by decide +kernel

theorem box23068_15_gram184_run : box23068_15_gram183_left.bind (run row23068Orientation.signs 1 0x85b1) = box23068_15_gram184_run0 :=
  box23068_15_gram184_run0_eq

def box23068_15_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram184_run0 0 0 0 5 (198955038078068) false).map Grid.toRows)
def box23068_15_gram184_left : Option (Grid 12) := box23068_15_gram184_leftRows.map Grid.ofRows
theorem box23068_15_gram184_left_eq : splitChild? row23068Orientation.signs box23068_15_gram184_run0 0 0 0 5 (198955038078068) false = box23068_15_gram184_left := by decide +kernel

def box23068_15_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram184_run0 0 0 0 5 (198955038078068) true).map Grid.toRows)
def box23068_15_gram184_right : Option (Grid 12) := box23068_15_gram184_rightRows.map Grid.ofRows
theorem box23068_15_gram184_right_eq : splitChild? row23068Orientation.signs box23068_15_gram184_run0 0 0 0 5 (198955038078068) true = box23068_15_gram184_right := by decide +kernel

def box23068_15_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram184_left.bind (run row23068Orientation.signs 8 0x6052651061b5605265b061b0b0518051))).map Grid.toRows)
def box23068_15_gram185_run0 : Option (Grid 12) := box23068_15_gram185_run0Rows.map Grid.ofRows
theorem box23068_15_gram185_run0_eq : (box23068_15_gram184_left.bind (run row23068Orientation.signs 8 0x6052651061b5605265b061b0b0518051)) = box23068_15_gram185_run0 := by decide +kernel

theorem box23068_15_gram185_run : box23068_15_gram184_left.bind (run row23068Orientation.signs 8 0x6052651061b5605265b061b0b0518051) = box23068_15_gram185_run0 :=
  box23068_15_gram185_run0_eq

def box23068_15_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram185_run0 0 0 1 11 (91336283784558) false).map Grid.toRows)
def box23068_15_gram185_left : Option (Grid 12) := box23068_15_gram185_leftRows.map Grid.ofRows
theorem box23068_15_gram185_left_eq : splitChild? row23068Orientation.signs box23068_15_gram185_run0 0 0 1 11 (91336283784558) false = box23068_15_gram185_left := by decide +kernel

def box23068_15_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram185_run0 0 0 1 11 (91336283784558) true).map Grid.toRows)
def box23068_15_gram185_right : Option (Grid 12) := box23068_15_gram185_rightRows.map Grid.ofRows
theorem box23068_15_gram185_right_eq : splitChild? row23068Orientation.signs box23068_15_gram185_run0 0 0 1 11 (91336283784558) true = box23068_15_gram185_right := by decide +kernel

theorem box23068_15_gram186_run : box23068_15_gram185_left.bind (run row23068Orientation.signs 0 0x0) = box23068_15_gram185_left :=
  run_from_zero row23068Orientation.signs 0 box23068_15_gram185_left

def box23068_15_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram185_left 0 0 0 5 (193583128292383) false).map Grid.toRows)
def box23068_15_gram186_left : Option (Grid 12) := box23068_15_gram186_leftRows.map Grid.ofRows
theorem box23068_15_gram186_left_eq : splitChild? row23068Orientation.signs box23068_15_gram185_left 0 0 0 5 (193583128292383) false = box23068_15_gram186_left := by decide +kernel

def box23068_15_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram185_left 0 0 0 5 (193583128292383) true).map Grid.toRows)
def box23068_15_gram186_right : Option (Grid 12) := box23068_15_gram186_rightRows.map Grid.ofRows
theorem box23068_15_gram186_right_eq : splitChild? row23068Orientation.signs box23068_15_gram185_left 0 0 0 5 (193583128292383) true = box23068_15_gram186_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
