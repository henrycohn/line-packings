module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23068 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23068_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23068Pattern row23068Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box23068_13_start : Option (Grid 12) := box23068_13_startRows.map Grid.ofRows
theorem box23068_13_start_eq : (some (angleStart row23068Pattern row23068Cuts (208590549928640, 208959985835573))) = box23068_13_start := by decide +kernel

def box23068_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_start.bind (run row23068Orientation.signs 5 0xa2738273a581b4814390))).map Grid.toRows)
def box23068_13_gram0_run0 : Option (Grid 12) := box23068_13_gram0_run0Rows.map Grid.ofRows
theorem box23068_13_gram0_run0_eq : (box23068_13_start.bind (run row23068Orientation.signs 5 0xa2738273a581b4814390)) = box23068_13_gram0_run0 := by decide +kernel

theorem box23068_13_gram0_run : box23068_13_start.bind (run row23068Orientation.signs 5 0xa2738273a581b4814390) = box23068_13_gram0_run0 :=
  box23068_13_gram0_run0_eq

def box23068_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram0_run0 0 0 1 11 (84050397841202) false).map Grid.toRows)
def box23068_13_gram0_left : Option (Grid 12) := box23068_13_gram0_leftRows.map Grid.ofRows
theorem box23068_13_gram0_left_eq : splitChild? row23068Orientation.signs box23068_13_gram0_run0 0 0 1 11 (84050397841202) false = box23068_13_gram0_left := by decide +kernel

def box23068_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram0_run0 0 0 1 11 (84050397841202) true).map Grid.toRows)
def box23068_13_gram0_right : Option (Grid 12) := box23068_13_gram0_rightRows.map Grid.ofRows
theorem box23068_13_gram0_right_eq : splitChild? row23068Orientation.signs box23068_13_gram0_run0 0 0 1 11 (84050397841202) true = box23068_13_gram0_right := by decide +kernel

def box23068_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram0_left.bind (run row23068Orientation.signs 20 0x50212130712032102153703221303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box23068_13_gram1_run0 : Option (Grid 12) := box23068_13_gram1_run0Rows.map Grid.ofRows
theorem box23068_13_gram1_run0_eq : (box23068_13_gram0_left.bind (run row23068Orientation.signs 20 0x50212130712032102153703221303210215321303210215321303210215321303210215321303210)) = box23068_13_gram1_run0 := by decide +kernel

theorem box23068_13_gram1_run : box23068_13_gram0_left.bind (run row23068Orientation.signs 20 0x50212130712032102153703221303210215321303210215321303210215321303210215321303210) = box23068_13_gram1_run0 :=
  box23068_13_gram1_run0_eq

def box23068_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram1_run0 0 0 0 5 (165996850782434) false).map Grid.toRows)
def box23068_13_gram1_left : Option (Grid 12) := box23068_13_gram1_leftRows.map Grid.ofRows
theorem box23068_13_gram1_left_eq : splitChild? row23068Orientation.signs box23068_13_gram1_run0 0 0 0 5 (165996850782434) false = box23068_13_gram1_left := by decide +kernel

def box23068_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram1_run0 0 0 0 5 (165996850782434) true).map Grid.toRows)
def box23068_13_gram1_right : Option (Grid 12) := box23068_13_gram1_rightRows.map Grid.ofRows
theorem box23068_13_gram1_right_eq : splitChild? row23068Orientation.signs box23068_13_gram1_run0 0 0 0 5 (165996850782434) true = box23068_13_gram1_right := by decide +kernel

theorem box23068_13_gram3_run : box23068_13_gram1_right.bind (run row23068Orientation.signs 0 0x0) = box23068_13_gram1_right :=
  run_from_zero row23068Orientation.signs 0 box23068_13_gram1_right

def box23068_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram1_right 0 0 1 11 (55866344971765) false).map Grid.toRows)
def box23068_13_gram3_left : Option (Grid 12) := box23068_13_gram3_leftRows.map Grid.ofRows
theorem box23068_13_gram3_left_eq : splitChild? row23068Orientation.signs box23068_13_gram1_right 0 0 1 11 (55866344971765) false = box23068_13_gram3_left := by decide +kernel

def box23068_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram1_right 0 0 1 11 (55866344971765) true).map Grid.toRows)
def box23068_13_gram3_right : Option (Grid 12) := box23068_13_gram3_rightRows.map Grid.ofRows
theorem box23068_13_gram3_right_eq : splitChild? row23068Orientation.signs box23068_13_gram1_right 0 0 1 11 (55866344971765) true = box23068_13_gram3_right := by decide +kernel

def box23068_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram3_left.bind (run row23068Orientation.signs 3 0x54b1b460b051))).map Grid.toRows)
def box23068_13_gram4_run0 : Option (Grid 12) := box23068_13_gram4_run0Rows.map Grid.ofRows
theorem box23068_13_gram4_run0_eq : (box23068_13_gram3_left.bind (run row23068Orientation.signs 3 0x54b1b460b051)) = box23068_13_gram4_run0 := by decide +kernel

theorem box23068_13_gram4_run : box23068_13_gram3_left.bind (run row23068Orientation.signs 3 0x54b1b460b051) = box23068_13_gram4_run0 :=
  box23068_13_gram4_run0_eq

def box23068_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram4_run0 0 0 0 5 (187478418309003) false).map Grid.toRows)
def box23068_13_gram4_left : Option (Grid 12) := box23068_13_gram4_leftRows.map Grid.ofRows
theorem box23068_13_gram4_left_eq : splitChild? row23068Orientation.signs box23068_13_gram4_run0 0 0 0 5 (187478418309003) false = box23068_13_gram4_left := by decide +kernel

def box23068_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram4_run0 0 0 0 5 (187478418309003) true).map Grid.toRows)
def box23068_13_gram4_right : Option (Grid 12) := box23068_13_gram4_rightRows.map Grid.ofRows
theorem box23068_13_gram4_right_eq : splitChild? row23068Orientation.signs box23068_13_gram4_run0 0 0 0 5 (187478418309003) true = box23068_13_gram4_right := by decide +kernel

def box23068_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram4_left.bind (run row23068Orientation.signs 18 0x70324390321076324051213032106352615254b16570b460914021303210405121505310))).map Grid.toRows)
def box23068_13_gram5_run0 : Option (Grid 12) := box23068_13_gram5_run0Rows.map Grid.ofRows
theorem box23068_13_gram5_run0_eq : (box23068_13_gram4_left.bind (run row23068Orientation.signs 18 0x70324390321076324051213032106352615254b16570b460914021303210405121505310)) = box23068_13_gram5_run0 := by decide +kernel

theorem box23068_13_gram5_run : box23068_13_gram4_left.bind (run row23068Orientation.signs 18 0x70324390321076324051213032106352615254b16570b460914021303210405121505310) = box23068_13_gram5_run0 :=
  box23068_13_gram5_run0_eq

def box23068_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram5_run0 0 0 1 11 (41774318537046) false).map Grid.toRows)
def box23068_13_gram5_left : Option (Grid 12) := box23068_13_gram5_leftRows.map Grid.ofRows
theorem box23068_13_gram5_left_eq : splitChild? row23068Orientation.signs box23068_13_gram5_run0 0 0 1 11 (41774318537046) false = box23068_13_gram5_left := by decide +kernel

def box23068_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram5_run0 0 0 1 11 (41774318537046) true).map Grid.toRows)
def box23068_13_gram5_right : Option (Grid 12) := box23068_13_gram5_rightRows.map Grid.ofRows
theorem box23068_13_gram5_right_eq : splitChild? row23068Orientation.signs box23068_13_gram5_run0 0 0 1 11 (41774318537046) true = box23068_13_gram5_right := by decide +kernel

def box23068_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram3_right.bind (run row23068Orientation.signs 1 0x85b1))).map Grid.toRows)
def box23068_13_gram29_run0 : Option (Grid 12) := box23068_13_gram29_run0Rows.map Grid.ofRows
theorem box23068_13_gram29_run0_eq : (box23068_13_gram3_right.bind (run row23068Orientation.signs 1 0x85b1)) = box23068_13_gram29_run0 := by decide +kernel

theorem box23068_13_gram29_run : box23068_13_gram3_right.bind (run row23068Orientation.signs 1 0x85b1) = box23068_13_gram29_run0 :=
  box23068_13_gram29_run0_eq

def box23068_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram29_run0 0 0 0 5 (187478418309003) false).map Grid.toRows)
def box23068_13_gram29_left : Option (Grid 12) := box23068_13_gram29_leftRows.map Grid.ofRows
theorem box23068_13_gram29_left_eq : splitChild? row23068Orientation.signs box23068_13_gram29_run0 0 0 0 5 (187478418309003) false = box23068_13_gram29_left := by decide +kernel

def box23068_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram29_run0 0 0 0 5 (187478418309003) true).map Grid.toRows)
def box23068_13_gram29_right : Option (Grid 12) := box23068_13_gram29_rightRows.map Grid.ofRows
theorem box23068_13_gram29_right_eq : splitChild? row23068Orientation.signs box23068_13_gram29_run0 0 0 0 5 (187478418309003) true = box23068_13_gram29_right := by decide +kernel

def box23068_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram29_left.bind (run row23068Orientation.signs 1 0x8051))).map Grid.toRows)
def box23068_13_gram30_run0 : Option (Grid 12) := box23068_13_gram30_run0Rows.map Grid.ofRows
theorem box23068_13_gram30_run0_eq : (box23068_13_gram29_left.bind (run row23068Orientation.signs 1 0x8051)) = box23068_13_gram30_run0 := by decide +kernel

theorem box23068_13_gram30_run : box23068_13_gram29_left.bind (run row23068Orientation.signs 1 0x8051) = box23068_13_gram30_run0 :=
  box23068_13_gram30_run0_eq

def box23068_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram30_run0 0 0 1 11 (69958371406483) false).map Grid.toRows)
def box23068_13_gram30_left : Option (Grid 12) := box23068_13_gram30_leftRows.map Grid.ofRows
theorem box23068_13_gram30_left_eq : splitChild? row23068Orientation.signs box23068_13_gram30_run0 0 0 1 11 (69958371406483) false = box23068_13_gram30_left := by decide +kernel

def box23068_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram30_run0 0 0 1 11 (69958371406483) true).map Grid.toRows)
def box23068_13_gram30_right : Option (Grid 12) := box23068_13_gram30_rightRows.map Grid.ofRows
theorem box23068_13_gram30_right_eq : splitChild? row23068Orientation.signs box23068_13_gram30_run0 0 0 1 11 (69958371406483) true = box23068_13_gram30_right := by decide +kernel

def box23068_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram30_left.bind (run row23068Orientation.signs 1 0x61b5))).map Grid.toRows)
def box23068_13_gram31_run0 : Option (Grid 12) := box23068_13_gram31_run0Rows.map Grid.ofRows
theorem box23068_13_gram31_run0_eq : (box23068_13_gram30_left.bind (run row23068Orientation.signs 1 0x61b5)) = box23068_13_gram31_run0 := by decide +kernel

theorem box23068_13_gram31_run : box23068_13_gram30_left.bind (run row23068Orientation.signs 1 0x61b5) = box23068_13_gram31_run0 :=
  box23068_13_gram31_run0_eq

def box23068_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram31_run0 0 0 0 5 (176737634545718) false).map Grid.toRows)
def box23068_13_gram31_left : Option (Grid 12) := box23068_13_gram31_leftRows.map Grid.ofRows
theorem box23068_13_gram31_left_eq : splitChild? row23068Orientation.signs box23068_13_gram31_run0 0 0 0 5 (176737634545718) false = box23068_13_gram31_left := by decide +kernel

def box23068_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram31_run0 0 0 0 5 (176737634545718) true).map Grid.toRows)
def box23068_13_gram31_right : Option (Grid 12) := box23068_13_gram31_rightRows.map Grid.ofRows
theorem box23068_13_gram31_right_eq : splitChild? row23068Orientation.signs box23068_13_gram31_run0 0 0 0 5 (176737634545718) true = box23068_13_gram31_right := by decide +kernel

def box23068_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram30_right.bind (run row23068Orientation.signs 8 0xb7627632635265b0b310b210b251b051))).map Grid.toRows)
def box23068_13_gram44_run0 : Option (Grid 12) := box23068_13_gram44_run0Rows.map Grid.ofRows
theorem box23068_13_gram44_run0_eq : (box23068_13_gram30_right.bind (run row23068Orientation.signs 8 0xb7627632635265b0b310b210b251b051)) = box23068_13_gram44_run0 := by decide +kernel

theorem box23068_13_gram44_run : box23068_13_gram30_right.bind (run row23068Orientation.signs 8 0xb7627632635265b0b310b210b251b051) = box23068_13_gram44_run0 :=
  box23068_13_gram44_run0_eq

def box23068_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram44_run0 0 0 0 5 (176737634545718) false).map Grid.toRows)
def box23068_13_gram44_left : Option (Grid 12) := box23068_13_gram44_leftRows.map Grid.ofRows
theorem box23068_13_gram44_left_eq : splitChild? row23068Orientation.signs box23068_13_gram44_run0 0 0 0 5 (176737634545718) false = box23068_13_gram44_left := by decide +kernel

def box23068_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram44_run0 0 0 0 5 (176737634545718) true).map Grid.toRows)
def box23068_13_gram44_right : Option (Grid 12) := box23068_13_gram44_rightRows.map Grid.ofRows
theorem box23068_13_gram44_right_eq : splitChild? row23068Orientation.signs box23068_13_gram44_run0 0 0 0 5 (176737634545718) true = box23068_13_gram44_right := by decide +kernel

def box23068_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram29_right.bind (run row23068Orientation.signs 2 0x61b57150))).map Grid.toRows)
def box23068_13_gram61_run0 : Option (Grid 12) := box23068_13_gram61_run0Rows.map Grid.ofRows
theorem box23068_13_gram61_run0_eq : (box23068_13_gram29_right.bind (run row23068Orientation.signs 2 0x61b57150)) = box23068_13_gram61_run0 := by decide +kernel

theorem box23068_13_gram61_run : box23068_13_gram29_right.bind (run row23068Orientation.signs 2 0x61b57150) = box23068_13_gram61_run0 :=
  box23068_13_gram61_run0_eq

def box23068_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram61_run0 0 0 1 11 (69958371406483) false).map Grid.toRows)
def box23068_13_gram61_left : Option (Grid 12) := box23068_13_gram61_leftRows.map Grid.ofRows
theorem box23068_13_gram61_left_eq : splitChild? row23068Orientation.signs box23068_13_gram61_run0 0 0 1 11 (69958371406483) false = box23068_13_gram61_left := by decide +kernel

def box23068_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram61_run0 0 0 1 11 (69958371406483) true).map Grid.toRows)
def box23068_13_gram61_right : Option (Grid 12) := box23068_13_gram61_rightRows.map Grid.ofRows
theorem box23068_13_gram61_right_eq : splitChild? row23068Orientation.signs box23068_13_gram61_run0 0 0 1 11 (69958371406483) true = box23068_13_gram61_right := by decide +kernel

def box23068_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram61_left.bind (run row23068Orientation.signs 2 0xb310b051))).map Grid.toRows)
def box23068_13_gram62_run0 : Option (Grid 12) := box23068_13_gram62_run0Rows.map Grid.ofRows
theorem box23068_13_gram62_run0_eq : (box23068_13_gram61_left.bind (run row23068Orientation.signs 2 0xb310b051)) = box23068_13_gram62_run0 := by decide +kernel

theorem box23068_13_gram62_run : box23068_13_gram61_left.bind (run row23068Orientation.signs 2 0xb310b051) = box23068_13_gram62_run0 :=
  box23068_13_gram62_run0_eq

def box23068_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram62_run0 0 0 0 5 (198219202072288) false).map Grid.toRows)
def box23068_13_gram62_left : Option (Grid 12) := box23068_13_gram62_leftRows.map Grid.ofRows
theorem box23068_13_gram62_left_eq : splitChild? row23068Orientation.signs box23068_13_gram62_run0 0 0 0 5 (198219202072288) false = box23068_13_gram62_left := by decide +kernel

def box23068_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram62_run0 0 0 0 5 (198219202072288) true).map Grid.toRows)
def box23068_13_gram62_right : Option (Grid 12) := box23068_13_gram62_rightRows.map Grid.ofRows
theorem box23068_13_gram62_right_eq : splitChild? row23068Orientation.signs box23068_13_gram62_run0 0 0 0 5 (198219202072288) true = box23068_13_gram62_right := by decide +kernel

def box23068_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram61_right.bind (run row23068Orientation.signs 2 0x805185b1))).map Grid.toRows)
def box23068_13_gram77_run0 : Option (Grid 12) := box23068_13_gram77_run0Rows.map Grid.ofRows
theorem box23068_13_gram77_run0_eq : (box23068_13_gram61_right.bind (run row23068Orientation.signs 2 0x805185b1)) = box23068_13_gram77_run0 := by decide +kernel

theorem box23068_13_gram77_run : box23068_13_gram61_right.bind (run row23068Orientation.signs 2 0x805185b1) = box23068_13_gram77_run0 :=
  box23068_13_gram77_run0_eq

def box23068_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram77_run0 0 0 0 5 (198219202072288) false).map Grid.toRows)
def box23068_13_gram77_left : Option (Grid 12) := box23068_13_gram77_leftRows.map Grid.ofRows
theorem box23068_13_gram77_left_eq : splitChild? row23068Orientation.signs box23068_13_gram77_run0 0 0 0 5 (198219202072288) false = box23068_13_gram77_left := by decide +kernel

def box23068_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram77_run0 0 0 0 5 (198219202072288) true).map Grid.toRows)
def box23068_13_gram77_right : Option (Grid 12) := box23068_13_gram77_rightRows.map Grid.ofRows
theorem box23068_13_gram77_right_eq : splitChild? row23068Orientation.signs box23068_13_gram77_run0 0 0 0 5 (198219202072288) true = box23068_13_gram77_right := by decide +kernel

def box23068_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram0_right.bind (run row23068Orientation.signs 20 0x50212130712032102153213032102153703221303210215321303210215321303210215321303210))).map Grid.toRows)
def box23068_13_gram92_run0 : Option (Grid 12) := box23068_13_gram92_run0Rows.map Grid.ofRows
theorem box23068_13_gram92_run0_eq : (box23068_13_gram0_right.bind (run row23068Orientation.signs 20 0x50212130712032102153213032102153703221303210215321303210215321303210215321303210)) = box23068_13_gram92_run0 := by decide +kernel

theorem box23068_13_gram92_run : box23068_13_gram0_right.bind (run row23068Orientation.signs 20 0x50212130712032102153213032102153703221303210215321303210215321303210215321303210) = box23068_13_gram92_run0 :=
  box23068_13_gram92_run0_eq

def box23068_13_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram92_run0 0 0 0 5 (165996850782434) false).map Grid.toRows)
def box23068_13_gram92_left : Option (Grid 12) := box23068_13_gram92_leftRows.map Grid.ofRows
theorem box23068_13_gram92_left_eq : splitChild? row23068Orientation.signs box23068_13_gram92_run0 0 0 0 5 (165996850782434) false = box23068_13_gram92_left := by decide +kernel

def box23068_13_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram92_run0 0 0 0 5 (165996850782434) true).map Grid.toRows)
def box23068_13_gram92_right : Option (Grid 12) := box23068_13_gram92_rightRows.map Grid.ofRows
theorem box23068_13_gram92_right_eq : splitChild? row23068Orientation.signs box23068_13_gram92_run0 0 0 0 5 (165996850782434) true = box23068_13_gram92_right := by decide +kernel

theorem box23068_13_gram94_run : box23068_13_gram92_right.bind (run row23068Orientation.signs 0 0x0) = box23068_13_gram92_right :=
  run_from_zero row23068Orientation.signs 0 box23068_13_gram92_right

def box23068_13_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram92_right 0 0 1 11 (111053439544371) false).map Grid.toRows)
def box23068_13_gram94_left : Option (Grid 12) := box23068_13_gram94_leftRows.map Grid.ofRows
theorem box23068_13_gram94_left_eq : splitChild? row23068Orientation.signs box23068_13_gram92_right 0 0 1 11 (111053439544371) false = box23068_13_gram94_left := by decide +kernel

def box23068_13_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram92_right 0 0 1 11 (111053439544371) true).map Grid.toRows)
def box23068_13_gram94_right : Option (Grid 12) := box23068_13_gram94_rightRows.map Grid.ofRows
theorem box23068_13_gram94_right_eq : splitChild? row23068Orientation.signs box23068_13_gram92_right 0 0 1 11 (111053439544371) true = box23068_13_gram94_right := by decide +kernel

theorem box23068_13_gram95_run : box23068_13_gram94_left.bind (run row23068Orientation.signs 0 0x0) = box23068_13_gram94_left :=
  run_from_zero row23068Orientation.signs 0 box23068_13_gram94_left

def box23068_13_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram94_left 0 0 0 5 (187478418309003) false).map Grid.toRows)
def box23068_13_gram95_left : Option (Grid 12) := box23068_13_gram95_leftRows.map Grid.ofRows
theorem box23068_13_gram95_left_eq : splitChild? row23068Orientation.signs box23068_13_gram94_left 0 0 0 5 (187478418309003) false = box23068_13_gram95_left := by decide +kernel

def box23068_13_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram94_left 0 0 0 5 (187478418309003) true).map Grid.toRows)
def box23068_13_gram95_right : Option (Grid 12) := box23068_13_gram95_rightRows.map Grid.ofRows
theorem box23068_13_gram95_right_eq : splitChild? row23068Orientation.signs box23068_13_gram94_left 0 0 0 5 (187478418309003) true = box23068_13_gram95_right := by decide +kernel

def box23068_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram95_left.bind (run row23068Orientation.signs 9 0x605265106052651061b5605265b061b0b051))).map Grid.toRows)
def box23068_13_gram96_run0 : Option (Grid 12) := box23068_13_gram96_run0Rows.map Grid.ofRows
theorem box23068_13_gram96_run0_eq : (box23068_13_gram95_left.bind (run row23068Orientation.signs 9 0x605265106052651061b5605265b061b0b051)) = box23068_13_gram96_run0 := by decide +kernel

theorem box23068_13_gram96_run : box23068_13_gram95_left.bind (run row23068Orientation.signs 9 0x605265106052651061b5605265b061b0b051) = box23068_13_gram96_run0 :=
  box23068_13_gram96_run0_eq

def box23068_13_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram96_run0 0 0 1 11 (97551918692786) false).map Grid.toRows)
def box23068_13_gram96_left : Option (Grid 12) := box23068_13_gram96_leftRows.map Grid.ofRows
theorem box23068_13_gram96_left_eq : splitChild? row23068Orientation.signs box23068_13_gram96_run0 0 0 1 11 (97551918692786) false = box23068_13_gram96_left := by decide +kernel

def box23068_13_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram96_run0 0 0 1 11 (97551918692786) true).map Grid.toRows)
def box23068_13_gram96_right : Option (Grid 12) := box23068_13_gram96_rightRows.map Grid.ofRows
theorem box23068_13_gram96_right_eq : splitChild? row23068Orientation.signs box23068_13_gram96_run0 0 0 1 11 (97551918692786) true = box23068_13_gram96_right := by decide +kernel

def box23068_13_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram95_right.bind (run row23068Orientation.signs 1 0x7150))).map Grid.toRows)
def box23068_13_gram121_run0 : Option (Grid 12) := box23068_13_gram121_run0Rows.map Grid.ofRows
theorem box23068_13_gram121_run0_eq : (box23068_13_gram95_right.bind (run row23068Orientation.signs 1 0x7150)) = box23068_13_gram121_run0 := by decide +kernel

theorem box23068_13_gram121_run : box23068_13_gram95_right.bind (run row23068Orientation.signs 1 0x7150) = box23068_13_gram121_run0 :=
  box23068_13_gram121_run0_eq

def box23068_13_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram121_run0 0 0 1 11 (97551918692786) false).map Grid.toRows)
def box23068_13_gram121_left : Option (Grid 12) := box23068_13_gram121_leftRows.map Grid.ofRows
theorem box23068_13_gram121_left_eq : splitChild? row23068Orientation.signs box23068_13_gram121_run0 0 0 1 11 (97551918692786) false = box23068_13_gram121_left := by decide +kernel

def box23068_13_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram121_run0 0 0 1 11 (97551918692786) true).map Grid.toRows)
def box23068_13_gram121_right : Option (Grid 12) := box23068_13_gram121_rightRows.map Grid.ofRows
theorem box23068_13_gram121_right_eq : splitChild? row23068Orientation.signs box23068_13_gram121_run0 0 0 1 11 (97551918692786) true = box23068_13_gram121_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
