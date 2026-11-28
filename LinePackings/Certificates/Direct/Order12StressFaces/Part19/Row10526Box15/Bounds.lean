module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10526 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box10526_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10526Pattern row10526Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box10526_15_start : Option (Grid 12) := box10526_15_startRows.map Grid.ofRows
theorem box10526_15_start_eq : (some (angleStart row10526Pattern row10526Cuts (209329421742506, 209698857649439))) = box10526_15_start := by decide +kernel

def box10526_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_15_start.bind (run row10526Orientation.signs 5 0x2130a083726390633260))).map Grid.toRows)
def box10526_15_gram0_run0 : Option (Grid 12) := box10526_15_gram0_run0Rows.map Grid.ofRows
theorem box10526_15_gram0_run0_eq : (box10526_15_start.bind (run row10526Orientation.signs 5 0x2130a083726390633260)) = box10526_15_gram0_run0 := by decide +kernel

theorem box10526_15_gram0_run : box10526_15_start.bind (run row10526Orientation.signs 5 0x2130a083726390633260) = box10526_15_gram0_run0 :=
  box10526_15_gram0_run0_eq

def box10526_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_15_gram0_run0 0 0 4 7 (-115344141586572) false).map Grid.toRows)
def box10526_15_gram0_left : Option (Grid 12) := box10526_15_gram0_leftRows.map Grid.ofRows
theorem box10526_15_gram0_left_eq : splitChild? row10526Orientation.signs box10526_15_gram0_run0 0 0 4 7 (-115344141586572) false = box10526_15_gram0_left := by decide +kernel

def box10526_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_15_gram0_run0 0 0 4 7 (-115344141586572) true).map Grid.toRows)
def box10526_15_gram0_right : Option (Grid 12) := box10526_15_gram0_rightRows.map Grid.ofRows
theorem box10526_15_gram0_right_eq : splitChild? row10526Orientation.signs box10526_15_gram0_run0 0 0 4 7 (-115344141586572) true = box10526_15_gram0_right := by decide +kernel

def box10526_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_15_gram0_right.bind (run row10526Orientation.signs 21 0x403143804310403143804310403143804310403143804310403143804310403143804310403143804031))).map Grid.toRows)
def box10526_15_gram4_run0 : Option (Grid 12) := box10526_15_gram4_run0Rows.map Grid.ofRows
theorem box10526_15_gram4_run0_eq : (box10526_15_gram0_right.bind (run row10526Orientation.signs 21 0x403143804310403143804310403143804310403143804310403143804310403143804310403143804031)) = box10526_15_gram4_run0 := by decide +kernel

theorem box10526_15_gram4_run : box10526_15_gram0_right.bind (run row10526Orientation.signs 21 0x403143804310403143804310403143804310403143804310403143804310403143804310403143804031) = box10526_15_gram4_run0 :=
  box10526_15_gram4_run0_eq

def box10526_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_15_gram4_run0 0 0 3 4 (101006904872563) false).map Grid.toRows)
def box10526_15_gram4_left : Option (Grid 12) := box10526_15_gram4_leftRows.map Grid.ofRows
theorem box10526_15_gram4_left_eq : splitChild? row10526Orientation.signs box10526_15_gram4_run0 0 0 3 4 (101006904872563) false = box10526_15_gram4_left := by decide +kernel

def box10526_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_15_gram4_run0 0 0 3 4 (101006904872563) true).map Grid.toRows)
def box10526_15_gram4_right : Option (Grid 12) := box10526_15_gram4_rightRows.map Grid.ofRows
theorem box10526_15_gram4_right_eq : splitChild? row10526Orientation.signs box10526_15_gram4_run0 0 0 3 4 (101006904872563) true = box10526_15_gram4_right := by decide +kernel

def box10526_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_15_gram4_left.bind (run row10526Orientation.signs 3 0xa041a1838143))).map Grid.toRows)
def box10526_15_gram5_run0 : Option (Grid 12) := box10526_15_gram5_run0Rows.map Grid.ofRows
theorem box10526_15_gram5_run0_eq : (box10526_15_gram4_left.bind (run row10526Orientation.signs 3 0xa041a1838143)) = box10526_15_gram5_run0 := by decide +kernel

theorem box10526_15_gram5_run : box10526_15_gram4_left.bind (run row10526Orientation.signs 3 0xa041a1838143) = box10526_15_gram5_run0 :=
  box10526_15_gram5_run0_eq

def box10526_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_15_gram5_run0 0 0 4 7 (-72610256770087) false).map Grid.toRows)
def box10526_15_gram5_left : Option (Grid 12) := box10526_15_gram5_leftRows.map Grid.ofRows
theorem box10526_15_gram5_left_eq : splitChild? row10526Orientation.signs box10526_15_gram5_run0 0 0 4 7 (-72610256770087) false = box10526_15_gram5_left := by decide +kernel

def box10526_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_15_gram5_run0 0 0 4 7 (-72610256770087) true).map Grid.toRows)
def box10526_15_gram5_right : Option (Grid 12) := box10526_15_gram5_rightRows.map Grid.ofRows
theorem box10526_15_gram5_right_eq : splitChild? row10526Orientation.signs box10526_15_gram5_run0 0 0 4 7 (-72610256770087) true = box10526_15_gram5_right := by decide +kernel

def box10526_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_15_gram5_left.bind (run row10526Orientation.signs 2 0xb073b374))).map Grid.toRows)
def box10526_15_gram6_run0 : Option (Grid 12) := box10526_15_gram6_run0Rows.map Grid.ofRows
theorem box10526_15_gram6_run0_eq : (box10526_15_gram5_left.bind (run row10526Orientation.signs 2 0xb073b374)) = box10526_15_gram6_run0 := by decide +kernel

theorem box10526_15_gram6_run : box10526_15_gram5_left.bind (run row10526Orientation.signs 2 0xb073b374) = box10526_15_gram6_run0 :=
  box10526_15_gram6_run0_eq

def box10526_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_15_gram6_run0 0 0 3 4 (77154861407511) false).map Grid.toRows)
def box10526_15_gram6_left : Option (Grid 12) := box10526_15_gram6_leftRows.map Grid.ofRows
theorem box10526_15_gram6_left_eq : splitChild? row10526Orientation.signs box10526_15_gram6_run0 0 0 3 4 (77154861407511) false = box10526_15_gram6_left := by decide +kernel

def box10526_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_15_gram6_run0 0 0 3 4 (77154861407511) true).map Grid.toRows)
def box10526_15_gram6_right : Option (Grid 12) := box10526_15_gram6_rightRows.map Grid.ofRows
theorem box10526_15_gram6_right_eq : splitChild? row10526Orientation.signs box10526_15_gram6_run0 0 0 3 4 (77154861407511) true = box10526_15_gram6_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
