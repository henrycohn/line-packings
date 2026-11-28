module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27136 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27136_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27136Pattern row27136Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box27136_11_start : Option (Grid 12) := box27136_11_startRows.map Grid.ofRows
theorem box27136_11_start_eq : (some (angleStart row27136Pattern row27136Cuts (207851678114774, 208221114021707))) = box27136_11_start := by decide +kernel

def box27136_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_start.bind (run row27136Orientation.signs 15 0x2130321021303210927676922130321042979276719454a3a04384919041))).map Grid.toRows)
def box27136_11_gram0_run0 : Option (Grid 12) := box27136_11_gram0_run0Rows.map Grid.ofRows
theorem box27136_11_gram0_run0_eq : (box27136_11_start.bind (run row27136Orientation.signs 15 0x2130321021303210927676922130321042979276719454a3a04384919041)) = box27136_11_gram0_run0 := by decide +kernel

theorem box27136_11_gram0_run : box27136_11_start.bind (run row27136Orientation.signs 15 0x2130321021303210927676922130321042979276719454a3a04384919041) = box27136_11_gram0_run0 :=
  box27136_11_gram0_run0_eq

def box27136_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram0_run0 0 0 3 7 (118922601472234) false).map Grid.toRows)
def box27136_11_gram0_left : Option (Grid 12) := box27136_11_gram0_leftRows.map Grid.ofRows
theorem box27136_11_gram0_left_eq : splitChild? row27136Orientation.signs box27136_11_gram0_run0 0 0 3 7 (118922601472234) false = box27136_11_gram0_left := by decide +kernel

def box27136_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram0_run0 0 0 3 7 (118922601472234) true).map Grid.toRows)
def box27136_11_gram0_right : Option (Grid 12) := box27136_11_gram0_rightRows.map Grid.ofRows
theorem box27136_11_gram0_right_eq : splitChild? row27136Orientation.signs box27136_11_gram0_run0 0 0 3 7 (118922601472234) true = box27136_11_gram0_right := by decide +kernel

theorem box27136_11_gram26_run : box27136_11_gram0_right.bind (run row27136Orientation.signs 0 0x0) = box27136_11_gram0_right :=
  run_from_zero row27136Orientation.signs 0 box27136_11_gram0_right

def box27136_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram0_right 0 0 4 7 (-82689905567842) false).map Grid.toRows)
def box27136_11_gram26_left : Option (Grid 12) := box27136_11_gram26_leftRows.map Grid.ofRows
theorem box27136_11_gram26_left_eq : splitChild? row27136Orientation.signs box27136_11_gram0_right 0 0 4 7 (-82689905567842) false = box27136_11_gram26_left := by decide +kernel

def box27136_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram0_right 0 0 4 7 (-82689905567842) true).map Grid.toRows)
def box27136_11_gram26_right : Option (Grid 12) := box27136_11_gram26_rightRows.map Grid.ofRows
theorem box27136_11_gram26_right_eq : splitChild? row27136Orientation.signs box27136_11_gram0_right 0 0 4 7 (-82689905567842) true = box27136_11_gram26_right := by decide +kernel

theorem box27136_11_gram28_run : box27136_11_gram26_right.bind (run row27136Orientation.signs 0 0x0) = box27136_11_gram26_right :=
  run_from_zero row27136Orientation.signs 0 box27136_11_gram26_right

def box27136_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram26_right 0 0 3 7 (163571857746970) false).map Grid.toRows)
def box27136_11_gram28_left : Option (Grid 12) := box27136_11_gram28_leftRows.map Grid.ofRows
theorem box27136_11_gram28_left_eq : splitChild? row27136Orientation.signs box27136_11_gram26_right 0 0 3 7 (163571857746970) false = box27136_11_gram28_left := by decide +kernel

def box27136_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram26_right 0 0 3 7 (163571857746970) true).map Grid.toRows)
def box27136_11_gram28_right : Option (Grid 12) := box27136_11_gram28_rightRows.map Grid.ofRows
theorem box27136_11_gram28_right_eq : splitChild? row27136Orientation.signs box27136_11_gram26_right 0 0 3 7 (163571857746970) true = box27136_11_gram28_right := by decide +kernel

theorem box27136_11_gram29_run : box27136_11_gram28_left.bind (run row27136Orientation.signs 0 0x0) = box27136_11_gram28_left :=
  run_from_zero row27136Orientation.signs 0 box27136_11_gram28_left

def box27136_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram28_left 0 0 4 7 (-54092937986470) false).map Grid.toRows)
def box27136_11_gram29_left : Option (Grid 12) := box27136_11_gram29_leftRows.map Grid.ofRows
theorem box27136_11_gram29_left_eq : splitChild? row27136Orientation.signs box27136_11_gram28_left 0 0 4 7 (-54092937986470) false = box27136_11_gram29_left := by decide +kernel

def box27136_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram28_left 0 0 4 7 (-54092937986470) true).map Grid.toRows)
def box27136_11_gram29_right : Option (Grid 12) := box27136_11_gram29_rightRows.map Grid.ofRows
theorem box27136_11_gram29_right_eq : splitChild? row27136Orientation.signs box27136_11_gram28_left 0 0 4 7 (-54092937986470) true = box27136_11_gram29_right := by decide +kernel

theorem box27136_11_gram59_run : box27136_11_gram29_right.bind (run row27136Orientation.signs 0 0x0) = box27136_11_gram29_right :=
  run_from_zero row27136Orientation.signs 0 box27136_11_gram29_right

def box27136_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram29_right 0 0 3 7 (141247229609602) false).map Grid.toRows)
def box27136_11_gram59_left : Option (Grid 12) := box27136_11_gram59_leftRows.map Grid.ofRows
theorem box27136_11_gram59_left_eq : splitChild? row27136Orientation.signs box27136_11_gram29_right 0 0 3 7 (141247229609602) false = box27136_11_gram59_left := by decide +kernel

def box27136_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram29_right 0 0 3 7 (141247229609602) true).map Grid.toRows)
def box27136_11_gram59_right : Option (Grid 12) := box27136_11_gram59_rightRows.map Grid.ofRows
theorem box27136_11_gram59_right_eq : splitChild? row27136Orientation.signs box27136_11_gram29_right 0 0 3 7 (141247229609602) true = box27136_11_gram59_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
