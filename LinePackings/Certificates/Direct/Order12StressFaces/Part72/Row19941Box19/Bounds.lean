module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19941 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19941_19_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19941Pattern row19941Cuts (207297524254374, 207482242207841)))).map Grid.toRows)
def box19941_19_start : Option (Grid 12) := box19941_19_startRows.map Grid.ofRows
theorem box19941_19_start_eq : (some (angleStart row19941Pattern row19941Cuts (207297524254374, 207482242207841))) = box19941_19_start := by decide +kernel

def box19941_19_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_start.bind (run row19941Orientation.signs 14 0x21303210215332102153213032102153321021533251753121303210))).map Grid.toRows)
def box19941_19_gram0_run0 : Option (Grid 12) := box19941_19_gram0_run0Rows.map Grid.ofRows
theorem box19941_19_gram0_run0_eq : (box19941_19_start.bind (run row19941Orientation.signs 14 0x21303210215332102153213032102153321021533251753121303210)) = box19941_19_gram0_run0 := by decide +kernel

theorem box19941_19_gram0_run : box19941_19_start.bind (run row19941Orientation.signs 14 0x21303210215332102153213032102153321021533251753121303210) = box19941_19_gram0_run0 :=
  box19941_19_gram0_run0_eq

def box19941_19_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram0_run0 0 0 1 11 (115671781314304) false).map Grid.toRows)
def box19941_19_gram0_left : Option (Grid 12) := box19941_19_gram0_leftRows.map Grid.ofRows
theorem box19941_19_gram0_left_eq : splitChild? row19941Orientation.signs box19941_19_gram0_run0 0 0 1 11 (115671781314304) false = box19941_19_gram0_left := by decide +kernel

def box19941_19_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram0_run0 0 0 1 11 (115671781314304) true).map Grid.toRows)
def box19941_19_gram0_right : Option (Grid 12) := box19941_19_gram0_rightRows.map Grid.ofRows
theorem box19941_19_gram0_right_eq : splitChild? row19941Orientation.signs box19941_19_gram0_run0 0 0 1 11 (115671781314304) true = box19941_19_gram0_right := by decide +kernel

def box19941_19_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram0_left.bind (run row19941Orientation.signs 31 0x6120725375326032657182306320612032106153215360326320421032106052502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box19941_19_gram1_run0 : Option (Grid 12) := box19941_19_gram1_run0Rows.map Grid.ofRows
theorem box19941_19_gram1_run0_eq : (box19941_19_gram0_left.bind (run row19941Orientation.signs 31 0x6120725375326032657182306320612032106153215360326320421032106052502121303210215321303210215321303210215321303210215321303210)) = box19941_19_gram1_run0 := by decide +kernel

theorem box19941_19_gram1_run : box19941_19_gram0_left.bind (run row19941Orientation.signs 31 0x6120725375326032657182306320612032106153215360326320421032106052502121303210215321303210215321303210215321303210215321303210) = box19941_19_gram1_run0 :=
  box19941_19_gram1_run0_eq

def box19941_19_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram1_run0 0 0 3 11 (-115671781314305) false).map Grid.toRows)
def box19941_19_gram1_left : Option (Grid 12) := box19941_19_gram1_leftRows.map Grid.ofRows
theorem box19941_19_gram1_left_eq : splitChild? row19941Orientation.signs box19941_19_gram1_run0 0 0 3 11 (-115671781314305) false = box19941_19_gram1_left := by decide +kernel

def box19941_19_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram1_run0 0 0 3 11 (-115671781314305) true).map Grid.toRows)
def box19941_19_gram1_right : Option (Grid 12) := box19941_19_gram1_rightRows.map Grid.ofRows
theorem box19941_19_gram1_right_eq : splitChild? row19941Orientation.signs box19941_19_gram1_run0 0 0 3 11 (-115671781314305) true = box19941_19_gram1_right := by decide +kernel

def box19941_19_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram1_left.bind (run row19941Orientation.signs 1 0x93b8))).map Grid.toRows)
def box19941_19_gram2_run0 : Option (Grid 12) := box19941_19_gram2_run0Rows.map Grid.ofRows
theorem box19941_19_gram2_run0_eq : (box19941_19_gram1_left.bind (run row19941Orientation.signs 1 0x93b8)) = box19941_19_gram2_run0 := by decide +kernel

theorem box19941_19_gram2_run : box19941_19_gram1_left.bind (run row19941Orientation.signs 1 0x93b8) = box19941_19_gram2_run0 :=
  box19941_19_gram2_run0_eq

def box19941_19_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram2_run0 0 0 4 11 (115671781314304) false).map Grid.toRows)
def box19941_19_gram2_left : Option (Grid 12) := box19941_19_gram2_leftRows.map Grid.ofRows
theorem box19941_19_gram2_left_eq : splitChild? row19941Orientation.signs box19941_19_gram2_run0 0 0 4 11 (115671781314304) false = box19941_19_gram2_left := by decide +kernel

def box19941_19_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram2_run0 0 0 4 11 (115671781314304) true).map Grid.toRows)
def box19941_19_gram2_right : Option (Grid 12) := box19941_19_gram2_rightRows.map Grid.ofRows
theorem box19941_19_gram2_right_eq : splitChild? row19941Orientation.signs box19941_19_gram2_run0 0 0 4 11 (115671781314304) true = box19941_19_gram2_right := by decide +kernel

theorem box19941_19_gram3_run : box19941_19_gram2_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram2_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram2_left

def box19941_19_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram2_left 0 0 1 11 (69766550867536) false).map Grid.toRows)
def box19941_19_gram3_left : Option (Grid 12) := box19941_19_gram3_leftRows.map Grid.ofRows
theorem box19941_19_gram3_left_eq : splitChild? row19941Orientation.signs box19941_19_gram2_left 0 0 1 11 (69766550867536) false = box19941_19_gram3_left := by decide +kernel

def box19941_19_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram2_left 0 0 1 11 (69766550867536) true).map Grid.toRows)
def box19941_19_gram3_right : Option (Grid 12) := box19941_19_gram3_rightRows.map Grid.ofRows
theorem box19941_19_gram3_right_eq : splitChild? row19941Orientation.signs box19941_19_gram2_left 0 0 1 11 (69766550867536) true = box19941_19_gram3_right := by decide +kernel

theorem box19941_19_gram4_run : box19941_19_gram3_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram3_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram3_left

def box19941_19_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram3_left 0 0 3 11 (-161577011761073) false).map Grid.toRows)
def box19941_19_gram4_left : Option (Grid 12) := box19941_19_gram4_leftRows.map Grid.ofRows
theorem box19941_19_gram4_left_eq : splitChild? row19941Orientation.signs box19941_19_gram3_left 0 0 3 11 (-161577011761073) false = box19941_19_gram4_left := by decide +kernel

def box19941_19_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram3_left 0 0 3 11 (-161577011761073) true).map Grid.toRows)
def box19941_19_gram4_right : Option (Grid 12) := box19941_19_gram4_rightRows.map Grid.ofRows
theorem box19941_19_gram4_right_eq : splitChild? row19941Orientation.signs box19941_19_gram3_left 0 0 3 11 (-161577011761073) true = box19941_19_gram4_right := by decide +kernel

theorem box19941_19_gram10_run : box19941_19_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram4_right

def box19941_19_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram4_right 0 0 4 11 (69766550867536) false).map Grid.toRows)
def box19941_19_gram10_left : Option (Grid 12) := box19941_19_gram10_leftRows.map Grid.ofRows
theorem box19941_19_gram10_left_eq : splitChild? row19941Orientation.signs box19941_19_gram4_right 0 0 4 11 (69766550867536) false = box19941_19_gram10_left := by decide +kernel

def box19941_19_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram4_right 0 0 4 11 (69766550867536) true).map Grid.toRows)
def box19941_19_gram10_right : Option (Grid 12) := box19941_19_gram10_rightRows.map Grid.ofRows
theorem box19941_19_gram10_right_eq : splitChild? row19941Orientation.signs box19941_19_gram4_right 0 0 4 11 (69766550867536) true = box19941_19_gram10_right := by decide +kernel

theorem box19941_19_gram11_run : box19941_19_gram10_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram10_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram10_left

def box19941_19_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram10_left 0 0 1 11 (46813935644152) false).map Grid.toRows)
def box19941_19_gram11_left : Option (Grid 12) := box19941_19_gram11_leftRows.map Grid.ofRows
theorem box19941_19_gram11_left_eq : splitChild? row19941Orientation.signs box19941_19_gram10_left 0 0 1 11 (46813935644152) false = box19941_19_gram11_left := by decide +kernel

def box19941_19_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram10_left 0 0 1 11 (46813935644152) true).map Grid.toRows)
def box19941_19_gram11_right : Option (Grid 12) := box19941_19_gram11_rightRows.map Grid.ofRows
theorem box19941_19_gram11_right_eq : splitChild? row19941Orientation.signs box19941_19_gram10_left 0 0 1 11 (46813935644152) true = box19941_19_gram11_right := by decide +kernel

def box19941_19_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram11_left.bind (run row19941Orientation.signs 2 0xb052b251))).map Grid.toRows)
def box19941_19_gram12_run0 : Option (Grid 12) := box19941_19_gram12_run0Rows.map Grid.ofRows
theorem box19941_19_gram12_run0_eq : (box19941_19_gram11_left.bind (run row19941Orientation.signs 2 0xb052b251)) = box19941_19_gram12_run0 := by decide +kernel

theorem box19941_19_gram12_run : box19941_19_gram11_left.bind (run row19941Orientation.signs 2 0xb052b251) = box19941_19_gram12_run0 :=
  box19941_19_gram12_run0_eq

def box19941_19_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram12_run0 0 0 3 11 (-138624396537689) false).map Grid.toRows)
def box19941_19_gram12_left : Option (Grid 12) := box19941_19_gram12_leftRows.map Grid.ofRows
theorem box19941_19_gram12_left_eq : splitChild? row19941Orientation.signs box19941_19_gram12_run0 0 0 3 11 (-138624396537689) false = box19941_19_gram12_left := by decide +kernel

def box19941_19_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram12_run0 0 0 3 11 (-138624396537689) true).map Grid.toRows)
def box19941_19_gram12_right : Option (Grid 12) := box19941_19_gram12_rightRows.map Grid.ofRows
theorem box19941_19_gram12_right_eq : splitChild? row19941Orientation.signs box19941_19_gram12_run0 0 0 3 11 (-138624396537689) true = box19941_19_gram12_right := by decide +kernel

theorem box19941_19_gram45_run : box19941_19_gram11_right.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram11_right :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram11_right

def box19941_19_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram11_right 0 0 3 11 (-138624396537689) false).map Grid.toRows)
def box19941_19_gram45_left : Option (Grid 12) := box19941_19_gram45_leftRows.map Grid.ofRows
theorem box19941_19_gram45_left_eq : splitChild? row19941Orientation.signs box19941_19_gram11_right 0 0 3 11 (-138624396537689) false = box19941_19_gram45_left := by decide +kernel

def box19941_19_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram11_right 0 0 3 11 (-138624396537689) true).map Grid.toRows)
def box19941_19_gram45_right : Option (Grid 12) := box19941_19_gram45_rightRows.map Grid.ofRows
theorem box19941_19_gram45_right_eq : splitChild? row19941Orientation.signs box19941_19_gram11_right 0 0 3 11 (-138624396537689) true = box19941_19_gram45_right := by decide +kernel

def box19941_19_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram3_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
def box19941_19_gram113_run0 : Option (Grid 12) := box19941_19_gram113_run0Rows.map Grid.ofRows
theorem box19941_19_gram113_run0_eq : (box19941_19_gram3_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_19_gram113_run0 := by decide +kernel

theorem box19941_19_gram113_run : box19941_19_gram3_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_19_gram113_run0 :=
  box19941_19_gram113_run0_eq

def box19941_19_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram113_run0 0 0 4 11 (69766550867536) false).map Grid.toRows)
def box19941_19_gram113_left : Option (Grid 12) := box19941_19_gram113_leftRows.map Grid.ofRows
theorem box19941_19_gram113_left_eq : splitChild? row19941Orientation.signs box19941_19_gram113_run0 0 0 4 11 (69766550867536) false = box19941_19_gram113_left := by decide +kernel

def box19941_19_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram113_run0 0 0 4 11 (69766550867536) true).map Grid.toRows)
def box19941_19_gram113_right : Option (Grid 12) := box19941_19_gram113_rightRows.map Grid.ofRows
theorem box19941_19_gram113_right_eq : splitChild? row19941Orientation.signs box19941_19_gram113_run0 0 0 4 11 (69766550867536) true = box19941_19_gram113_right := by decide +kernel

theorem box19941_19_gram114_run : box19941_19_gram113_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram113_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram113_left

def box19941_19_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram113_left 0 0 1 11 (92719166090920) false).map Grid.toRows)
def box19941_19_gram114_left : Option (Grid 12) := box19941_19_gram114_leftRows.map Grid.ofRows
theorem box19941_19_gram114_left_eq : splitChild? row19941Orientation.signs box19941_19_gram113_left 0 0 1 11 (92719166090920) false = box19941_19_gram114_left := by decide +kernel

def box19941_19_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram113_left 0 0 1 11 (92719166090920) true).map Grid.toRows)
def box19941_19_gram114_right : Option (Grid 12) := box19941_19_gram114_rightRows.map Grid.ofRows
theorem box19941_19_gram114_right_eq : splitChild? row19941Orientation.signs box19941_19_gram113_left 0 0 1 11 (92719166090920) true = box19941_19_gram114_right := by decide +kernel

def box19941_19_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram114_left.bind (run row19941Orientation.signs 1 0xb652))).map Grid.toRows)
def box19941_19_gram115_run0 : Option (Grid 12) := box19941_19_gram115_run0Rows.map Grid.ofRows
theorem box19941_19_gram115_run0_eq : (box19941_19_gram114_left.bind (run row19941Orientation.signs 1 0xb652)) = box19941_19_gram115_run0 := by decide +kernel

theorem box19941_19_gram115_run : box19941_19_gram114_left.bind (run row19941Orientation.signs 1 0xb652) = box19941_19_gram115_run0 :=
  box19941_19_gram115_run0_eq

def box19941_19_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram115_run0 0 0 4 11 (46813935644152) false).map Grid.toRows)
def box19941_19_gram115_left : Option (Grid 12) := box19941_19_gram115_leftRows.map Grid.ofRows
theorem box19941_19_gram115_left_eq : splitChild? row19941Orientation.signs box19941_19_gram115_run0 0 0 4 11 (46813935644152) false = box19941_19_gram115_left := by decide +kernel

def box19941_19_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram115_run0 0 0 4 11 (46813935644152) true).map Grid.toRows)
def box19941_19_gram115_right : Option (Grid 12) := box19941_19_gram115_rightRows.map Grid.ofRows
theorem box19941_19_gram115_right_eq : splitChild? row19941Orientation.signs box19941_19_gram115_run0 0 0 4 11 (46813935644152) true = box19941_19_gram115_right := by decide +kernel

def box19941_19_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram1_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
def box19941_19_gram159_run0 : Option (Grid 12) := box19941_19_gram159_run0Rows.map Grid.ofRows
theorem box19941_19_gram159_run0_eq : (box19941_19_gram1_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_19_gram159_run0 := by decide +kernel

theorem box19941_19_gram159_run : box19941_19_gram1_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_19_gram159_run0 :=
  box19941_19_gram159_run0_eq

def box19941_19_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram159_run0 0 0 4 11 (115671781314304) false).map Grid.toRows)
def box19941_19_gram159_left : Option (Grid 12) := box19941_19_gram159_leftRows.map Grid.ofRows
theorem box19941_19_gram159_left_eq : splitChild? row19941Orientation.signs box19941_19_gram159_run0 0 0 4 11 (115671781314304) false = box19941_19_gram159_left := by decide +kernel

def box19941_19_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram159_run0 0 0 4 11 (115671781314304) true).map Grid.toRows)
def box19941_19_gram159_right : Option (Grid 12) := box19941_19_gram159_rightRows.map Grid.ofRows
theorem box19941_19_gram159_right_eq : splitChild? row19941Orientation.signs box19941_19_gram159_run0 0 0 4 11 (115671781314304) true = box19941_19_gram159_right := by decide +kernel

theorem box19941_19_gram160_run : box19941_19_gram159_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram159_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram159_left

def box19941_19_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram159_left 0 0 3 11 (-69766550867537) false).map Grid.toRows)
def box19941_19_gram160_left : Option (Grid 12) := box19941_19_gram160_leftRows.map Grid.ofRows
theorem box19941_19_gram160_left_eq : splitChild? row19941Orientation.signs box19941_19_gram159_left 0 0 3 11 (-69766550867537) false = box19941_19_gram160_left := by decide +kernel

def box19941_19_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram159_left 0 0 3 11 (-69766550867537) true).map Grid.toRows)
def box19941_19_gram160_right : Option (Grid 12) := box19941_19_gram160_rightRows.map Grid.ofRows
theorem box19941_19_gram160_right_eq : splitChild? row19941Orientation.signs box19941_19_gram159_left 0 0 3 11 (-69766550867537) true = box19941_19_gram160_right := by decide +kernel

theorem box19941_19_gram161_run : box19941_19_gram160_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram160_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram160_left

def box19941_19_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram160_left 0 0 1 11 (69766550867536) false).map Grid.toRows)
def box19941_19_gram161_left : Option (Grid 12) := box19941_19_gram161_leftRows.map Grid.ofRows
theorem box19941_19_gram161_left_eq : splitChild? row19941Orientation.signs box19941_19_gram160_left 0 0 1 11 (69766550867536) false = box19941_19_gram161_left := by decide +kernel

def box19941_19_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram160_left 0 0 1 11 (69766550867536) true).map Grid.toRows)
def box19941_19_gram161_right : Option (Grid 12) := box19941_19_gram161_rightRows.map Grid.ofRows
theorem box19941_19_gram161_right_eq : splitChild? row19941Orientation.signs box19941_19_gram160_left 0 0 1 11 (69766550867536) true = box19941_19_gram161_right := by decide +kernel

theorem box19941_19_gram195_run : box19941_19_gram161_right.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram161_right :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram161_right

def box19941_19_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram161_right 0 0 4 11 (69766550867536) false).map Grid.toRows)
def box19941_19_gram195_left : Option (Grid 12) := box19941_19_gram195_leftRows.map Grid.ofRows
theorem box19941_19_gram195_left_eq : splitChild? row19941Orientation.signs box19941_19_gram161_right 0 0 4 11 (69766550867536) false = box19941_19_gram195_left := by decide +kernel

def box19941_19_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram161_right 0 0 4 11 (69766550867536) true).map Grid.toRows)
def box19941_19_gram195_right : Option (Grid 12) := box19941_19_gram195_rightRows.map Grid.ofRows
theorem box19941_19_gram195_right_eq : splitChild? row19941Orientation.signs box19941_19_gram161_right 0 0 4 11 (69766550867536) true = box19941_19_gram195_right := by decide +kernel

theorem box19941_19_gram196_run : box19941_19_gram195_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram195_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram195_left

def box19941_19_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram195_left 0 0 1 11 (92719166090920) false).map Grid.toRows)
def box19941_19_gram196_left : Option (Grid 12) := box19941_19_gram196_leftRows.map Grid.ofRows
theorem box19941_19_gram196_left_eq : splitChild? row19941Orientation.signs box19941_19_gram195_left 0 0 1 11 (92719166090920) false = box19941_19_gram196_left := by decide +kernel

def box19941_19_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram195_left 0 0 1 11 (92719166090920) true).map Grid.toRows)
def box19941_19_gram196_right : Option (Grid 12) := box19941_19_gram196_rightRows.map Grid.ofRows
theorem box19941_19_gram196_right_eq : splitChild? row19941Orientation.signs box19941_19_gram195_left 0 0 1 11 (92719166090920) true = box19941_19_gram196_right := by decide +kernel

def box19941_19_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram0_right.bind (run row19941Orientation.signs 29 0x612060326571b251612032106153215360527532603250212130632032102153213032102153321021536052213032102153b351502121303210))).map Grid.toRows)
def box19941_19_gram278_run0 : Option (Grid 12) := box19941_19_gram278_run0Rows.map Grid.ofRows
theorem box19941_19_gram278_run0_eq : (box19941_19_gram0_right.bind (run row19941Orientation.signs 29 0x612060326571b251612032106153215360527532603250212130632032102153213032102153321021536052213032102153b351502121303210)) = box19941_19_gram278_run0 := by decide +kernel

theorem box19941_19_gram278_run : box19941_19_gram0_right.bind (run row19941Orientation.signs 29 0x612060326571b251612032106153215360527532603250212130632032102153213032102153321021536052213032102153b351502121303210) = box19941_19_gram278_run0 :=
  box19941_19_gram278_run0_eq

def box19941_19_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram278_run0 0 0 4 11 (115671781314304) false).map Grid.toRows)
def box19941_19_gram278_left : Option (Grid 12) := box19941_19_gram278_leftRows.map Grid.ofRows
theorem box19941_19_gram278_left_eq : splitChild? row19941Orientation.signs box19941_19_gram278_run0 0 0 4 11 (115671781314304) false = box19941_19_gram278_left := by decide +kernel

def box19941_19_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram278_run0 0 0 4 11 (115671781314304) true).map Grid.toRows)
def box19941_19_gram278_right : Option (Grid 12) := box19941_19_gram278_rightRows.map Grid.ofRows
theorem box19941_19_gram278_right_eq : splitChild? row19941Orientation.signs box19941_19_gram278_run0 0 0 4 11 (115671781314304) true = box19941_19_gram278_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
