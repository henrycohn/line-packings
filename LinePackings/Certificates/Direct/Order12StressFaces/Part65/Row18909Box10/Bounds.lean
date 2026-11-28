module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18909 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box18909_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18909Pattern row18909Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box18909_10_start : Option (Grid 12) := box18909_10_startRows.map Grid.ofRows
theorem box18909_10_start_eq : (some (angleStart row18909Pattern row18909Cuts (207482242207841, 207851678114774))) = box18909_10_start := by decide +kernel

def box18909_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_start.bind (run row18909Orientation.signs 20 0x21303210215321303210215321303210215321303210215321309571a47132514380814021303210))).map Grid.toRows)
def box18909_10_gram0_run0 : Option (Grid 12) := box18909_10_gram0_run0Rows.map Grid.ofRows
theorem box18909_10_gram0_run0_eq : (box18909_10_start.bind (run row18909Orientation.signs 20 0x21303210215321303210215321303210215321303210215321309571a47132514380814021303210)) = box18909_10_gram0_run0 := by decide +kernel

theorem box18909_10_gram0_run : box18909_10_start.bind (run row18909Orientation.signs 20 0x21303210215321303210215321303210215321303210215321309571a47132514380814021303210) = box18909_10_gram0_run0 :=
  box18909_10_gram0_run0_eq

def box18909_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram0_run0 0 0 5 9 (65006945710788) false).map Grid.toRows)
def box18909_10_gram0_left : Option (Grid 12) := box18909_10_gram0_leftRows.map Grid.ofRows
theorem box18909_10_gram0_left_eq : splitChild? row18909Orientation.signs box18909_10_gram0_run0 0 0 5 9 (65006945710788) false = box18909_10_gram0_left := by decide +kernel

def box18909_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram0_run0 0 0 5 9 (65006945710788) true).map Grid.toRows)
def box18909_10_gram0_right : Option (Grid 12) := box18909_10_gram0_rightRows.map Grid.ofRows
theorem box18909_10_gram0_right_eq : splitChild? row18909Orientation.signs box18909_10_gram0_run0 0 0 5 9 (65006945710788) true = box18909_10_gram0_right := by decide +kernel

def box18909_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram0_left.bind (run row18909Orientation.signs 20 0x60525021823021303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box18909_10_gram1_run0 : Option (Grid 12) := box18909_10_gram1_run0Rows.map Grid.ofRows
theorem box18909_10_gram1_run0_eq : (box18909_10_gram0_left.bind (run row18909Orientation.signs 20 0x60525021823021303210215321303210215321303210215321303210215321303210215321303210)) = box18909_10_gram1_run0 := by decide +kernel

theorem box18909_10_gram1_run : box18909_10_gram0_left.bind (run row18909Orientation.signs 20 0x60525021823021303210215321303210215321303210215321303210215321303210215321303210) = box18909_10_gram1_run0 :=
  box18909_10_gram1_run0_eq

def box18909_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram1_run0 0 0 3 9 (-100639894167689) false).map Grid.toRows)
def box18909_10_gram1_left : Option (Grid 12) := box18909_10_gram1_leftRows.map Grid.ofRows
theorem box18909_10_gram1_left_eq : splitChild? row18909Orientation.signs box18909_10_gram1_run0 0 0 3 9 (-100639894167689) false = box18909_10_gram1_left := by decide +kernel

def box18909_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram1_run0 0 0 3 9 (-100639894167689) true).map Grid.toRows)
def box18909_10_gram1_right : Option (Grid 12) := box18909_10_gram1_rightRows.map Grid.ofRows
theorem box18909_10_gram1_right_eq : splitChild? row18909Orientation.signs box18909_10_gram1_run0 0 0 3 9 (-100639894167689) true = box18909_10_gram1_right := by decide +kernel

theorem box18909_10_gram21_run : box18909_10_gram1_right.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram1_right :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram1_right

def box18909_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram1_right 0 0 5 9 (-3967361084933) false).map Grid.toRows)
def box18909_10_gram21_left : Option (Grid 12) := box18909_10_gram21_leftRows.map Grid.ofRows
theorem box18909_10_gram21_left_eq : splitChild? row18909Orientation.signs box18909_10_gram1_right 0 0 5 9 (-3967361084933) false = box18909_10_gram21_left := by decide +kernel

def box18909_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram1_right 0 0 5 9 (-3967361084933) true).map Grid.toRows)
def box18909_10_gram21_right : Option (Grid 12) := box18909_10_gram21_rightRows.map Grid.ofRows
theorem box18909_10_gram21_right_eq : splitChild? row18909Orientation.signs box18909_10_gram1_right 0 0 5 9 (-3967361084933) true = box18909_10_gram21_right := by decide +kernel

def box18909_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram21_left.bind (run row18909Orientation.signs 2 0x90629253))).map Grid.toRows)
def box18909_10_gram22_run0 : Option (Grid 12) := box18909_10_gram22_run0Rows.map Grid.ofRows
theorem box18909_10_gram22_run0_eq : (box18909_10_gram21_left.bind (run row18909Orientation.signs 2 0x90629253)) = box18909_10_gram22_run0 := by decide +kernel

theorem box18909_10_gram22_run : box18909_10_gram21_left.bind (run row18909Orientation.signs 2 0x90629253) = box18909_10_gram22_run0 :=
  box18909_10_gram22_run0_eq

def box18909_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram22_run0 0 0 1 9 (64510838445930) false).map Grid.toRows)
def box18909_10_gram22_left : Option (Grid 12) := box18909_10_gram22_leftRows.map Grid.ofRows
theorem box18909_10_gram22_left_eq : splitChild? row18909Orientation.signs box18909_10_gram22_run0 0 0 1 9 (64510838445930) false = box18909_10_gram22_left := by decide +kernel

def box18909_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram22_run0 0 0 1 9 (64510838445930) true).map Grid.toRows)
def box18909_10_gram22_right : Option (Grid 12) := box18909_10_gram22_rightRows.map Grid.ofRows
theorem box18909_10_gram22_right_eq : splitChild? row18909Orientation.signs box18909_10_gram22_run0 0 0 1 9 (64510838445930) true = box18909_10_gram22_right := by decide +kernel

def box18909_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram22_left.bind (run row18909Orientation.signs 7 0x2153539143519375619454915391))).map Grid.toRows)
def box18909_10_gram23_run0 : Option (Grid 12) := box18909_10_gram23_run0Rows.map Grid.ofRows
theorem box18909_10_gram23_run0_eq : (box18909_10_gram22_left.bind (run row18909Orientation.signs 7 0x2153539143519375619454915391)) = box18909_10_gram23_run0 := by decide +kernel

theorem box18909_10_gram23_run : box18909_10_gram22_left.bind (run row18909Orientation.signs 7 0x2153539143519375619454915391) = box18909_10_gram23_run0 :=
  box18909_10_gram23_run0_eq

def box18909_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram23_run0 0 0 3 9 (-66705606569323) false).map Grid.toRows)
def box18909_10_gram23_left : Option (Grid 12) := box18909_10_gram23_leftRows.map Grid.ofRows
theorem box18909_10_gram23_left_eq : splitChild? row18909Orientation.signs box18909_10_gram23_run0 0 0 3 9 (-66705606569323) false = box18909_10_gram23_left := by decide +kernel

def box18909_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram23_run0 0 0 3 9 (-66705606569323) true).map Grid.toRows)
def box18909_10_gram23_right : Option (Grid 12) := box18909_10_gram23_rightRows.map Grid.ofRows
theorem box18909_10_gram23_right_eq : splitChild? row18909Orientation.signs box18909_10_gram23_run0 0 0 3 9 (-66705606569323) true = box18909_10_gram23_right := by decide +kernel

theorem box18909_10_gram51_run : box18909_10_gram21_right.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram21_right :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram21_right

def box18909_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram21_right 0 0 1 9 (83985919876865) false).map Grid.toRows)
def box18909_10_gram51_left : Option (Grid 12) := box18909_10_gram51_leftRows.map Grid.ofRows
theorem box18909_10_gram51_left_eq : splitChild? row18909Orientation.signs box18909_10_gram21_right 0 0 1 9 (83985919876865) false = box18909_10_gram51_left := by decide +kernel

def box18909_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram21_right 0 0 1 9 (83985919876865) true).map Grid.toRows)
def box18909_10_gram51_right : Option (Grid 12) := box18909_10_gram51_rightRows.map Grid.ofRows
theorem box18909_10_gram51_right_eq : splitChild? row18909Orientation.signs box18909_10_gram21_right 0 0 1 9 (83985919876865) true = box18909_10_gram51_right := by decide +kernel

def box18909_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram51_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
def box18909_10_gram52_run0 : Option (Grid 12) := box18909_10_gram52_run0Rows.map Grid.ofRows
theorem box18909_10_gram52_run0_eq : (box18909_10_gram51_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_10_gram52_run0 := by decide +kernel

theorem box18909_10_gram52_run : box18909_10_gram51_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_10_gram52_run0 :=
  box18909_10_gram52_run0_eq

def box18909_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram52_run0 0 0 3 9 (-62522806515970) false).map Grid.toRows)
def box18909_10_gram52_left : Option (Grid 12) := box18909_10_gram52_leftRows.map Grid.ofRows
theorem box18909_10_gram52_left_eq : splitChild? row18909Orientation.signs box18909_10_gram52_run0 0 0 3 9 (-62522806515970) false = box18909_10_gram52_left := by decide +kernel

def box18909_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram52_run0 0 0 3 9 (-62522806515970) true).map Grid.toRows)
def box18909_10_gram52_right : Option (Grid 12) := box18909_10_gram52_rightRows.map Grid.ofRows
theorem box18909_10_gram52_right_eq : splitChild? row18909Orientation.signs box18909_10_gram52_run0 0 0 3 9 (-62522806515970) true = box18909_10_gram52_right := by decide +kernel

def box18909_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram52_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
def box18909_10_gram53_run0 : Option (Grid 12) := box18909_10_gram53_run0Rows.map Grid.ofRows
theorem box18909_10_gram53_run0_eq : (box18909_10_gram52_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_10_gram53_run0 := by decide +kernel

theorem box18909_10_gram53_run : box18909_10_gram52_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_10_gram53_run0 :=
  box18909_10_gram53_run0_eq

def box18909_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram53_run0 0 0 5 9 (30519792312927) false).map Grid.toRows)
def box18909_10_gram53_left : Option (Grid 12) := box18909_10_gram53_leftRows.map Grid.ofRows
theorem box18909_10_gram53_left_eq : splitChild? row18909Orientation.signs box18909_10_gram53_run0 0 0 5 9 (30519792312927) false = box18909_10_gram53_left := by decide +kernel

def box18909_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram53_run0 0 0 5 9 (30519792312927) true).map Grid.toRows)
def box18909_10_gram53_right : Option (Grid 12) := box18909_10_gram53_rightRows.map Grid.ofRows
theorem box18909_10_gram53_right_eq : splitChild? row18909Orientation.signs box18909_10_gram53_run0 0 0 5 9 (30519792312927) true = box18909_10_gram53_right := by decide +kernel

def box18909_10_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram0_right.bind (run row18909Orientation.signs 17 0x42103210215360525021823021303210215321303210215321303210215321303210))).map Grid.toRows)
def box18909_10_gram142_run0 : Option (Grid 12) := box18909_10_gram142_run0Rows.map Grid.ofRows
theorem box18909_10_gram142_run0_eq : (box18909_10_gram0_right.bind (run row18909Orientation.signs 17 0x42103210215360525021823021303210215321303210215321303210215321303210)) = box18909_10_gram142_run0 := by decide +kernel

theorem box18909_10_gram142_run : box18909_10_gram0_right.bind (run row18909Orientation.signs 17 0x42103210215360525021823021303210215321303210215321303210215321303210) = box18909_10_gram142_run0 :=
  box18909_10_gram142_run0_eq

def box18909_10_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram142_run0 0 0 3 9 (-116128698489512) false).map Grid.toRows)
def box18909_10_gram142_left : Option (Grid 12) := box18909_10_gram142_leftRows.map Grid.ofRows
theorem box18909_10_gram142_left_eq : splitChild? row18909Orientation.signs box18909_10_gram142_run0 0 0 3 9 (-116128698489512) false = box18909_10_gram142_left := by decide +kernel

def box18909_10_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram142_run0 0 0 3 9 (-116128698489512) true).map Grid.toRows)
def box18909_10_gram142_right : Option (Grid 12) := box18909_10_gram142_rightRows.map Grid.ofRows
theorem box18909_10_gram142_right_eq : splitChild? row18909Orientation.signs box18909_10_gram142_run0 0 0 3 9 (-116128698489512) true = box18909_10_gram142_right := by decide +kernel

theorem box18909_10_gram172_run : box18909_10_gram142_right.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram142_right :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram142_right

def box18909_10_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram142_right 0 0 5 9 (131468231003864) false).map Grid.toRows)
def box18909_10_gram172_left : Option (Grid 12) := box18909_10_gram172_leftRows.map Grid.ofRows
theorem box18909_10_gram172_left_eq : splitChild? row18909Orientation.signs box18909_10_gram142_right 0 0 5 9 (131468231003864) false = box18909_10_gram172_left := by decide +kernel

def box18909_10_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram142_right 0 0 5 9 (131468231003864) true).map Grid.toRows)
def box18909_10_gram172_right : Option (Grid 12) := box18909_10_gram172_rightRows.map Grid.ofRows
theorem box18909_10_gram172_right_eq : splitChild? row18909Orientation.signs box18909_10_gram142_right 0 0 5 9 (131468231003864) true = box18909_10_gram172_right := by decide +kernel

theorem box18909_10_gram173_run : box18909_10_gram172_left.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram172_left :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram172_left

def box18909_10_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram172_left 0 0 1 9 (83985919876865) false).map Grid.toRows)
def box18909_10_gram173_left : Option (Grid 12) := box18909_10_gram173_leftRows.map Grid.ofRows
theorem box18909_10_gram173_left_eq : splitChild? row18909Orientation.signs box18909_10_gram172_left 0 0 1 9 (83985919876865) false = box18909_10_gram173_left := by decide +kernel

def box18909_10_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram172_left 0 0 1 9 (83985919876865) true).map Grid.toRows)
def box18909_10_gram173_right : Option (Grid 12) := box18909_10_gram173_rightRows.map Grid.ofRows
theorem box18909_10_gram173_right_eq : splitChild? row18909Orientation.signs box18909_10_gram172_left 0 0 1 9 (83985919876865) true = box18909_10_gram173_right := by decide +kernel

theorem box18909_10_gram174_run : box18909_10_gram173_left.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram173_left :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram173_left

def box18909_10_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram173_left 0 0 3 9 (-70267208676881) false).map Grid.toRows)
def box18909_10_gram174_left : Option (Grid 12) := box18909_10_gram174_leftRows.map Grid.ofRows
theorem box18909_10_gram174_left_eq : splitChild? row18909Orientation.signs box18909_10_gram173_left 0 0 3 9 (-70267208676881) false = box18909_10_gram174_left := by decide +kernel

def box18909_10_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram173_left 0 0 3 9 (-70267208676881) true).map Grid.toRows)
def box18909_10_gram174_right : Option (Grid 12) := box18909_10_gram174_rightRows.map Grid.ofRows
theorem box18909_10_gram174_right_eq : splitChild? row18909Orientation.signs box18909_10_gram173_left 0 0 3 9 (-70267208676881) true = box18909_10_gram174_right := by decide +kernel

def box18909_10_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram174_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
def box18909_10_gram175_run0 : Option (Grid 12) := box18909_10_gram175_run0Rows.map Grid.ofRows
theorem box18909_10_gram175_run0_eq : (box18909_10_gram174_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_10_gram175_run0 := by decide +kernel

theorem box18909_10_gram175_run : box18909_10_gram174_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_10_gram175_run0 :=
  box18909_10_gram175_run0_eq

def box18909_10_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram175_run0 0 0 5 9 (98237588357326) false).map Grid.toRows)
def box18909_10_gram175_left : Option (Grid 12) := box18909_10_gram175_leftRows.map Grid.ofRows
theorem box18909_10_gram175_left_eq : splitChild? row18909Orientation.signs box18909_10_gram175_run0 0 0 5 9 (98237588357326) false = box18909_10_gram175_left := by decide +kernel

def box18909_10_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram175_run0 0 0 5 9 (98237588357326) true).map Grid.toRows)
def box18909_10_gram175_right : Option (Grid 12) := box18909_10_gram175_rightRows.map Grid.ofRows
theorem box18909_10_gram175_right_eq : splitChild? row18909Orientation.signs box18909_10_gram175_run0 0 0 5 9 (98237588357326) true = box18909_10_gram175_right := by decide +kernel

def box18909_10_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram173_right.bind (run row18909Orientation.signs 4 0x917474919174a971))).map Grid.toRows)
def box18909_10_gram231_run0 : Option (Grid 12) := box18909_10_gram231_run0Rows.map Grid.ofRows
theorem box18909_10_gram231_run0_eq : (box18909_10_gram173_right.bind (run row18909Orientation.signs 4 0x917474919174a971)) = box18909_10_gram231_run0 := by decide +kernel

theorem box18909_10_gram231_run : box18909_10_gram173_right.bind (run row18909Orientation.signs 4 0x917474919174a971) = box18909_10_gram231_run0 :=
  box18909_10_gram231_run0_eq

def box18909_10_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram231_run0 0 0 3 9 (-70267208676881) false).map Grid.toRows)
def box18909_10_gram231_left : Option (Grid 12) := box18909_10_gram231_leftRows.map Grid.ofRows
theorem box18909_10_gram231_left_eq : splitChild? row18909Orientation.signs box18909_10_gram231_run0 0 0 3 9 (-70267208676881) false = box18909_10_gram231_left := by decide +kernel

def box18909_10_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram231_run0 0 0 3 9 (-70267208676881) true).map Grid.toRows)
def box18909_10_gram231_right : Option (Grid 12) := box18909_10_gram231_rightRows.map Grid.ofRows
theorem box18909_10_gram231_right_eq : splitChild? row18909Orientation.signs box18909_10_gram231_run0 0 0 3 9 (-70267208676881) true = box18909_10_gram231_right := by decide +kernel

theorem box18909_10_gram251_run : box18909_10_gram231_right.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram231_right :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram231_right

def box18909_10_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram231_right 0 0 5 9 (98237588357326) false).map Grid.toRows)
def box18909_10_gram251_left : Option (Grid 12) := box18909_10_gram251_leftRows.map Grid.ofRows
theorem box18909_10_gram251_left_eq : splitChild? row18909Orientation.signs box18909_10_gram231_right 0 0 5 9 (98237588357326) false = box18909_10_gram251_left := by decide +kernel

def box18909_10_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram231_right 0 0 5 9 (98237588357326) true).map Grid.toRows)
def box18909_10_gram251_right : Option (Grid 12) := box18909_10_gram251_rightRows.map Grid.ofRows
theorem box18909_10_gram251_right_eq : splitChild? row18909Orientation.signs box18909_10_gram231_right 0 0 5 9 (98237588357326) true = box18909_10_gram251_right := by decide +kernel

theorem box18909_10_gram292_run : box18909_10_gram172_right.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram172_right :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram172_right

def box18909_10_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram172_right 0 0 1 9 (83985919876865) false).map Grid.toRows)
def box18909_10_gram292_left : Option (Grid 12) := box18909_10_gram292_leftRows.map Grid.ofRows
theorem box18909_10_gram292_left_eq : splitChild? row18909Orientation.signs box18909_10_gram172_right 0 0 1 9 (83985919876865) false = box18909_10_gram292_left := by decide +kernel

def box18909_10_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram172_right 0 0 1 9 (83985919876865) true).map Grid.toRows)
def box18909_10_gram292_right : Option (Grid 12) := box18909_10_gram292_rightRows.map Grid.ofRows
theorem box18909_10_gram292_right_eq : splitChild? row18909Orientation.signs box18909_10_gram172_right 0 0 1 9 (83985919876865) true = box18909_10_gram292_right := by decide +kernel

def box18909_10_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram292_right.bind (run row18909Orientation.signs 5 0x91747491917474919174))).map Grid.toRows)
def box18909_10_gram302_run0 : Option (Grid 12) := box18909_10_gram302_run0Rows.map Grid.ofRows
theorem box18909_10_gram302_run0_eq : (box18909_10_gram292_right.bind (run row18909Orientation.signs 5 0x91747491917474919174)) = box18909_10_gram302_run0 := by decide +kernel

theorem box18909_10_gram302_run : box18909_10_gram292_right.bind (run row18909Orientation.signs 5 0x91747491917474919174) = box18909_10_gram302_run0 :=
  box18909_10_gram302_run0_eq

def box18909_10_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram302_run0 0 0 3 9 (-70267208676881) false).map Grid.toRows)
def box18909_10_gram302_left : Option (Grid 12) := box18909_10_gram302_leftRows.map Grid.ofRows
theorem box18909_10_gram302_left_eq : splitChild? row18909Orientation.signs box18909_10_gram302_run0 0 0 3 9 (-70267208676881) false = box18909_10_gram302_left := by decide +kernel

def box18909_10_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram302_run0 0 0 3 9 (-70267208676881) true).map Grid.toRows)
def box18909_10_gram302_right : Option (Grid 12) := box18909_10_gram302_rightRows.map Grid.ofRows
theorem box18909_10_gram302_right_eq : splitChild? row18909Orientation.signs box18909_10_gram302_run0 0 0 3 9 (-70267208676881) true = box18909_10_gram302_right := by decide +kernel

def box18909_10_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram302_right.bind (run row18909Orientation.signs 1 0x9532))).map Grid.toRows)
def box18909_10_gram316_run0 : Option (Grid 12) := box18909_10_gram316_run0Rows.map Grid.ofRows
theorem box18909_10_gram316_run0_eq : (box18909_10_gram302_right.bind (run row18909Orientation.signs 1 0x9532)) = box18909_10_gram316_run0 := by decide +kernel

theorem box18909_10_gram316_run : box18909_10_gram302_right.bind (run row18909Orientation.signs 1 0x9532) = box18909_10_gram316_run0 :=
  box18909_10_gram316_run0_eq

def box18909_10_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram316_run0 0 0 5 9 (161963907643592) false).map Grid.toRows)
def box18909_10_gram316_left : Option (Grid 12) := box18909_10_gram316_leftRows.map Grid.ofRows
theorem box18909_10_gram316_left_eq : splitChild? row18909Orientation.signs box18909_10_gram316_run0 0 0 5 9 (161963907643592) false = box18909_10_gram316_left := by decide +kernel

def box18909_10_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram316_run0 0 0 5 9 (161963907643592) true).map Grid.toRows)
def box18909_10_gram316_right : Option (Grid 12) := box18909_10_gram316_rightRows.map Grid.ofRows
theorem box18909_10_gram316_right_eq : splitChild? row18909Orientation.signs box18909_10_gram316_run0 0 0 5 9 (161963907643592) true = box18909_10_gram316_right := by decide +kernel

def box18909_10_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram316_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
def box18909_10_gram317_run0 : Option (Grid 12) := box18909_10_gram317_run0Rows.map Grid.ofRows
theorem box18909_10_gram317_run0_eq : (box18909_10_gram316_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_10_gram317_run0 := by decide +kernel

theorem box18909_10_gram317_run : box18909_10_gram316_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_10_gram317_run0 :=
  box18909_10_gram317_run0_eq

def box18909_10_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram317_run0 0 0 1 9 (111310876229380) false).map Grid.toRows)
def box18909_10_gram317_left : Option (Grid 12) := box18909_10_gram317_leftRows.map Grid.ofRows
theorem box18909_10_gram317_left_eq : splitChild? row18909Orientation.signs box18909_10_gram317_run0 0 0 1 9 (111310876229380) false = box18909_10_gram317_left := by decide +kernel

def box18909_10_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram317_run0 0 0 1 9 (111310876229380) true).map Grid.toRows)
def box18909_10_gram317_right : Option (Grid 12) := box18909_10_gram317_rightRows.map Grid.ofRows
theorem box18909_10_gram317_right_eq : splitChild? row18909Orientation.signs box18909_10_gram317_run0 0 0 1 9 (111310876229380) true = box18909_10_gram317_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
