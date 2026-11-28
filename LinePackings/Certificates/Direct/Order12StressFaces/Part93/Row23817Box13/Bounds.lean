module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23817 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23817_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23817Pattern row23817Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box23817_13_start : Option (Grid 12) := box23817_13_startRows.map Grid.ofRows
theorem box23817_13_start_eq : (some (angleStart row23817Pattern row23817Cuts (208590549928640, 208959985835573))) = box23817_13_start := by decide +kernel

def box23817_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_13_start.bind (run row23817Orientation.signs 1 0xb062))).map Grid.toRows)
def box23817_13_gram0_run0 : Option (Grid 12) := box23817_13_gram0_run0Rows.map Grid.ofRows
theorem box23817_13_gram0_run0_eq : (box23817_13_start.bind (run row23817Orientation.signs 1 0xb062)) = box23817_13_gram0_run0 := by decide +kernel

theorem box23817_13_gram0_run : box23817_13_start.bind (run row23817Orientation.signs 1 0xb062) = box23817_13_gram0_run0 :=
  box23817_13_gram0_run0_eq

def box23817_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_13_gram0_run0 0 0 0 7 (136427287075193) false).map Grid.toRows)
def box23817_13_gram0_left : Option (Grid 12) := box23817_13_gram0_leftRows.map Grid.ofRows
theorem box23817_13_gram0_left_eq : splitChild? row23817Orientation.signs box23817_13_gram0_run0 0 0 0 7 (136427287075193) false = box23817_13_gram0_left := by decide +kernel

def box23817_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_13_gram0_run0 0 0 0 7 (136427287075193) true).map Grid.toRows)
def box23817_13_gram0_right : Option (Grid 12) := box23817_13_gram0_rightRows.map Grid.ofRows
theorem box23817_13_gram0_right_eq : splitChild? row23817Orientation.signs box23817_13_gram0_run0 0 0 0 7 (136427287075193) true = box23817_13_gram0_right := by decide +kernel

theorem box23817_13_gram12_run : box23817_13_gram0_right.bind (run row23817Orientation.signs 0 0x0) = box23817_13_gram0_right :=
  run_from_zero row23817Orientation.signs 0 box23817_13_gram0_right

def box23817_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_13_gram0_right 0 0 0 7 (172693636455383) false).map Grid.toRows)
def box23817_13_gram12_left : Option (Grid 12) := box23817_13_gram12_leftRows.map Grid.ofRows
theorem box23817_13_gram12_left_eq : splitChild? row23817Orientation.signs box23817_13_gram0_right 0 0 0 7 (172693636455383) false = box23817_13_gram12_left := by decide +kernel

def box23817_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_13_gram0_right 0 0 0 7 (172693636455383) true).map Grid.toRows)
def box23817_13_gram12_right : Option (Grid 12) := box23817_13_gram12_rightRows.map Grid.ofRows
theorem box23817_13_gram12_right_eq : splitChild? row23817Orientation.signs box23817_13_gram0_right 0 0 0 7 (172693636455383) true = box23817_13_gram12_right := by decide +kernel

theorem box23817_13_gram13_run : box23817_13_gram12_left.bind (run row23817Orientation.signs 0 0x0) = box23817_13_gram12_left :=
  run_from_zero row23817Orientation.signs 0 box23817_13_gram12_left

def box23817_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_13_gram12_left 0 0 1 2 (87798559141347) false).map Grid.toRows)
def box23817_13_gram13_left : Option (Grid 12) := box23817_13_gram13_leftRows.map Grid.ofRows
theorem box23817_13_gram13_left_eq : splitChild? row23817Orientation.signs box23817_13_gram12_left 0 0 1 2 (87798559141347) false = box23817_13_gram13_left := by decide +kernel

def box23817_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_13_gram12_left 0 0 1 2 (87798559141347) true).map Grid.toRows)
def box23817_13_gram13_right : Option (Grid 12) := box23817_13_gram13_rightRows.map Grid.ofRows
theorem box23817_13_gram13_right_eq : splitChild? row23817Orientation.signs box23817_13_gram12_left 0 0 1 2 (87798559141347) true = box23817_13_gram13_right := by decide +kernel

def box23817_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_13_gram13_left.bind (run row23817Orientation.signs 3 0x605250212160))).map Grid.toRows)
def box23817_13_gram14_run0 : Option (Grid 12) := box23817_13_gram14_run0Rows.map Grid.ofRows
theorem box23817_13_gram14_run0_eq : (box23817_13_gram13_left.bind (run row23817Orientation.signs 3 0x605250212160)) = box23817_13_gram14_run0 := by decide +kernel

theorem box23817_13_gram14_run : box23817_13_gram13_left.bind (run row23817Orientation.signs 3 0x605250212160) = box23817_13_gram14_run0 :=
  box23817_13_gram14_run0_eq

def box23817_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_13_gram14_run0 0 0 0 7 (154560461765288) false).map Grid.toRows)
def box23817_13_gram14_left : Option (Grid 12) := box23817_13_gram14_leftRows.map Grid.ofRows
theorem box23817_13_gram14_left_eq : splitChild? row23817Orientation.signs box23817_13_gram14_run0 0 0 0 7 (154560461765288) false = box23817_13_gram14_left := by decide +kernel

def box23817_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_13_gram14_run0 0 0 0 7 (154560461765288) true).map Grid.toRows)
def box23817_13_gram14_right : Option (Grid 12) := box23817_13_gram14_rightRows.map Grid.ofRows
theorem box23817_13_gram14_right_eq : splitChild? row23817Orientation.signs box23817_13_gram14_run0 0 0 0 7 (154560461765288) true = box23817_13_gram14_right := by decide +kernel

theorem box23817_13_gram46_run : box23817_13_gram12_right.bind (run row23817Orientation.signs 0 0x0) = box23817_13_gram12_right :=
  run_from_zero row23817Orientation.signs 0 box23817_13_gram12_right

def box23817_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_13_gram12_right 0 0 1 2 (87798559141347) false).map Grid.toRows)
def box23817_13_gram46_left : Option (Grid 12) := box23817_13_gram46_leftRows.map Grid.ofRows
theorem box23817_13_gram46_left_eq : splitChild? row23817Orientation.signs box23817_13_gram12_right 0 0 1 2 (87798559141347) false = box23817_13_gram46_left := by decide +kernel

def box23817_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_13_gram12_right 0 0 1 2 (87798559141347) true).map Grid.toRows)
def box23817_13_gram46_right : Option (Grid 12) := box23817_13_gram46_rightRows.map Grid.ofRows
theorem box23817_13_gram46_right_eq : splitChild? row23817Orientation.signs box23817_13_gram12_right 0 0 1 2 (87798559141347) true = box23817_13_gram46_right := by decide +kernel

def box23817_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_13_gram46_left.bind (run row23817Orientation.signs 8 0x32106152605250212160605250212160))).map Grid.toRows)
def box23817_13_gram47_run0 : Option (Grid 12) := box23817_13_gram47_run0Rows.map Grid.ofRows
theorem box23817_13_gram47_run0_eq : (box23817_13_gram46_left.bind (run row23817Orientation.signs 8 0x32106152605250212160605250212160)) = box23817_13_gram47_run0 := by decide +kernel

theorem box23817_13_gram47_run : box23817_13_gram46_left.bind (run row23817Orientation.signs 8 0x32106152605250212160605250212160) = box23817_13_gram47_run0 :=
  box23817_13_gram47_run0_eq

def box23817_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_13_gram47_run0 0 0 0 7 (190826811145478) false).map Grid.toRows)
def box23817_13_gram47_left : Option (Grid 12) := box23817_13_gram47_leftRows.map Grid.ofRows
theorem box23817_13_gram47_left_eq : splitChild? row23817Orientation.signs box23817_13_gram47_run0 0 0 0 7 (190826811145478) false = box23817_13_gram47_left := by decide +kernel

def box23817_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_13_gram47_run0 0 0 0 7 (190826811145478) true).map Grid.toRows)
def box23817_13_gram47_right : Option (Grid 12) := box23817_13_gram47_rightRows.map Grid.ofRows
theorem box23817_13_gram47_right_eq : splitChild? row23817Orientation.signs box23817_13_gram47_run0 0 0 0 7 (190826811145478) true = box23817_13_gram47_right := by decide +kernel

theorem box23817_13_gram48_run : box23817_13_gram47_left.bind (run row23817Orientation.signs 0 0x0) = box23817_13_gram47_left :=
  run_from_zero row23817Orientation.signs 0 box23817_13_gram47_left

def box23817_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_13_gram47_left 0 0 1 2 (74949481568753) false).map Grid.toRows)
def box23817_13_gram48_left : Option (Grid 12) := box23817_13_gram48_leftRows.map Grid.ofRows
theorem box23817_13_gram48_left_eq : splitChild? row23817Orientation.signs box23817_13_gram47_left 0 0 1 2 (74949481568753) false = box23817_13_gram48_left := by decide +kernel

def box23817_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_13_gram47_left 0 0 1 2 (74949481568753) true).map Grid.toRows)
def box23817_13_gram48_right : Option (Grid 12) := box23817_13_gram48_rightRows.map Grid.ofRows
theorem box23817_13_gram48_right_eq : splitChild? row23817Orientation.signs box23817_13_gram47_left 0 0 1 2 (74949481568753) true = box23817_13_gram48_right := by decide +kernel

def box23817_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_13_gram47_right.bind (run row23817Orientation.signs 16 0xb13281328271b382813282718132827171608132827176217160617576217120))).map Grid.toRows)
def box23817_13_gram59_run0 : Option (Grid 12) := box23817_13_gram59_run0Rows.map Grid.ofRows
theorem box23817_13_gram59_run0_eq : (box23817_13_gram47_right.bind (run row23817Orientation.signs 16 0xb13281328271b382813282718132827171608132827176217160617576217120)) = box23817_13_gram59_run0 := by decide +kernel

theorem box23817_13_gram59_run : box23817_13_gram47_right.bind (run row23817Orientation.signs 16 0xb13281328271b382813282718132827171608132827176217160617576217120) = box23817_13_gram59_run0 :=
  box23817_13_gram59_run0_eq

def box23817_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_13_gram59_run0 0 0 1 2 (74949481568753) false).map Grid.toRows)
def box23817_13_gram59_left : Option (Grid 12) := box23817_13_gram59_leftRows.map Grid.ofRows
theorem box23817_13_gram59_left_eq : splitChild? row23817Orientation.signs box23817_13_gram59_run0 0 0 1 2 (74949481568753) false = box23817_13_gram59_left := by decide +kernel

def box23817_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_13_gram59_run0 0 0 1 2 (74949481568753) true).map Grid.toRows)
def box23817_13_gram59_right : Option (Grid 12) := box23817_13_gram59_rightRows.map Grid.ofRows
theorem box23817_13_gram59_right_eq : splitChild? row23817Orientation.signs box23817_13_gram59_run0 0 0 1 2 (74949481568753) true = box23817_13_gram59_right := by decide +kernel

def box23817_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_13_gram46_right.bind (run row23817Orientation.signs 11 0x42614251916021303210546161522130321021303210))).map Grid.toRows)
def box23817_13_gram68_run0 : Option (Grid 12) := box23817_13_gram68_run0Rows.map Grid.ofRows
theorem box23817_13_gram68_run0_eq : (box23817_13_gram46_right.bind (run row23817Orientation.signs 11 0x42614251916021303210546161522130321021303210)) = box23817_13_gram68_run0 := by decide +kernel

theorem box23817_13_gram68_run : box23817_13_gram46_right.bind (run row23817Orientation.signs 11 0x42614251916021303210546161522130321021303210) = box23817_13_gram68_run0 :=
  box23817_13_gram68_run0_eq

def box23817_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_13_gram68_run0 0 0 0 7 (190826811145478) false).map Grid.toRows)
def box23817_13_gram68_left : Option (Grid 12) := box23817_13_gram68_leftRows.map Grid.ofRows
theorem box23817_13_gram68_left_eq : splitChild? row23817Orientation.signs box23817_13_gram68_run0 0 0 0 7 (190826811145478) false = box23817_13_gram68_left := by decide +kernel

def box23817_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_13_gram68_run0 0 0 0 7 (190826811145478) true).map Grid.toRows)
def box23817_13_gram68_right : Option (Grid 12) := box23817_13_gram68_rightRows.map Grid.ofRows
theorem box23817_13_gram68_right_eq : splitChild? row23817Orientation.signs box23817_13_gram68_run0 0 0 0 7 (190826811145478) true = box23817_13_gram68_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
