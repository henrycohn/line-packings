module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11987 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11987_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11987Pattern row11987Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box11987_15_start : Option (Grid 12) := box11987_15_startRows.map Grid.ofRows
theorem box11987_15_start_eq : (some (angleStart row11987Pattern row11987Cuts (209329421742506, 209698857649439))) = box11987_15_start := by decide +kernel

def box11987_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_start.bind (run row11987Orientation.signs 5 0x403153a8b8a5b0624371))).map Grid.toRows)
def box11987_15_gram0_run0 : Option (Grid 12) := box11987_15_gram0_run0Rows.map Grid.ofRows
theorem box11987_15_gram0_run0_eq : (box11987_15_start.bind (run row11987Orientation.signs 5 0x403153a8b8a5b0624371)) = box11987_15_gram0_run0 := by decide +kernel

theorem box11987_15_gram0_run : box11987_15_start.bind (run row11987Orientation.signs 5 0x403153a8b8a5b0624371) = box11987_15_gram0_run0 :=
  box11987_15_gram0_run0_eq

def box11987_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram0_run0 0 0 0 7 (118570597996715) false).map Grid.toRows)
def box11987_15_gram0_left : Option (Grid 12) := box11987_15_gram0_leftRows.map Grid.ofRows
theorem box11987_15_gram0_left_eq : splitChild? row11987Orientation.signs box11987_15_gram0_run0 0 0 0 7 (118570597996715) false = box11987_15_gram0_left := by decide +kernel

def box11987_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram0_run0 0 0 0 7 (118570597996715) true).map Grid.toRows)
def box11987_15_gram0_right : Option (Grid 12) := box11987_15_gram0_rightRows.map Grid.ofRows
theorem box11987_15_gram0_right_eq : splitChild? row11987Orientation.signs box11987_15_gram0_run0 0 0 0 7 (118570597996715) true = box11987_15_gram0_right := by decide +kernel

def box11987_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram0_left.bind (run row11987Orientation.signs 2 0x21304071))).map Grid.toRows)
def box11987_15_gram1_run0 : Option (Grid 12) := box11987_15_gram1_run0Rows.map Grid.ofRows
theorem box11987_15_gram1_run0_eq : (box11987_15_gram0_left.bind (run row11987Orientation.signs 2 0x21304071)) = box11987_15_gram1_run0 := by decide +kernel

theorem box11987_15_gram1_run : box11987_15_gram0_left.bind (run row11987Orientation.signs 2 0x21304071) = box11987_15_gram1_run0 :=
  box11987_15_gram1_run0_eq

def box11987_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram1_run0 0 0 0 5 (113967486704656) false).map Grid.toRows)
def box11987_15_gram1_left : Option (Grid 12) := box11987_15_gram1_leftRows.map Grid.ofRows
theorem box11987_15_gram1_left_eq : splitChild? row11987Orientation.signs box11987_15_gram1_run0 0 0 0 5 (113967486704656) false = box11987_15_gram1_left := by decide +kernel

def box11987_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram1_run0 0 0 0 5 (113967486704656) true).map Grid.toRows)
def box11987_15_gram1_right : Option (Grid 12) := box11987_15_gram1_rightRows.map Grid.ofRows
theorem box11987_15_gram1_right_eq : splitChild? row11987Orientation.signs box11987_15_gram1_run0 0 0 0 5 (113967486704656) true = box11987_15_gram1_right := by decide +kernel

theorem box11987_15_gram2_run : box11987_15_gram1_left.bind (run row11987Orientation.signs 0 0x0) = box11987_15_gram1_left :=
  run_from_zero row11987Orientation.signs 0 box11987_15_gram1_left

def box11987_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram1_left 0 0 0 7 (76162240786803) false).map Grid.toRows)
def box11987_15_gram2_left : Option (Grid 12) := box11987_15_gram2_leftRows.map Grid.ofRows
theorem box11987_15_gram2_left_eq : splitChild? row11987Orientation.signs box11987_15_gram1_left 0 0 0 7 (76162240786803) false = box11987_15_gram2_left := by decide +kernel

def box11987_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram1_left 0 0 0 7 (76162240786803) true).map Grid.toRows)
def box11987_15_gram2_right : Option (Grid 12) := box11987_15_gram2_rightRows.map Grid.ofRows
theorem box11987_15_gram2_right_eq : splitChild? row11987Orientation.signs box11987_15_gram1_left 0 0 0 7 (76162240786803) true = box11987_15_gram2_right := by decide +kernel

def box11987_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram2_right.bind (run row11987Orientation.signs 5 0x42102130407132707130))).map Grid.toRows)
def box11987_15_gram12_run0 : Option (Grid 12) := box11987_15_gram12_run0Rows.map Grid.ofRows
theorem box11987_15_gram12_run0_eq : (box11987_15_gram2_right.bind (run row11987Orientation.signs 5 0x42102130407132707130)) = box11987_15_gram12_run0 := by decide +kernel

theorem box11987_15_gram12_run : box11987_15_gram2_right.bind (run row11987Orientation.signs 5 0x42102130407132707130) = box11987_15_gram12_run0 :=
  box11987_15_gram12_run0_eq

def box11987_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram12_run0 0 0 0 5 (71921929329129) false).map Grid.toRows)
def box11987_15_gram12_left : Option (Grid 12) := box11987_15_gram12_leftRows.map Grid.ofRows
theorem box11987_15_gram12_left_eq : splitChild? row11987Orientation.signs box11987_15_gram12_run0 0 0 0 5 (71921929329129) false = box11987_15_gram12_left := by decide +kernel

def box11987_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram12_run0 0 0 0 5 (71921929329129) true).map Grid.toRows)
def box11987_15_gram12_right : Option (Grid 12) := box11987_15_gram12_rightRows.map Grid.ofRows
theorem box11987_15_gram12_right_eq : splitChild? row11987Orientation.signs box11987_15_gram12_run0 0 0 0 5 (71921929329129) true = box11987_15_gram12_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
