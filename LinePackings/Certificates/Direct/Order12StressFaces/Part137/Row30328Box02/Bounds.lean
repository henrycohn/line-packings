module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (204157319045446, 204342036998912)))).map Grid.toRows)
def box30328_2_start : Option (Grid 12) := box30328_2_startRows.map Grid.ofRows
theorem box30328_2_start_eq : (some (angleStart row30328Pattern row30328Cuts (204157319045446, 204342036998912))) = box30328_2_start := by decide +kernel

theorem box30328_2_gram0_run : box30328_2_start.bind (run row30328Orientation.signs 0 0x0) = box30328_2_start :=
  run_from_zero row30328Orientation.signs 0 box30328_2_start

def box30328_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_start 0 0 0 5 (109511385614276) false).map Grid.toRows)
def box30328_2_gram0_left : Option (Grid 12) := box30328_2_gram0_leftRows.map Grid.ofRows
theorem box30328_2_gram0_left_eq : splitChild? row30328Orientation.signs box30328_2_start 0 0 0 5 (109511385614276) false = box30328_2_gram0_left := by decide +kernel

def box30328_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_start 0 0 0 5 (109511385614276) true).map Grid.toRows)
def box30328_2_gram0_right : Option (Grid 12) := box30328_2_gram0_rightRows.map Grid.ofRows
theorem box30328_2_gram0_right_eq : splitChild? row30328Orientation.signs box30328_2_start 0 0 0 5 (109511385614276) true = box30328_2_gram0_right := by decide +kernel

def box30328_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram0_left.bind (run row30328Orientation.signs 4 0x3120a052b0512150))).map Grid.toRows)
def box30328_2_gram1_run0 : Option (Grid 12) := box30328_2_gram1_run0Rows.map Grid.ofRows
theorem box30328_2_gram1_run0_eq : (box30328_2_gram0_left.bind (run row30328Orientation.signs 4 0x3120a052b0512150)) = box30328_2_gram1_run0 := by decide +kernel

theorem box30328_2_gram1_run : box30328_2_gram0_left.bind (run row30328Orientation.signs 4 0x3120a052b0512150) = box30328_2_gram1_run0 :=
  box30328_2_gram1_run0_eq

def box30328_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram1_run0 0 0 0 7 (109511385614276) false).map Grid.toRows)
def box30328_2_gram1_left : Option (Grid 12) := box30328_2_gram1_leftRows.map Grid.ofRows
theorem box30328_2_gram1_left_eq : splitChild? row30328Orientation.signs box30328_2_gram1_run0 0 0 0 7 (109511385614276) false = box30328_2_gram1_left := by decide +kernel

def box30328_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram1_run0 0 0 0 7 (109511385614276) true).map Grid.toRows)
def box30328_2_gram1_right : Option (Grid 12) := box30328_2_gram1_rightRows.map Grid.ofRows
theorem box30328_2_gram1_right_eq : splitChild? row30328Orientation.signs box30328_2_gram1_run0 0 0 0 7 (109511385614276) true = box30328_2_gram1_right := by decide +kernel

def box30328_2_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram0_right.bind (run row30328Orientation.signs 1 0x4051))).map Grid.toRows)
def box30328_2_gram88_run0 : Option (Grid 12) := box30328_2_gram88_run0Rows.map Grid.ofRows
theorem box30328_2_gram88_run0_eq : (box30328_2_gram0_right.bind (run row30328Orientation.signs 1 0x4051)) = box30328_2_gram88_run0 := by decide +kernel

theorem box30328_2_gram88_run : box30328_2_gram0_right.bind (run row30328Orientation.signs 1 0x4051) = box30328_2_gram88_run0 :=
  box30328_2_gram88_run0_eq

def box30328_2_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram88_run0 0 0 0 7 (109511385614276) false).map Grid.toRows)
def box30328_2_gram88_left : Option (Grid 12) := box30328_2_gram88_leftRows.map Grid.ofRows
theorem box30328_2_gram88_left_eq : splitChild? row30328Orientation.signs box30328_2_gram88_run0 0 0 0 7 (109511385614276) false = box30328_2_gram88_left := by decide +kernel

def box30328_2_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram88_run0 0 0 0 7 (109511385614276) true).map Grid.toRows)
def box30328_2_gram88_right : Option (Grid 12) := box30328_2_gram88_rightRows.map Grid.ofRows
theorem box30328_2_gram88_right_eq : splitChild? row30328Orientation.signs box30328_2_gram88_run0 0 0 0 7 (109511385614276) true = box30328_2_gram88_right := by decide +kernel

theorem box30328_2_gram89_run : box30328_2_gram88_left.bind (run row30328Orientation.signs 0 0x0) = box30328_2_gram88_left :=
  run_from_zero row30328Orientation.signs 0 box30328_2_gram88_left

def box30328_2_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram88_left 0 0 5 7 (-112251191496289) false).map Grid.toRows)
def box30328_2_gram89_left : Option (Grid 12) := box30328_2_gram89_leftRows.map Grid.ofRows
theorem box30328_2_gram89_left_eq : splitChild? row30328Orientation.signs box30328_2_gram88_left 0 0 5 7 (-112251191496289) false = box30328_2_gram89_left := by decide +kernel

def box30328_2_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram88_left 0 0 5 7 (-112251191496289) true).map Grid.toRows)
def box30328_2_gram89_right : Option (Grid 12) := box30328_2_gram89_rightRows.map Grid.ofRows
theorem box30328_2_gram89_right_eq : splitChild? row30328Orientation.signs box30328_2_gram88_left 0 0 5 7 (-112251191496289) true = box30328_2_gram89_right := by decide +kernel

theorem box30328_2_gram90_run : box30328_2_gram89_left.bind (run row30328Orientation.signs 0 0x0) = box30328_2_gram89_left :=
  run_from_zero row30328Orientation.signs 0 box30328_2_gram89_left

def box30328_2_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram89_left 0 0 0 5 (156926711306594) false).map Grid.toRows)
def box30328_2_gram90_left : Option (Grid 12) := box30328_2_gram90_leftRows.map Grid.ofRows
theorem box30328_2_gram90_left_eq : splitChild? row30328Orientation.signs box30328_2_gram89_left 0 0 0 5 (156926711306594) false = box30328_2_gram90_left := by decide +kernel

def box30328_2_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram89_left 0 0 0 5 (156926711306594) true).map Grid.toRows)
def box30328_2_gram90_right : Option (Grid 12) := box30328_2_gram90_rightRows.map Grid.ofRows
theorem box30328_2_gram90_right_eq : splitChild? row30328Orientation.signs box30328_2_gram89_left 0 0 0 5 (156926711306594) true = box30328_2_gram90_right := by decide +kernel

def box30328_2_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram90_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_2_gram91_run0 : Option (Grid 12) := box30328_2_gram91_run0Rows.map Grid.ofRows
theorem box30328_2_gram91_run0_eq : (box30328_2_gram90_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_2_gram91_run0 := by decide +kernel

theorem box30328_2_gram91_run : box30328_2_gram90_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_2_gram91_run0 :=
  box30328_2_gram91_run0_eq

def box30328_2_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram91_run0 0 0 0 7 (62096059921958) false).map Grid.toRows)
def box30328_2_gram91_left : Option (Grid 12) := box30328_2_gram91_leftRows.map Grid.ofRows
theorem box30328_2_gram91_left_eq : splitChild? row30328Orientation.signs box30328_2_gram91_run0 0 0 0 7 (62096059921958) false = box30328_2_gram91_left := by decide +kernel

def box30328_2_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram91_run0 0 0 0 7 (62096059921958) true).map Grid.toRows)
def box30328_2_gram91_right : Option (Grid 12) := box30328_2_gram91_rightRows.map Grid.ofRows
theorem box30328_2_gram91_right_eq : splitChild? row30328Orientation.signs box30328_2_gram91_run0 0 0 0 7 (62096059921958) true = box30328_2_gram91_right := by decide +kernel

theorem box30328_2_gram97_run : box30328_2_gram91_right.bind (run row30328Orientation.signs 0 0x0) = box30328_2_gram91_right :=
  run_from_zero row30328Orientation.signs 0 box30328_2_gram91_right

def box30328_2_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram91_right 0 0 5 7 (-158296614247601) false).map Grid.toRows)
def box30328_2_gram97_left : Option (Grid 12) := box30328_2_gram97_leftRows.map Grid.ofRows
theorem box30328_2_gram97_left_eq : splitChild? row30328Orientation.signs box30328_2_gram91_right 0 0 5 7 (-158296614247601) false = box30328_2_gram97_left := by decide +kernel

def box30328_2_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram91_right 0 0 5 7 (-158296614247601) true).map Grid.toRows)
def box30328_2_gram97_right : Option (Grid 12) := box30328_2_gram97_rightRows.map Grid.ofRows
theorem box30328_2_gram97_right_eq : splitChild? row30328Orientation.signs box30328_2_gram91_right 0 0 5 7 (-158296614247601) true = box30328_2_gram97_right := by decide +kernel

def box30328_2_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram90_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
def box30328_2_gram128_run0 : Option (Grid 12) := box30328_2_gram128_run0Rows.map Grid.ofRows
theorem box30328_2_gram128_run0_eq : (box30328_2_gram90_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_2_gram128_run0 := by decide +kernel

theorem box30328_2_gram128_run : box30328_2_gram90_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_2_gram128_run0 :=
  box30328_2_gram128_run0_eq

def box30328_2_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram128_run0 0 0 0 7 (62096059921958) false).map Grid.toRows)
def box30328_2_gram128_left : Option (Grid 12) := box30328_2_gram128_leftRows.map Grid.ofRows
theorem box30328_2_gram128_left_eq : splitChild? row30328Orientation.signs box30328_2_gram128_run0 0 0 0 7 (62096059921958) false = box30328_2_gram128_left := by decide +kernel

def box30328_2_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram128_run0 0 0 0 7 (62096059921958) true).map Grid.toRows)
def box30328_2_gram128_right : Option (Grid 12) := box30328_2_gram128_rightRows.map Grid.ofRows
theorem box30328_2_gram128_right_eq : splitChild? row30328Orientation.signs box30328_2_gram128_run0 0 0 0 7 (62096059921958) true = box30328_2_gram128_right := by decide +kernel

def box30328_2_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram128_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_2_gram148_run0 : Option (Grid 12) := box30328_2_gram148_run0Rows.map Grid.ofRows
theorem box30328_2_gram148_run0_eq : (box30328_2_gram128_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_2_gram148_run0 := by decide +kernel

theorem box30328_2_gram148_run : box30328_2_gram128_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_2_gram148_run0 :=
  box30328_2_gram148_run0_eq

def box30328_2_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram148_run0 0 0 5 7 (-158296614247601) false).map Grid.toRows)
def box30328_2_gram148_left : Option (Grid 12) := box30328_2_gram148_leftRows.map Grid.ofRows
theorem box30328_2_gram148_left_eq : splitChild? row30328Orientation.signs box30328_2_gram148_run0 0 0 5 7 (-158296614247601) false = box30328_2_gram148_left := by decide +kernel

def box30328_2_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram148_run0 0 0 5 7 (-158296614247601) true).map Grid.toRows)
def box30328_2_gram148_right : Option (Grid 12) := box30328_2_gram148_rightRows.map Grid.ofRows
theorem box30328_2_gram148_right_eq : splitChild? row30328Orientation.signs box30328_2_gram148_run0 0 0 5 7 (-158296614247601) true = box30328_2_gram148_right := by decide +kernel

theorem box30328_2_gram166_run : box30328_2_gram148_right.bind (run row30328Orientation.signs 0 0x0) = box30328_2_gram148_right :=
  run_from_zero row30328Orientation.signs 0 box30328_2_gram148_right

def box30328_2_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram148_right 0 0 0 5 (180634374152753) false).map Grid.toRows)
def box30328_2_gram166_left : Option (Grid 12) := box30328_2_gram166_leftRows.map Grid.ofRows
theorem box30328_2_gram166_left_eq : splitChild? row30328Orientation.signs box30328_2_gram148_right 0 0 0 5 (180634374152753) false = box30328_2_gram166_left := by decide +kernel

def box30328_2_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram148_right 0 0 0 5 (180634374152753) true).map Grid.toRows)
def box30328_2_gram166_right : Option (Grid 12) := box30328_2_gram166_rightRows.map Grid.ofRows
theorem box30328_2_gram166_right_eq : splitChild? row30328Orientation.signs box30328_2_gram148_right 0 0 0 5 (180634374152753) true = box30328_2_gram166_right := by decide +kernel

def box30328_2_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram88_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
def box30328_2_gram204_run0 : Option (Grid 12) := box30328_2_gram204_run0Rows.map Grid.ofRows
theorem box30328_2_gram204_run0_eq : (box30328_2_gram88_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_2_gram204_run0 := by decide +kernel

theorem box30328_2_gram204_run : box30328_2_gram88_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_2_gram204_run0 :=
  box30328_2_gram204_run0_eq

def box30328_2_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram204_run0 0 0 5 7 (-112251191496289) false).map Grid.toRows)
def box30328_2_gram204_left : Option (Grid 12) := box30328_2_gram204_leftRows.map Grid.ofRows
theorem box30328_2_gram204_left_eq : splitChild? row30328Orientation.signs box30328_2_gram204_run0 0 0 5 7 (-112251191496289) false = box30328_2_gram204_left := by decide +kernel

def box30328_2_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram204_run0 0 0 5 7 (-112251191496289) true).map Grid.toRows)
def box30328_2_gram204_right : Option (Grid 12) := box30328_2_gram204_rightRows.map Grid.ofRows
theorem box30328_2_gram204_right_eq : splitChild? row30328Orientation.signs box30328_2_gram204_run0 0 0 5 7 (-112251191496289) true = box30328_2_gram204_right := by decide +kernel

def box30328_2_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram204_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
def box30328_2_gram205_run0 : Option (Grid 12) := box30328_2_gram205_run0Rows.map Grid.ofRows
theorem box30328_2_gram205_run0_eq : (box30328_2_gram204_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_2_gram205_run0 := by decide +kernel

theorem box30328_2_gram205_run : box30328_2_gram204_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_2_gram205_run0 :=
  box30328_2_gram205_run0_eq

def box30328_2_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram205_run0 0 0 0 5 (156926711306594) false).map Grid.toRows)
def box30328_2_gram205_left : Option (Grid 12) := box30328_2_gram205_leftRows.map Grid.ofRows
theorem box30328_2_gram205_left_eq : splitChild? row30328Orientation.signs box30328_2_gram205_run0 0 0 0 5 (156926711306594) false = box30328_2_gram205_left := by decide +kernel

def box30328_2_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram205_run0 0 0 0 5 (156926711306594) true).map Grid.toRows)
def box30328_2_gram205_right : Option (Grid 12) := box30328_2_gram205_rightRows.map Grid.ofRows
theorem box30328_2_gram205_right_eq : splitChild? row30328Orientation.signs box30328_2_gram205_run0 0 0 0 5 (156926711306594) true = box30328_2_gram205_right := by decide +kernel

theorem box30328_2_gram206_run : box30328_2_gram205_left.bind (run row30328Orientation.signs 0 0x0) = box30328_2_gram205_left :=
  run_from_zero row30328Orientation.signs 0 box30328_2_gram205_left

def box30328_2_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram205_left 0 0 0 7 (156926711306594) false).map Grid.toRows)
def box30328_2_gram206_left : Option (Grid 12) := box30328_2_gram206_leftRows.map Grid.ofRows
theorem box30328_2_gram206_left_eq : splitChild? row30328Orientation.signs box30328_2_gram205_left 0 0 0 7 (156926711306594) false = box30328_2_gram206_left := by decide +kernel

def box30328_2_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram205_left 0 0 0 7 (156926711306594) true).map Grid.toRows)
def box30328_2_gram206_right : Option (Grid 12) := box30328_2_gram206_rightRows.map Grid.ofRows
theorem box30328_2_gram206_right_eq : splitChild? row30328Orientation.signs box30328_2_gram205_left 0 0 0 7 (156926711306594) true = box30328_2_gram206_right := by decide +kernel

def box30328_2_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram206_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_2_gram207_run0 : Option (Grid 12) := box30328_2_gram207_run0Rows.map Grid.ofRows
theorem box30328_2_gram207_run0_eq : (box30328_2_gram206_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_2_gram207_run0 := by decide +kernel

theorem box30328_2_gram207_run : box30328_2_gram206_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_2_gram207_run0 :=
  box30328_2_gram207_run0_eq

def box30328_2_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram207_run0 0 0 5 7 (-158296614247601) false).map Grid.toRows)
def box30328_2_gram207_left : Option (Grid 12) := box30328_2_gram207_leftRows.map Grid.ofRows
theorem box30328_2_gram207_left_eq : splitChild? row30328Orientation.signs box30328_2_gram207_run0 0 0 5 7 (-158296614247601) false = box30328_2_gram207_left := by decide +kernel

def box30328_2_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram207_run0 0 0 5 7 (-158296614247601) true).map Grid.toRows)
def box30328_2_gram207_right : Option (Grid 12) := box30328_2_gram207_rightRows.map Grid.ofRows
theorem box30328_2_gram207_right_eq : splitChild? row30328Orientation.signs box30328_2_gram207_run0 0 0 5 7 (-158296614247601) true = box30328_2_gram207_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
