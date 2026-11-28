module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21995 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21995_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21995Pattern row21995Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box21995_9_start : Option (Grid 12) := box21995_9_startRows.map Grid.ofRows
theorem box21995_9_start_eq : (some (angleStart row21995Pattern row21995Cuts (207112806300908, 207482242207841))) = box21995_9_start := by decide +kernel

def box21995_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_start.bind (run row21995Orientation.signs 16 0x7185712021537032805150212130321021532130321073852153325121303210))).map Grid.toRows)
def box21995_9_gram0_run0 : Option (Grid 12) := box21995_9_gram0_run0Rows.map Grid.ofRows
theorem box21995_9_gram0_run0_eq : (box21995_9_start.bind (run row21995Orientation.signs 16 0x7185712021537032805150212130321021532130321073852153325121303210)) = box21995_9_gram0_run0 := by decide +kernel

theorem box21995_9_gram0_run : box21995_9_start.bind (run row21995Orientation.signs 16 0x7185712021537032805150212130321021532130321073852153325121303210) = box21995_9_gram0_run0 :=
  box21995_9_gram0_run0_eq

def box21995_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram0_run0 0 0 1 11 (114872357371953) false).map Grid.toRows)
def box21995_9_gram0_left : Option (Grid 12) := box21995_9_gram0_leftRows.map Grid.ofRows
theorem box21995_9_gram0_left_eq : splitChild? row21995Orientation.signs box21995_9_gram0_run0 0 0 1 11 (114872357371953) false = box21995_9_gram0_left := by decide +kernel

def box21995_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram0_run0 0 0 1 11 (114872357371953) true).map Grid.toRows)
def box21995_9_gram0_right : Option (Grid 12) := box21995_9_gram0_rightRows.map Grid.ofRows
theorem box21995_9_gram0_right_eq : splitChild? row21995Orientation.signs box21995_9_gram0_run0 0 0 1 11 (114872357371953) true = box21995_9_gram0_right := by decide +kernel

def box21995_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram0_left.bind (run row21995Orientation.signs 3 0x502121303210))).map Grid.toRows)
def box21995_9_gram1_run0 : Option (Grid 12) := box21995_9_gram1_run0Rows.map Grid.ofRows
theorem box21995_9_gram1_run0_eq : (box21995_9_gram0_left.bind (run row21995Orientation.signs 3 0x502121303210)) = box21995_9_gram1_run0 := by decide +kernel

theorem box21995_9_gram1_run : box21995_9_gram0_left.bind (run row21995Orientation.signs 3 0x502121303210) = box21995_9_gram1_run0 :=
  box21995_9_gram1_run0_eq

def box21995_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram1_run0 0 0 1 11 (69094882116933) false).map Grid.toRows)
def box21995_9_gram1_left : Option (Grid 12) := box21995_9_gram1_leftRows.map Grid.ofRows
theorem box21995_9_gram1_left_eq : splitChild? row21995Orientation.signs box21995_9_gram1_run0 0 0 1 11 (69094882116933) false = box21995_9_gram1_left := by decide +kernel

def box21995_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram1_run0 0 0 1 11 (69094882116933) true).map Grid.toRows)
def box21995_9_gram1_right : Option (Grid 12) := box21995_9_gram1_rightRows.map Grid.ofRows
theorem box21995_9_gram1_right_eq : splitChild? row21995Orientation.signs box21995_9_gram1_run0 0 0 1 11 (69094882116933) true = box21995_9_gram1_right := by decide +kernel

theorem box21995_9_gram27_run : box21995_9_gram1_right.bind (run row21995Orientation.signs 0 0x0) = box21995_9_gram1_right :=
  run_from_zero row21995Orientation.signs 0 box21995_9_gram1_right

def box21995_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram1_right 0 0 0 5 (164496330723980) false).map Grid.toRows)
def box21995_9_gram27_left : Option (Grid 12) := box21995_9_gram27_leftRows.map Grid.ofRows
theorem box21995_9_gram27_left_eq : splitChild? row21995Orientation.signs box21995_9_gram1_right 0 0 0 5 (164496330723980) false = box21995_9_gram27_left := by decide +kernel

def box21995_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram1_right 0 0 0 5 (164496330723980) true).map Grid.toRows)
def box21995_9_gram27_right : Option (Grid 12) := box21995_9_gram27_rightRows.map Grid.ofRows
theorem box21995_9_gram27_right_eq : splitChild? row21995Orientation.signs box21995_9_gram1_right 0 0 0 5 (164496330723980) true = box21995_9_gram27_right := by decide +kernel

theorem box21995_9_gram29_run : box21995_9_gram27_right.bind (run row21995Orientation.signs 0 0x0) = box21995_9_gram27_right :=
  run_from_zero row21995Orientation.signs 0 box21995_9_gram27_right

def box21995_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram27_right 0 0 1 11 (91983619744443) false).map Grid.toRows)
def box21995_9_gram29_left : Option (Grid 12) := box21995_9_gram29_leftRows.map Grid.ofRows
theorem box21995_9_gram29_left_eq : splitChild? row21995Orientation.signs box21995_9_gram27_right 0 0 1 11 (91983619744443) false = box21995_9_gram29_left := by decide +kernel

def box21995_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram27_right 0 0 1 11 (91983619744443) true).map Grid.toRows)
def box21995_9_gram29_right : Option (Grid 12) := box21995_9_gram29_rightRows.map Grid.ofRows
theorem box21995_9_gram29_right_eq : splitChild? row21995Orientation.signs box21995_9_gram27_right 0 0 1 11 (91983619744443) true = box21995_9_gram29_right := by decide +kernel

theorem box21995_9_gram30_run : box21995_9_gram29_left.bind (run row21995Orientation.signs 0 0x0) = box21995_9_gram29_left :=
  run_from_zero row21995Orientation.signs 0 box21995_9_gram29_left

def box21995_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram29_left 0 0 0 5 (185989286465910) false).map Grid.toRows)
def box21995_9_gram30_left : Option (Grid 12) := box21995_9_gram30_leftRows.map Grid.ofRows
theorem box21995_9_gram30_left_eq : splitChild? row21995Orientation.signs box21995_9_gram29_left 0 0 0 5 (185989286465910) false = box21995_9_gram30_left := by decide +kernel

def box21995_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram29_left 0 0 0 5 (185989286465910) true).map Grid.toRows)
def box21995_9_gram30_right : Option (Grid 12) := box21995_9_gram30_rightRows.map Grid.ofRows
theorem box21995_9_gram30_right_eq : splitChild? row21995Orientation.signs box21995_9_gram29_left 0 0 0 5 (185989286465910) true = box21995_9_gram30_right := by decide +kernel

def box21995_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram30_left.bind (run row21995Orientation.signs 4 0x7032325021505310))).map Grid.toRows)
def box21995_9_gram31_run0 : Option (Grid 12) := box21995_9_gram31_run0Rows.map Grid.ofRows
theorem box21995_9_gram31_run0_eq : (box21995_9_gram30_left.bind (run row21995Orientation.signs 4 0x7032325021505310)) = box21995_9_gram31_run0 := by decide +kernel

theorem box21995_9_gram31_run : box21995_9_gram30_left.bind (run row21995Orientation.signs 4 0x7032325021505310) = box21995_9_gram31_run0 :=
  box21995_9_gram31_run0_eq

def box21995_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram31_run0 0 0 1 11 (80539250930688) false).map Grid.toRows)
def box21995_9_gram31_left : Option (Grid 12) := box21995_9_gram31_leftRows.map Grid.ofRows
theorem box21995_9_gram31_left_eq : splitChild? row21995Orientation.signs box21995_9_gram31_run0 0 0 1 11 (80539250930688) false = box21995_9_gram31_left := by decide +kernel

def box21995_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram31_run0 0 0 1 11 (80539250930688) true).map Grid.toRows)
def box21995_9_gram31_right : Option (Grid 12) := box21995_9_gram31_rightRows.map Grid.ofRows
theorem box21995_9_gram31_right_eq : splitChild? row21995Orientation.signs box21995_9_gram31_run0 0 0 1 11 (80539250930688) true = box21995_9_gram31_right := by decide +kernel

theorem box21995_9_gram79_run : box21995_9_gram29_right.bind (run row21995Orientation.signs 0 0x0) = box21995_9_gram29_right :=
  run_from_zero row21995Orientation.signs 0 box21995_9_gram29_right

def box21995_9_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram29_right 0 0 0 5 (185989286465910) false).map Grid.toRows)
def box21995_9_gram79_left : Option (Grid 12) := box21995_9_gram79_leftRows.map Grid.ofRows
theorem box21995_9_gram79_left_eq : splitChild? row21995Orientation.signs box21995_9_gram29_right 0 0 0 5 (185989286465910) false = box21995_9_gram79_left := by decide +kernel

def box21995_9_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram29_right 0 0 0 5 (185989286465910) true).map Grid.toRows)
def box21995_9_gram79_right : Option (Grid 12) := box21995_9_gram79_rightRows.map Grid.ofRows
theorem box21995_9_gram79_right_eq : splitChild? row21995Orientation.signs box21995_9_gram29_right 0 0 0 5 (185989286465910) true = box21995_9_gram79_right := by decide +kernel

theorem box21995_9_gram80_run : box21995_9_gram79_left.bind (run row21995Orientation.signs 0 0x0) = box21995_9_gram79_left :=
  run_from_zero row21995Orientation.signs 0 box21995_9_gram79_left

def box21995_9_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram79_left 0 0 1 11 (103427988558198) false).map Grid.toRows)
def box21995_9_gram80_left : Option (Grid 12) := box21995_9_gram80_leftRows.map Grid.ofRows
theorem box21995_9_gram80_left_eq : splitChild? row21995Orientation.signs box21995_9_gram79_left 0 0 1 11 (103427988558198) false = box21995_9_gram80_left := by decide +kernel

def box21995_9_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram79_left 0 0 1 11 (103427988558198) true).map Grid.toRows)
def box21995_9_gram80_right : Option (Grid 12) := box21995_9_gram80_rightRows.map Grid.ofRows
theorem box21995_9_gram80_right_eq : splitChild? row21995Orientation.signs box21995_9_gram79_left 0 0 1 11 (103427988558198) true = box21995_9_gram80_right := by decide +kernel

theorem box21995_9_gram113_run : box21995_9_gram79_right.bind (run row21995Orientation.signs 0 0x0) = box21995_9_gram79_right :=
  run_from_zero row21995Orientation.signs 0 box21995_9_gram79_right

def box21995_9_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram79_right 0 0 1 11 (103427988558198) false).map Grid.toRows)
def box21995_9_gram113_left : Option (Grid 12) := box21995_9_gram113_leftRows.map Grid.ofRows
theorem box21995_9_gram113_left_eq : splitChild? row21995Orientation.signs box21995_9_gram79_right 0 0 1 11 (103427988558198) false = box21995_9_gram113_left := by decide +kernel

def box21995_9_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram79_right 0 0 1 11 (103427988558198) true).map Grid.toRows)
def box21995_9_gram113_right : Option (Grid 12) := box21995_9_gram113_rightRows.map Grid.ofRows
theorem box21995_9_gram113_right_eq : splitChild? row21995Orientation.signs box21995_9_gram79_right 0 0 1 11 (103427988558198) true = box21995_9_gram113_right := by decide +kernel

theorem box21995_9_gram114_run : box21995_9_gram113_left.bind (run row21995Orientation.signs 0 0x0) = box21995_9_gram113_left :=
  run_from_zero row21995Orientation.signs 0 box21995_9_gram113_left

def box21995_9_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram113_left 0 0 0 5 (196735764336875) false).map Grid.toRows)
def box21995_9_gram114_left : Option (Grid 12) := box21995_9_gram114_leftRows.map Grid.ofRows
theorem box21995_9_gram114_left_eq : splitChild? row21995Orientation.signs box21995_9_gram113_left 0 0 0 5 (196735764336875) false = box21995_9_gram114_left := by decide +kernel

def box21995_9_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram113_left 0 0 0 5 (196735764336875) true).map Grid.toRows)
def box21995_9_gram114_right : Option (Grid 12) := box21995_9_gram114_rightRows.map Grid.ofRows
theorem box21995_9_gram114_right_eq : splitChild? row21995Orientation.signs box21995_9_gram113_left 0 0 0 5 (196735764336875) true = box21995_9_gram114_right := by decide +kernel

def box21995_9_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram113_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
def box21995_9_gram135_run0 : Option (Grid 12) := box21995_9_gram135_run0Rows.map Grid.ofRows
theorem box21995_9_gram135_run0_eq : (box21995_9_gram113_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_9_gram135_run0 := by decide +kernel

theorem box21995_9_gram135_run : box21995_9_gram113_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_9_gram135_run0 :=
  box21995_9_gram135_run0_eq

def box21995_9_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram135_run0 0 0 0 5 (196735764336875) false).map Grid.toRows)
def box21995_9_gram135_left : Option (Grid 12) := box21995_9_gram135_leftRows.map Grid.ofRows
theorem box21995_9_gram135_left_eq : splitChild? row21995Orientation.signs box21995_9_gram135_run0 0 0 0 5 (196735764336875) false = box21995_9_gram135_left := by decide +kernel

def box21995_9_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram135_run0 0 0 0 5 (196735764336875) true).map Grid.toRows)
def box21995_9_gram135_right : Option (Grid 12) := box21995_9_gram135_rightRows.map Grid.ofRows
theorem box21995_9_gram135_right_eq : splitChild? row21995Orientation.signs box21995_9_gram135_run0 0 0 0 5 (196735764336875) true = box21995_9_gram135_right := by decide +kernel

def box21995_9_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram0_right.bind (run row21995Orientation.signs 3 0x502121303210))).map Grid.toRows)
def box21995_9_gram158_run0 : Option (Grid 12) := box21995_9_gram158_run0Rows.map Grid.ofRows
theorem box21995_9_gram158_run0_eq : (box21995_9_gram0_right.bind (run row21995Orientation.signs 3 0x502121303210)) = box21995_9_gram158_run0 := by decide +kernel

theorem box21995_9_gram158_run : box21995_9_gram0_right.bind (run row21995Orientation.signs 3 0x502121303210) = box21995_9_gram158_run0 :=
  box21995_9_gram158_run0_eq

def box21995_9_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram158_run0 0 0 1 11 (160649832626973) false).map Grid.toRows)
def box21995_9_gram158_left : Option (Grid 12) := box21995_9_gram158_leftRows.map Grid.ofRows
theorem box21995_9_gram158_left_eq : splitChild? row21995Orientation.signs box21995_9_gram158_run0 0 0 1 11 (160649832626973) false = box21995_9_gram158_left := by decide +kernel

def box21995_9_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram158_run0 0 0 1 11 (160649832626973) true).map Grid.toRows)
def box21995_9_gram158_right : Option (Grid 12) := box21995_9_gram158_rightRows.map Grid.ofRows
theorem box21995_9_gram158_right_eq : splitChild? row21995Orientation.signs box21995_9_gram158_run0 0 0 1 11 (160649832626973) true = box21995_9_gram158_right := by decide +kernel

theorem box21995_9_gram159_run : box21995_9_gram158_left.bind (run row21995Orientation.signs 0 0x0) = box21995_9_gram158_left :=
  run_from_zero row21995Orientation.signs 0 box21995_9_gram158_left

def box21995_9_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram158_left 0 0 0 5 (164496330723980) false).map Grid.toRows)
def box21995_9_gram159_left : Option (Grid 12) := box21995_9_gram159_leftRows.map Grid.ofRows
theorem box21995_9_gram159_left_eq : splitChild? row21995Orientation.signs box21995_9_gram158_left 0 0 0 5 (164496330723980) false = box21995_9_gram159_left := by decide +kernel

def box21995_9_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram158_left 0 0 0 5 (164496330723980) true).map Grid.toRows)
def box21995_9_gram159_right : Option (Grid 12) := box21995_9_gram159_rightRows.map Grid.ofRows
theorem box21995_9_gram159_right_eq : splitChild? row21995Orientation.signs box21995_9_gram158_left 0 0 0 5 (164496330723980) true = box21995_9_gram159_right := by decide +kernel

theorem box21995_9_gram161_run : box21995_9_gram159_right.bind (run row21995Orientation.signs 0 0x0) = box21995_9_gram159_right :=
  run_from_zero row21995Orientation.signs 0 box21995_9_gram159_right

def box21995_9_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram159_right 0 0 1 11 (137761094999463) false).map Grid.toRows)
def box21995_9_gram161_left : Option (Grid 12) := box21995_9_gram161_leftRows.map Grid.ofRows
theorem box21995_9_gram161_left_eq : splitChild? row21995Orientation.signs box21995_9_gram159_right 0 0 1 11 (137761094999463) false = box21995_9_gram161_left := by decide +kernel

def box21995_9_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram159_right 0 0 1 11 (137761094999463) true).map Grid.toRows)
def box21995_9_gram161_right : Option (Grid 12) := box21995_9_gram161_rightRows.map Grid.ofRows
theorem box21995_9_gram161_right_eq : splitChild? row21995Orientation.signs box21995_9_gram159_right 0 0 1 11 (137761094999463) true = box21995_9_gram161_right := by decide +kernel

theorem box21995_9_gram162_run : box21995_9_gram161_left.bind (run row21995Orientation.signs 0 0x0) = box21995_9_gram161_left :=
  run_from_zero row21995Orientation.signs 0 box21995_9_gram161_left

def box21995_9_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram161_left 0 0 0 5 (185989286465910) false).map Grid.toRows)
def box21995_9_gram162_left : Option (Grid 12) := box21995_9_gram162_leftRows.map Grid.ofRows
theorem box21995_9_gram162_left_eq : splitChild? row21995Orientation.signs box21995_9_gram161_left 0 0 0 5 (185989286465910) false = box21995_9_gram162_left := by decide +kernel

def box21995_9_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram161_left 0 0 0 5 (185989286465910) true).map Grid.toRows)
def box21995_9_gram162_right : Option (Grid 12) := box21995_9_gram162_rightRows.map Grid.ofRows
theorem box21995_9_gram162_right_eq : splitChild? row21995Orientation.signs box21995_9_gram161_left 0 0 0 5 (185989286465910) true = box21995_9_gram162_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
