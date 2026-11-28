module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22706 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22706_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22706Pattern row22706Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box22706_12_start : Option (Grid 12) := box22706_12_startRows.map Grid.ofRows
theorem box22706_12_start_eq : (some (angleStart row22706Pattern row22706Cuts (208221114021707, 208590549928640))) = box22706_12_start := by decide +kernel

def box22706_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_12_start.bind (run row22706Orientation.signs 12 0x805150315021213032102153857153717351325185312130))).map Grid.toRows)
def box22706_12_gram0_run0 : Option (Grid 12) := box22706_12_gram0_run0Rows.map Grid.ofRows
theorem box22706_12_gram0_run0_eq : (box22706_12_start.bind (run row22706Orientation.signs 12 0x805150315021213032102153857153717351325185312130)) = box22706_12_gram0_run0 := by decide +kernel

theorem box22706_12_gram0_run : box22706_12_start.bind (run row22706Orientation.signs 12 0x805150315021213032102153857153717351325185312130) = box22706_12_gram0_run0 :=
  box22706_12_gram0_run0_eq

def box22706_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram0_run0 0 0 4 5 (114479599028282) false).map Grid.toRows)
def box22706_12_gram0_left : Option (Grid 12) := box22706_12_gram0_leftRows.map Grid.ofRows
theorem box22706_12_gram0_left_eq : splitChild? row22706Orientation.signs box22706_12_gram0_run0 0 0 4 5 (114479599028282) false = box22706_12_gram0_left := by decide +kernel

def box22706_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram0_run0 0 0 4 5 (114479599028282) true).map Grid.toRows)
def box22706_12_gram0_right : Option (Grid 12) := box22706_12_gram0_rightRows.map Grid.ofRows
theorem box22706_12_gram0_right_eq : splitChild? row22706Orientation.signs box22706_12_gram0_run0 0 0 4 5 (114479599028282) true = box22706_12_gram0_right := by decide +kernel

def box22706_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_12_gram0_left.bind (run row22706Orientation.signs 13 0x7532321021532130321021532130321021532130321095a42153))).map Grid.toRows)
def box22706_12_gram1_run0 : Option (Grid 12) := box22706_12_gram1_run0Rows.map Grid.ofRows
theorem box22706_12_gram1_run0_eq : (box22706_12_gram0_left.bind (run row22706Orientation.signs 13 0x7532321021532130321021532130321021532130321095a42153)) = box22706_12_gram1_run0 := by decide +kernel

theorem box22706_12_gram1_run : box22706_12_gram0_left.bind (run row22706Orientation.signs 13 0x7532321021532130321021532130321021532130321095a42153) = box22706_12_gram1_run0 :=
  box22706_12_gram1_run0_eq

def box22706_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram1_run0 0 0 4 5 (72566108267025) false).map Grid.toRows)
def box22706_12_gram1_left : Option (Grid 12) := box22706_12_gram1_leftRows.map Grid.ofRows
theorem box22706_12_gram1_left_eq : splitChild? row22706Orientation.signs box22706_12_gram1_run0 0 0 4 5 (72566108267025) false = box22706_12_gram1_left := by decide +kernel

def box22706_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram1_run0 0 0 4 5 (72566108267025) true).map Grid.toRows)
def box22706_12_gram1_right : Option (Grid 12) := box22706_12_gram1_rightRows.map Grid.ofRows
theorem box22706_12_gram1_right_eq : splitChild? row22706Orientation.signs box22706_12_gram1_run0 0 0 4 5 (72566108267025) true = box22706_12_gram1_right := by decide +kernel

def box22706_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_12_gram1_right.bind (run row22706Orientation.signs 1 0xa154))).map Grid.toRows)
def box22706_12_gram3_run0 : Option (Grid 12) := box22706_12_gram3_run0Rows.map Grid.ofRows
theorem box22706_12_gram3_run0_eq : (box22706_12_gram1_right.bind (run row22706Orientation.signs 1 0xa154)) = box22706_12_gram3_run0 := by decide +kernel

theorem box22706_12_gram3_run : box22706_12_gram1_right.bind (run row22706Orientation.signs 1 0xa154) = box22706_12_gram3_run0 :=
  box22706_12_gram3_run0_eq

def box22706_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram3_run0 0 0 0 5 (174417470780542) false).map Grid.toRows)
def box22706_12_gram3_left : Option (Grid 12) := box22706_12_gram3_leftRows.map Grid.ofRows
theorem box22706_12_gram3_left_eq : splitChild? row22706Orientation.signs box22706_12_gram3_run0 0 0 0 5 (174417470780542) false = box22706_12_gram3_left := by decide +kernel

def box22706_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram3_run0 0 0 0 5 (174417470780542) true).map Grid.toRows)
def box22706_12_gram3_right : Option (Grid 12) := box22706_12_gram3_rightRows.map Grid.ofRows
theorem box22706_12_gram3_right_eq : splitChild? row22706Orientation.signs box22706_12_gram3_run0 0 0 0 5 (174417470780542) true = box22706_12_gram3_right := by decide +kernel

theorem box22706_12_gram7_run : box22706_12_gram3_right.bind (run row22706Orientation.signs 0 0x0) = box22706_12_gram3_right :=
  run_from_zero row22706Orientation.signs 0 box22706_12_gram3_right

def box22706_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram3_right 0 0 4 5 (93522853647653) false).map Grid.toRows)
def box22706_12_gram7_left : Option (Grid 12) := box22706_12_gram7_leftRows.map Grid.ofRows
theorem box22706_12_gram7_left_eq : splitChild? row22706Orientation.signs box22706_12_gram3_right 0 0 4 5 (93522853647653) false = box22706_12_gram7_left := by decide +kernel

def box22706_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram3_right 0 0 4 5 (93522853647653) true).map Grid.toRows)
def box22706_12_gram7_right : Option (Grid 12) := box22706_12_gram7_rightRows.map Grid.ofRows
theorem box22706_12_gram7_right_eq : splitChild? row22706Orientation.signs box22706_12_gram3_right 0 0 4 5 (93522853647653) true = box22706_12_gram7_right := by decide +kernel

def box22706_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_12_gram7_left.bind (run row22706Orientation.signs 2 0xa751a154))).map Grid.toRows)
def box22706_12_gram8_run0 : Option (Grid 12) := box22706_12_gram8_run0Rows.map Grid.ofRows
theorem box22706_12_gram8_run0_eq : (box22706_12_gram7_left.bind (run row22706Orientation.signs 2 0xa751a154)) = box22706_12_gram8_run0 := by decide +kernel

theorem box22706_12_gram8_run : box22706_12_gram7_left.bind (run row22706Orientation.signs 2 0xa751a154) = box22706_12_gram8_run0 :=
  box22706_12_gram8_run0_eq

def box22706_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram8_run0 0 0 0 5 (191504010354591) false).map Grid.toRows)
def box22706_12_gram8_left : Option (Grid 12) := box22706_12_gram8_leftRows.map Grid.ofRows
theorem box22706_12_gram8_left_eq : splitChild? row22706Orientation.signs box22706_12_gram8_run0 0 0 0 5 (191504010354591) false = box22706_12_gram8_left := by decide +kernel

def box22706_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram8_run0 0 0 0 5 (191504010354591) true).map Grid.toRows)
def box22706_12_gram8_right : Option (Grid 12) := box22706_12_gram8_rightRows.map Grid.ofRows
theorem box22706_12_gram8_right_eq : splitChild? row22706Orientation.signs box22706_12_gram8_run0 0 0 0 5 (191504010354591) true = box22706_12_gram8_right := by decide +kernel

def box22706_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_12_gram7_right.bind (run row22706Orientation.signs 3 0xa341a1544351))).map Grid.toRows)
def box22706_12_gram27_run0 : Option (Grid 12) := box22706_12_gram27_run0Rows.map Grid.ofRows
theorem box22706_12_gram27_run0_eq : (box22706_12_gram7_right.bind (run row22706Orientation.signs 3 0xa341a1544351)) = box22706_12_gram27_run0 := by decide +kernel

theorem box22706_12_gram27_run : box22706_12_gram7_right.bind (run row22706Orientation.signs 3 0xa341a1544351) = box22706_12_gram27_run0 :=
  box22706_12_gram27_run0_eq

def box22706_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram27_run0 0 0 0 5 (191504010354591) false).map Grid.toRows)
def box22706_12_gram27_left : Option (Grid 12) := box22706_12_gram27_leftRows.map Grid.ofRows
theorem box22706_12_gram27_left_eq : splitChild? row22706Orientation.signs box22706_12_gram27_run0 0 0 0 5 (191504010354591) false = box22706_12_gram27_left := by decide +kernel

def box22706_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram27_run0 0 0 0 5 (191504010354591) true).map Grid.toRows)
def box22706_12_gram27_right : Option (Grid 12) := box22706_12_gram27_rightRows.map Grid.ofRows
theorem box22706_12_gram27_right_eq : splitChild? row22706Orientation.signs box22706_12_gram27_run0 0 0 0 5 (191504010354591) true = box22706_12_gram27_right := by decide +kernel

def box22706_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_12_gram27_right.bind (run row22706Orientation.signs 9 0x753264903210a7532153a351405121505310))).map Grid.toRows)
def box22706_12_gram37_run0 : Option (Grid 12) := box22706_12_gram37_run0Rows.map Grid.ofRows
theorem box22706_12_gram37_run0_eq : (box22706_12_gram27_right.bind (run row22706Orientation.signs 9 0x753264903210a7532153a351405121505310)) = box22706_12_gram37_run0 := by decide +kernel

theorem box22706_12_gram37_run : box22706_12_gram27_right.bind (run row22706Orientation.signs 9 0x753264903210a7532153a351405121505310) = box22706_12_gram37_run0 :=
  box22706_12_gram37_run0_eq

def box22706_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram37_run0 0 0 4 5 (104001226337967) false).map Grid.toRows)
def box22706_12_gram37_left : Option (Grid 12) := box22706_12_gram37_leftRows.map Grid.ofRows
theorem box22706_12_gram37_left_eq : splitChild? row22706Orientation.signs box22706_12_gram37_run0 0 0 4 5 (104001226337967) false = box22706_12_gram37_left := by decide +kernel

def box22706_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram37_run0 0 0 4 5 (104001226337967) true).map Grid.toRows)
def box22706_12_gram37_right : Option (Grid 12) := box22706_12_gram37_rightRows.map Grid.ofRows
theorem box22706_12_gram37_right_eq : splitChild? row22706Orientation.signs box22706_12_gram37_run0 0 0 4 5 (104001226337967) true = box22706_12_gram37_right := by decide +kernel

def box22706_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_12_gram0_right.bind (run row22706Orientation.signs 7 0x2130321043752153439021303210))).map Grid.toRows)
def box22706_12_gram52_run0 : Option (Grid 12) := box22706_12_gram52_run0Rows.map Grid.ofRows
theorem box22706_12_gram52_run0_eq : (box22706_12_gram0_right.bind (run row22706Orientation.signs 7 0x2130321043752153439021303210)) = box22706_12_gram52_run0 := by decide +kernel

theorem box22706_12_gram52_run : box22706_12_gram0_right.bind (run row22706Orientation.signs 7 0x2130321043752153439021303210) = box22706_12_gram52_run0 :=
  box22706_12_gram52_run0_eq

def box22706_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram52_run0 0 0 4 5 (152666164804999) false).map Grid.toRows)
def box22706_12_gram52_left : Option (Grid 12) := box22706_12_gram52_leftRows.map Grid.ofRows
theorem box22706_12_gram52_left_eq : splitChild? row22706Orientation.signs box22706_12_gram52_run0 0 0 4 5 (152666164804999) false = box22706_12_gram52_left := by decide +kernel

def box22706_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram52_run0 0 0 4 5 (152666164804999) true).map Grid.toRows)
def box22706_12_gram52_right : Option (Grid 12) := box22706_12_gram52_rightRows.map Grid.ofRows
theorem box22706_12_gram52_right_eq : splitChild? row22706Orientation.signs box22706_12_gram52_run0 0 0 4 5 (152666164804999) true = box22706_12_gram52_right := by decide +kernel

def box22706_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_12_gram52_left.bind (run row22706Orientation.signs 5 0x9541a3416490a1544051))).map Grid.toRows)
def box22706_12_gram53_run0 : Option (Grid 12) := box22706_12_gram53_run0Rows.map Grid.ofRows
theorem box22706_12_gram53_run0_eq : (box22706_12_gram52_left.bind (run row22706Orientation.signs 5 0x9541a3416490a1544051)) = box22706_12_gram53_run0 := by decide +kernel

theorem box22706_12_gram53_run : box22706_12_gram52_left.bind (run row22706Orientation.signs 5 0x9541a3416490a1544051) = box22706_12_gram53_run0 :=
  box22706_12_gram53_run0_eq

def box22706_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram53_run0 0 0 0 5 (174417470780542) false).map Grid.toRows)
def box22706_12_gram53_left : Option (Grid 12) := box22706_12_gram53_leftRows.map Grid.ofRows
theorem box22706_12_gram53_left_eq : splitChild? row22706Orientation.signs box22706_12_gram53_run0 0 0 0 5 (174417470780542) false = box22706_12_gram53_left := by decide +kernel

def box22706_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram53_run0 0 0 0 5 (174417470780542) true).map Grid.toRows)
def box22706_12_gram53_right : Option (Grid 12) := box22706_12_gram53_rightRows.map Grid.ofRows
theorem box22706_12_gram53_right_eq : splitChild? row22706Orientation.signs box22706_12_gram53_run0 0 0 0 5 (174417470780542) true = box22706_12_gram53_right := by decide +kernel

def box22706_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_12_gram53_right.bind (run row22706Orientation.signs 3 0x6490a0514051))).map Grid.toRows)
def box22706_12_gram57_run0 : Option (Grid 12) := box22706_12_gram57_run0Rows.map Grid.ofRows
theorem box22706_12_gram57_run0_eq : (box22706_12_gram53_right.bind (run row22706Orientation.signs 3 0x6490a0514051)) = box22706_12_gram57_run0 := by decide +kernel

theorem box22706_12_gram57_run : box22706_12_gram53_right.bind (run row22706Orientation.signs 3 0x6490a0514051) = box22706_12_gram57_run0 :=
  box22706_12_gram57_run0_eq

def box22706_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram57_run0 0 0 4 5 (133572881916640) false).map Grid.toRows)
def box22706_12_gram57_left : Option (Grid 12) := box22706_12_gram57_leftRows.map Grid.ofRows
theorem box22706_12_gram57_left_eq : splitChild? row22706Orientation.signs box22706_12_gram57_run0 0 0 4 5 (133572881916640) false = box22706_12_gram57_left := by decide +kernel

def box22706_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram57_run0 0 0 4 5 (133572881916640) true).map Grid.toRows)
def box22706_12_gram57_right : Option (Grid 12) := box22706_12_gram57_rightRows.map Grid.ofRows
theorem box22706_12_gram57_right_eq : splitChild? row22706Orientation.signs box22706_12_gram57_run0 0 0 4 5 (133572881916640) true = box22706_12_gram57_right := by decide +kernel

def box22706_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_12_gram57_left.bind (run row22706Orientation.signs 4 0xa240a354a1544351))).map Grid.toRows)
def box22706_12_gram58_run0 : Option (Grid 12) := box22706_12_gram58_run0Rows.map Grid.ofRows
theorem box22706_12_gram58_run0_eq : (box22706_12_gram57_left.bind (run row22706Orientation.signs 4 0xa240a354a1544351)) = box22706_12_gram58_run0 := by decide +kernel

theorem box22706_12_gram58_run : box22706_12_gram57_left.bind (run row22706Orientation.signs 4 0xa240a354a1544351) = box22706_12_gram58_run0 :=
  box22706_12_gram58_run0_eq

def box22706_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram58_run0 0 0 0 5 (191504010354591) false).map Grid.toRows)
def box22706_12_gram58_left : Option (Grid 12) := box22706_12_gram58_leftRows.map Grid.ofRows
theorem box22706_12_gram58_left_eq : splitChild? row22706Orientation.signs box22706_12_gram58_run0 0 0 0 5 (191504010354591) false = box22706_12_gram58_left := by decide +kernel

def box22706_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_12_gram58_run0 0 0 0 5 (191504010354591) true).map Grid.toRows)
def box22706_12_gram58_right : Option (Grid 12) := box22706_12_gram58_rightRows.map Grid.ofRows
theorem box22706_12_gram58_right_eq : splitChild? row22706Orientation.signs box22706_12_gram58_run0 0 0 0 5 (191504010354591) true = box22706_12_gram58_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
