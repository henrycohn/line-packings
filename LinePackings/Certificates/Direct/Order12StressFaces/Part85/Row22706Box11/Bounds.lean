module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22706 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22706_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22706Pattern row22706Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box22706_11_start : Option (Grid 12) := box22706_11_startRows.map Grid.ofRows
theorem box22706_11_start_eq : (some (angleStart row22706Pattern row22706Cuts (207851678114774, 208221114021707))) = box22706_11_start := by decide +kernel

def box22706_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_start.bind (run row22706Orientation.signs 12 0x805150315021213032102153857153717351853121303210))).map Grid.toRows)
def box22706_11_gram0_run0 : Option (Grid 12) := box22706_11_gram0_run0Rows.map Grid.ofRows
theorem box22706_11_gram0_run0_eq : (box22706_11_start.bind (run row22706Orientation.signs 12 0x805150315021213032102153857153717351853121303210)) = box22706_11_gram0_run0 := by decide +kernel

theorem box22706_11_gram0_run : box22706_11_start.bind (run row22706Orientation.signs 12 0x805150315021213032102153857153717351853121303210) = box22706_11_gram0_run0 :=
  box22706_11_gram0_run0_eq

def box22706_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram0_run0 0 0 4 5 (115842285743861) false).map Grid.toRows)
def box22706_11_gram0_left : Option (Grid 12) := box22706_11_gram0_leftRows.map Grid.ofRows
theorem box22706_11_gram0_left_eq : splitChild? row22706Orientation.signs box22706_11_gram0_run0 0 0 4 5 (115842285743861) false = box22706_11_gram0_left := by decide +kernel

def box22706_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram0_run0 0 0 4 5 (115842285743861) true).map Grid.toRows)
def box22706_11_gram0_right : Option (Grid 12) := box22706_11_gram0_rightRows.map Grid.ofRows
theorem box22706_11_gram0_right_eq : splitChild? row22706Orientation.signs box22706_11_gram0_run0 0 0 4 5 (115842285743861) true = box22706_11_gram0_right := by decide +kernel

def box22706_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram0_left.bind (run row22706Orientation.signs 12 0x2130321075322130321021532130321021532130321095a4))).map Grid.toRows)
def box22706_11_gram1_run0 : Option (Grid 12) := box22706_11_gram1_run0Rows.map Grid.ofRows
theorem box22706_11_gram1_run0_eq : (box22706_11_gram0_left.bind (run row22706Orientation.signs 12 0x2130321075322130321021532130321021532130321095a4)) = box22706_11_gram1_run0 := by decide +kernel

theorem box22706_11_gram1_run : box22706_11_gram0_left.bind (run row22706Orientation.signs 12 0x2130321075322130321021532130321021532130321095a4) = box22706_11_gram1_run0 :=
  box22706_11_gram1_run0_eq

def box22706_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram1_run0 0 0 4 5 (72733187333311) false).map Grid.toRows)
def box22706_11_gram1_left : Option (Grid 12) := box22706_11_gram1_leftRows.map Grid.ofRows
theorem box22706_11_gram1_left_eq : splitChild? row22706Orientation.signs box22706_11_gram1_run0 0 0 4 5 (72733187333311) false = box22706_11_gram1_left := by decide +kernel

def box22706_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram1_run0 0 0 4 5 (72733187333311) true).map Grid.toRows)
def box22706_11_gram1_right : Option (Grid 12) := box22706_11_gram1_rightRows.map Grid.ofRows
theorem box22706_11_gram1_right_eq : splitChild? row22706Orientation.signs box22706_11_gram1_run0 0 0 4 5 (72733187333311) true = box22706_11_gram1_right := by decide +kernel

def box22706_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram1_right.bind (run row22706Orientation.signs 1 0xa154))).map Grid.toRows)
def box22706_11_gram3_run0 : Option (Grid 12) := box22706_11_gram3_run0Rows.map Grid.ofRows
theorem box22706_11_gram3_run0_eq : (box22706_11_gram1_right.bind (run row22706Orientation.signs 1 0xa154)) = box22706_11_gram3_run0 := by decide +kernel

theorem box22706_11_gram3_run : box22706_11_gram1_right.bind (run row22706Orientation.signs 1 0xa154) = box22706_11_gram3_run0 :=
  box22706_11_gram3_run0_eq

def box22706_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram3_run0 0 0 0 5 (171973061526451) false).map Grid.toRows)
def box22706_11_gram3_left : Option (Grid 12) := box22706_11_gram3_leftRows.map Grid.ofRows
theorem box22706_11_gram3_left_eq : splitChild? row22706Orientation.signs box22706_11_gram3_run0 0 0 0 5 (171973061526451) false = box22706_11_gram3_left := by decide +kernel

def box22706_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram3_run0 0 0 0 5 (171973061526451) true).map Grid.toRows)
def box22706_11_gram3_right : Option (Grid 12) := box22706_11_gram3_rightRows.map Grid.ofRows
theorem box22706_11_gram3_right_eq : splitChild? row22706Orientation.signs box22706_11_gram3_run0 0 0 0 5 (171973061526451) true = box22706_11_gram3_right := by decide +kernel

theorem box22706_11_gram7_run : box22706_11_gram3_right.bind (run row22706Orientation.signs 0 0x0) = box22706_11_gram3_right :=
  run_from_zero row22706Orientation.signs 0 box22706_11_gram3_right

def box22706_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram3_right 0 0 4 5 (94287736538586) false).map Grid.toRows)
def box22706_11_gram7_left : Option (Grid 12) := box22706_11_gram7_leftRows.map Grid.ofRows
theorem box22706_11_gram7_left_eq : splitChild? row22706Orientation.signs box22706_11_gram3_right 0 0 4 5 (94287736538586) false = box22706_11_gram7_left := by decide +kernel

def box22706_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram3_right 0 0 4 5 (94287736538586) true).map Grid.toRows)
def box22706_11_gram7_right : Option (Grid 12) := box22706_11_gram7_rightRows.map Grid.ofRows
theorem box22706_11_gram7_right_eq : splitChild? row22706Orientation.signs box22706_11_gram3_right 0 0 4 5 (94287736538586) true = box22706_11_gram7_right := by decide +kernel

def box22706_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram7_left.bind (run row22706Orientation.signs 2 0xa751a154))).map Grid.toRows)
def box22706_11_gram8_run0 : Option (Grid 12) := box22706_11_gram8_run0Rows.map Grid.ofRows
theorem box22706_11_gram8_run0_eq : (box22706_11_gram7_left.bind (run row22706Orientation.signs 2 0xa751a154)) = box22706_11_gram8_run0 := by decide +kernel

theorem box22706_11_gram8_run : box22706_11_gram7_left.bind (run row22706Orientation.signs 2 0xa751a154) = box22706_11_gram8_run0 :=
  box22706_11_gram8_run0_eq

def box22706_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram8_run0 0 0 0 5 (190097087774079) false).map Grid.toRows)
def box22706_11_gram8_left : Option (Grid 12) := box22706_11_gram8_leftRows.map Grid.ofRows
theorem box22706_11_gram8_left_eq : splitChild? row22706Orientation.signs box22706_11_gram8_run0 0 0 0 5 (190097087774079) false = box22706_11_gram8_left := by decide +kernel

def box22706_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram8_run0 0 0 0 5 (190097087774079) true).map Grid.toRows)
def box22706_11_gram8_right : Option (Grid 12) := box22706_11_gram8_rightRows.map Grid.ofRows
theorem box22706_11_gram8_right_eq : splitChild? row22706Orientation.signs box22706_11_gram8_run0 0 0 0 5 (190097087774079) true = box22706_11_gram8_right := by decide +kernel

def box22706_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram7_right.bind (run row22706Orientation.signs 3 0xa341a1544351))).map Grid.toRows)
def box22706_11_gram27_run0 : Option (Grid 12) := box22706_11_gram27_run0Rows.map Grid.ofRows
theorem box22706_11_gram27_run0_eq : (box22706_11_gram7_right.bind (run row22706Orientation.signs 3 0xa341a1544351)) = box22706_11_gram27_run0 := by decide +kernel

theorem box22706_11_gram27_run : box22706_11_gram7_right.bind (run row22706Orientation.signs 3 0xa341a1544351) = box22706_11_gram27_run0 :=
  box22706_11_gram27_run0_eq

def box22706_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram27_run0 0 0 0 5 (190097087774079) false).map Grid.toRows)
def box22706_11_gram27_left : Option (Grid 12) := box22706_11_gram27_leftRows.map Grid.ofRows
theorem box22706_11_gram27_left_eq : splitChild? row22706Orientation.signs box22706_11_gram27_run0 0 0 0 5 (190097087774079) false = box22706_11_gram27_left := by decide +kernel

def box22706_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram27_run0 0 0 0 5 (190097087774079) true).map Grid.toRows)
def box22706_11_gram27_right : Option (Grid 12) := box22706_11_gram27_rightRows.map Grid.ofRows
theorem box22706_11_gram27_right_eq : splitChild? row22706Orientation.signs box22706_11_gram27_run0 0 0 0 5 (190097087774079) true = box22706_11_gram27_right := by decide +kernel

def box22706_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram0_right.bind (run row22706Orientation.signs 18 0x548784302130321021534390213032104375215321303210215321303210215321303210))).map Grid.toRows)
def box22706_11_gram48_run0 : Option (Grid 12) := box22706_11_gram48_run0Rows.map Grid.ofRows
theorem box22706_11_gram48_run0_eq : (box22706_11_gram0_right.bind (run row22706Orientation.signs 18 0x548784302130321021534390213032104375215321303210215321303210215321303210)) = box22706_11_gram48_run0 := by decide +kernel

theorem box22706_11_gram48_run : box22706_11_gram0_right.bind (run row22706Orientation.signs 18 0x548784302130321021534390213032104375215321303210215321303210215321303210) = box22706_11_gram48_run0 :=
  box22706_11_gram48_run0_eq

def box22706_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram48_run0 0 0 4 5 (155610097269169) false).map Grid.toRows)
def box22706_11_gram48_left : Option (Grid 12) := box22706_11_gram48_leftRows.map Grid.ofRows
theorem box22706_11_gram48_left_eq : splitChild? row22706Orientation.signs box22706_11_gram48_run0 0 0 4 5 (155610097269169) false = box22706_11_gram48_left := by decide +kernel

def box22706_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram48_run0 0 0 4 5 (155610097269169) true).map Grid.toRows)
def box22706_11_gram48_right : Option (Grid 12) := box22706_11_gram48_rightRows.map Grid.ofRows
theorem box22706_11_gram48_right_eq : splitChild? row22706Orientation.signs box22706_11_gram48_run0 0 0 4 5 (155610097269169) true = box22706_11_gram48_right := by decide +kernel

def box22706_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram48_left.bind (run row22706Orientation.signs 5 0x9541a3416490a1544051))).map Grid.toRows)
def box22706_11_gram49_run0 : Option (Grid 12) := box22706_11_gram49_run0Rows.map Grid.ofRows
theorem box22706_11_gram49_run0_eq : (box22706_11_gram48_left.bind (run row22706Orientation.signs 5 0x9541a3416490a1544051)) = box22706_11_gram49_run0 := by decide +kernel

theorem box22706_11_gram49_run : box22706_11_gram48_left.bind (run row22706Orientation.signs 5 0x9541a3416490a1544051) = box22706_11_gram49_run0 :=
  box22706_11_gram49_run0_eq

def box22706_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram49_run0 0 0 0 5 (171973061526451) false).map Grid.toRows)
def box22706_11_gram49_left : Option (Grid 12) := box22706_11_gram49_leftRows.map Grid.ofRows
theorem box22706_11_gram49_left_eq : splitChild? row22706Orientation.signs box22706_11_gram49_run0 0 0 0 5 (171973061526451) false = box22706_11_gram49_left := by decide +kernel

def box22706_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram49_run0 0 0 0 5 (171973061526451) true).map Grid.toRows)
def box22706_11_gram49_right : Option (Grid 12) := box22706_11_gram49_rightRows.map Grid.ofRows
theorem box22706_11_gram49_right_eq : splitChild? row22706Orientation.signs box22706_11_gram49_run0 0 0 0 5 (171973061526451) true = box22706_11_gram49_right := by decide +kernel

def box22706_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram49_right.bind (run row22706Orientation.signs 4 0x6490a05140515310))).map Grid.toRows)
def box22706_11_gram53_run0 : Option (Grid 12) := box22706_11_gram53_run0Rows.map Grid.ofRows
theorem box22706_11_gram53_run0_eq : (box22706_11_gram49_right.bind (run row22706Orientation.signs 4 0x6490a05140515310)) = box22706_11_gram53_run0 := by decide +kernel

theorem box22706_11_gram53_run : box22706_11_gram49_right.bind (run row22706Orientation.signs 4 0x6490a05140515310) = box22706_11_gram53_run0 :=
  box22706_11_gram53_run0_eq

def box22706_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram53_run0 0 0 4 5 (135726191506515) false).map Grid.toRows)
def box22706_11_gram53_left : Option (Grid 12) := box22706_11_gram53_leftRows.map Grid.ofRows
theorem box22706_11_gram53_left_eq : splitChild? row22706Orientation.signs box22706_11_gram53_run0 0 0 4 5 (135726191506515) false = box22706_11_gram53_left := by decide +kernel

def box22706_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram53_run0 0 0 4 5 (135726191506515) true).map Grid.toRows)
def box22706_11_gram53_right : Option (Grid 12) := box22706_11_gram53_rightRows.map Grid.ofRows
theorem box22706_11_gram53_right_eq : splitChild? row22706Orientation.signs box22706_11_gram53_run0 0 0 4 5 (135726191506515) true = box22706_11_gram53_right := by decide +kernel

def box22706_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_11_gram53_left.bind (run row22706Orientation.signs 3 0xa240a154a054))).map Grid.toRows)
def box22706_11_gram54_run0 : Option (Grid 12) := box22706_11_gram54_run0Rows.map Grid.ofRows
theorem box22706_11_gram54_run0_eq : (box22706_11_gram53_left.bind (run row22706Orientation.signs 3 0xa240a154a054)) = box22706_11_gram54_run0 := by decide +kernel

theorem box22706_11_gram54_run : box22706_11_gram53_left.bind (run row22706Orientation.signs 3 0xa240a154a054) = box22706_11_gram54_run0 :=
  box22706_11_gram54_run0_eq

def box22706_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram54_run0 0 0 0 5 (190097087774079) false).map Grid.toRows)
def box22706_11_gram54_left : Option (Grid 12) := box22706_11_gram54_leftRows.map Grid.ofRows
theorem box22706_11_gram54_left_eq : splitChild? row22706Orientation.signs box22706_11_gram54_run0 0 0 0 5 (190097087774079) false = box22706_11_gram54_left := by decide +kernel

def box22706_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_11_gram54_run0 0 0 0 5 (190097087774079) true).map Grid.toRows)
def box22706_11_gram54_right : Option (Grid 12) := box22706_11_gram54_rightRows.map Grid.ofRows
theorem box22706_11_gram54_right_eq : splitChild? row22706Orientation.signs box22706_11_gram54_run0 0 0 0 5 (190097087774079) true = box22706_11_gram54_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
