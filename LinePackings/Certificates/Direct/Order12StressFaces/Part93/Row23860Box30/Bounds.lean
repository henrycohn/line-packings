module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23860 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23860_30_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23860Pattern row23860Cuts (209329421742506, 209514139695972)))).map Grid.toRows)
def box23860_30_start : Option (Grid 12) := box23860_30_startRows.map Grid.ofRows
theorem box23860_30_start_eq : (some (angleStart row23860Pattern row23860Cuts (209329421742506, 209514139695972))) = box23860_30_start := by decide +kernel

def box23860_30_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_start.bind (run row23860Orientation.signs 2 0xb1857185))).map Grid.toRows)
def box23860_30_gram0_run0 : Option (Grid 12) := box23860_30_gram0_run0Rows.map Grid.ofRows
theorem box23860_30_gram0_run0_eq : (box23860_30_start.bind (run row23860Orientation.signs 2 0xb1857185)) = box23860_30_gram0_run0 := by decide +kernel

theorem box23860_30_gram0_run : box23860_30_start.bind (run row23860Orientation.signs 2 0xb1857185) = box23860_30_gram0_run0 :=
  box23860_30_gram0_run0_eq

def box23860_30_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram0_run0 0 0 1 11 (114938613013210) false).map Grid.toRows)
def box23860_30_gram0_left : Option (Grid 12) := box23860_30_gram0_leftRows.map Grid.ofRows
theorem box23860_30_gram0_left_eq : splitChild? row23860Orientation.signs box23860_30_gram0_run0 0 0 1 11 (114938613013210) false = box23860_30_gram0_left := by decide +kernel

def box23860_30_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram0_run0 0 0 1 11 (114938613013210) true).map Grid.toRows)
def box23860_30_gram0_right : Option (Grid 12) := box23860_30_gram0_rightRows.map Grid.ofRows
theorem box23860_30_gram0_right_eq : splitChild? row23860Orientation.signs box23860_30_gram0_run0 0 0 1 11 (114938613013210) true = box23860_30_gram0_right := by decide +kernel

def box23860_30_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram0_left.bind (run row23860Orientation.signs 17 0x50212130321021532130321021532130321021532130321021533210215321303210))).map Grid.toRows)
def box23860_30_gram1_run0 : Option (Grid 12) := box23860_30_gram1_run0Rows.map Grid.ofRows
theorem box23860_30_gram1_run0_eq : (box23860_30_gram0_left.bind (run row23860Orientation.signs 17 0x50212130321021532130321021532130321021532130321021533210215321303210)) = box23860_30_gram1_run0 := by decide +kernel

theorem box23860_30_gram1_run : box23860_30_gram0_left.bind (run row23860Orientation.signs 17 0x50212130321021532130321021532130321021532130321021533210215321303210) = box23860_30_gram1_run0 :=
  box23860_30_gram1_run0_eq

def box23860_30_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram1_run0 0 0 1 11 (72407492483406) false).map Grid.toRows)
def box23860_30_gram1_left : Option (Grid 12) := box23860_30_gram1_leftRows.map Grid.ofRows
theorem box23860_30_gram1_left_eq : splitChild? row23860Orientation.signs box23860_30_gram1_run0 0 0 1 11 (72407492483406) false = box23860_30_gram1_left := by decide +kernel

def box23860_30_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram1_run0 0 0 1 11 (72407492483406) true).map Grid.toRows)
def box23860_30_gram1_right : Option (Grid 12) := box23860_30_gram1_rightRows.map Grid.ofRows
theorem box23860_30_gram1_right_eq : splitChild? row23860Orientation.signs box23860_30_gram1_run0 0 0 1 11 (72407492483406) true = box23860_30_gram1_right := by decide +kernel

theorem box23860_30_gram3_run : box23860_30_gram1_right.bind (run row23860Orientation.signs 0 0x0) = box23860_30_gram1_right :=
  run_from_zero row23860Orientation.signs 0 box23860_30_gram1_right

def box23860_30_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram1_right 0 0 0 5 (168665126356882) false).map Grid.toRows)
def box23860_30_gram3_left : Option (Grid 12) := box23860_30_gram3_leftRows.map Grid.ofRows
theorem box23860_30_gram3_left_eq : splitChild? row23860Orientation.signs box23860_30_gram1_right 0 0 0 5 (168665126356882) false = box23860_30_gram3_left := by decide +kernel

def box23860_30_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram1_right 0 0 0 5 (168665126356882) true).map Grid.toRows)
def box23860_30_gram3_right : Option (Grid 12) := box23860_30_gram3_rightRows.map Grid.ofRows
theorem box23860_30_gram3_right_eq : splitChild? row23860Orientation.signs box23860_30_gram1_right 0 0 0 5 (168665126356882) true = box23860_30_gram3_right := by decide +kernel

theorem box23860_30_gram5_run : box23860_30_gram3_right.bind (run row23860Orientation.signs 0 0x0) = box23860_30_gram3_right :=
  run_from_zero row23860Orientation.signs 0 box23860_30_gram3_right

def box23860_30_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram3_right 0 0 1 11 (93673052748308) false).map Grid.toRows)
def box23860_30_gram5_left : Option (Grid 12) := box23860_30_gram5_leftRows.map Grid.ofRows
theorem box23860_30_gram5_left_eq : splitChild? row23860Orientation.signs box23860_30_gram3_right 0 0 1 11 (93673052748308) false = box23860_30_gram5_left := by decide +kernel

def box23860_30_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram3_right 0 0 1 11 (93673052748308) true).map Grid.toRows)
def box23860_30_gram5_right : Option (Grid 12) := box23860_30_gram5_rightRows.map Grid.ofRows
theorem box23860_30_gram5_right_eq : splitChild? row23860Orientation.signs box23860_30_gram3_right 0 0 1 11 (93673052748308) true = box23860_30_gram5_right := by decide +kernel

def box23860_30_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1))).map Grid.toRows)
def box23860_30_gram6_run0 : Option (Grid 12) := box23860_30_gram6_run0Rows.map Grid.ofRows
theorem box23860_30_gram6_run0_eq : (box23860_30_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1)) = box23860_30_gram6_run0 := by decide +kernel

theorem box23860_30_gram6_run : box23860_30_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1) = box23860_30_gram6_run0 :=
  box23860_30_gram6_run0_eq

def box23860_30_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram6_run0 0 0 0 5 (189089633026427) false).map Grid.toRows)
def box23860_30_gram6_left : Option (Grid 12) := box23860_30_gram6_leftRows.map Grid.ofRows
theorem box23860_30_gram6_left_eq : splitChild? row23860Orientation.signs box23860_30_gram6_run0 0 0 0 5 (189089633026427) false = box23860_30_gram6_left := by decide +kernel

def box23860_30_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram6_run0 0 0 0 5 (189089633026427) true).map Grid.toRows)
def box23860_30_gram6_right : Option (Grid 12) := box23860_30_gram6_rightRows.map Grid.ofRows
theorem box23860_30_gram6_right_eq : splitChild? row23860Orientation.signs box23860_30_gram6_run0 0 0 0 5 (189089633026427) true = box23860_30_gram6_right := by decide +kernel

def box23860_30_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram6_left.bind (run row23860Orientation.signs 1 0x8051))).map Grid.toRows)
def box23860_30_gram7_run0 : Option (Grid 12) := box23860_30_gram7_run0Rows.map Grid.ofRows
theorem box23860_30_gram7_run0_eq : (box23860_30_gram6_left.bind (run row23860Orientation.signs 1 0x8051)) = box23860_30_gram7_run0 := by decide +kernel

theorem box23860_30_gram7_run : box23860_30_gram6_left.bind (run row23860Orientation.signs 1 0x8051) = box23860_30_gram7_run0 :=
  box23860_30_gram7_run0_eq

def box23860_30_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram7_run0 0 0 1 11 (83040272615857) false).map Grid.toRows)
def box23860_30_gram7_left : Option (Grid 12) := box23860_30_gram7_leftRows.map Grid.ofRows
theorem box23860_30_gram7_left_eq : splitChild? row23860Orientation.signs box23860_30_gram7_run0 0 0 1 11 (83040272615857) false = box23860_30_gram7_left := by decide +kernel

def box23860_30_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram7_run0 0 0 1 11 (83040272615857) true).map Grid.toRows)
def box23860_30_gram7_right : Option (Grid 12) := box23860_30_gram7_rightRows.map Grid.ofRows
theorem box23860_30_gram7_right_eq : splitChild? row23860Orientation.signs box23860_30_gram7_run0 0 0 1 11 (83040272615857) true = box23860_30_gram7_right := by decide +kernel

def box23860_30_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram7_left.bind (run row23860Orientation.signs 6 0x6052654061b5a5b442534051))).map Grid.toRows)
def box23860_30_gram8_run0 : Option (Grid 12) := box23860_30_gram8_run0Rows.map Grid.ofRows
theorem box23860_30_gram8_run0_eq : (box23860_30_gram7_left.bind (run row23860Orientation.signs 6 0x6052654061b5a5b442534051)) = box23860_30_gram8_run0 := by decide +kernel

theorem box23860_30_gram8_run : box23860_30_gram7_left.bind (run row23860Orientation.signs 6 0x6052654061b5a5b442534051) = box23860_30_gram8_run0 :=
  box23860_30_gram8_run0_eq

def box23860_30_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram8_run0 0 0 0 5 (178877379691654) false).map Grid.toRows)
def box23860_30_gram8_left : Option (Grid 12) := box23860_30_gram8_leftRows.map Grid.ofRows
theorem box23860_30_gram8_left_eq : splitChild? row23860Orientation.signs box23860_30_gram8_run0 0 0 0 5 (178877379691654) false = box23860_30_gram8_left := by decide +kernel

def box23860_30_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram8_run0 0 0 0 5 (178877379691654) true).map Grid.toRows)
def box23860_30_gram8_right : Option (Grid 12) := box23860_30_gram8_rightRows.map Grid.ofRows
theorem box23860_30_gram8_right_eq : splitChild? row23860Orientation.signs box23860_30_gram8_run0 0 0 0 5 (178877379691654) true = box23860_30_gram8_right := by decide +kernel

def box23860_30_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram8_right.bind (run row23860Orientation.signs 9 0x703232407385425343514321215095305310))).map Grid.toRows)
def box23860_30_gram18_run0 : Option (Grid 12) := box23860_30_gram18_run0Rows.map Grid.ofRows
theorem box23860_30_gram18_run0_eq : (box23860_30_gram8_right.bind (run row23860Orientation.signs 9 0x703232407385425343514321215095305310)) = box23860_30_gram18_run0 := by decide +kernel

theorem box23860_30_gram18_run : box23860_30_gram8_right.bind (run row23860Orientation.signs 9 0x703232407385425343514321215095305310) = box23860_30_gram18_run0 :=
  box23860_30_gram18_run0_eq

def box23860_30_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram18_run0 0 0 1 11 (77723882549631) false).map Grid.toRows)
def box23860_30_gram18_left : Option (Grid 12) := box23860_30_gram18_leftRows.map Grid.ofRows
theorem box23860_30_gram18_left_eq : splitChild? row23860Orientation.signs box23860_30_gram18_run0 0 0 1 11 (77723882549631) false = box23860_30_gram18_left := by decide +kernel

def box23860_30_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram18_run0 0 0 1 11 (77723882549631) true).map Grid.toRows)
def box23860_30_gram18_right : Option (Grid 12) := box23860_30_gram18_rightRows.map Grid.ofRows
theorem box23860_30_gram18_right_eq : splitChild? row23860Orientation.signs box23860_30_gram18_run0 0 0 1 11 (77723882549631) true = box23860_30_gram18_right := by decide +kernel

def box23860_30_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram7_right.bind (run row23860Orientation.signs 6 0x6052654164b061b061b5b051))).map Grid.toRows)
def box23860_30_gram29_run0 : Option (Grid 12) := box23860_30_gram29_run0Rows.map Grid.ofRows
theorem box23860_30_gram29_run0_eq : (box23860_30_gram7_right.bind (run row23860Orientation.signs 6 0x6052654164b061b061b5b051)) = box23860_30_gram29_run0 := by decide +kernel

theorem box23860_30_gram29_run : box23860_30_gram7_right.bind (run row23860Orientation.signs 6 0x6052654164b061b061b5b051) = box23860_30_gram29_run0 :=
  box23860_30_gram29_run0_eq

def box23860_30_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram29_run0 0 0 0 5 (178877379691654) false).map Grid.toRows)
def box23860_30_gram29_left : Option (Grid 12) := box23860_30_gram29_leftRows.map Grid.ofRows
theorem box23860_30_gram29_left_eq : splitChild? row23860Orientation.signs box23860_30_gram29_run0 0 0 0 5 (178877379691654) false = box23860_30_gram29_left := by decide +kernel

def box23860_30_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram29_run0 0 0 0 5 (178877379691654) true).map Grid.toRows)
def box23860_30_gram29_right : Option (Grid 12) := box23860_30_gram29_rightRows.map Grid.ofRows
theorem box23860_30_gram29_right_eq : splitChild? row23860Orientation.signs box23860_30_gram29_run0 0 0 0 5 (178877379691654) true = box23860_30_gram29_right := by decide +kernel

def box23860_30_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram29_right.bind (run row23860Orientation.signs 3 0xa5b432505310))).map Grid.toRows)
def box23860_30_gram41_run0 : Option (Grid 12) := box23860_30_gram41_run0Rows.map Grid.ofRows
theorem box23860_30_gram41_run0_eq : (box23860_30_gram29_right.bind (run row23860Orientation.signs 3 0xa5b432505310)) = box23860_30_gram41_run0 := by decide +kernel

theorem box23860_30_gram41_run : box23860_30_gram29_right.bind (run row23860Orientation.signs 3 0xa5b432505310) = box23860_30_gram41_run0 :=
  box23860_30_gram41_run0_eq

def box23860_30_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram41_run0 0 0 1 11 (88356662682082) false).map Grid.toRows)
def box23860_30_gram41_left : Option (Grid 12) := box23860_30_gram41_leftRows.map Grid.ofRows
theorem box23860_30_gram41_left_eq : splitChild? row23860Orientation.signs box23860_30_gram41_run0 0 0 1 11 (88356662682082) false = box23860_30_gram41_left := by decide +kernel

def box23860_30_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram41_run0 0 0 1 11 (88356662682082) true).map Grid.toRows)
def box23860_30_gram41_right : Option (Grid 12) := box23860_30_gram41_rightRows.map Grid.ofRows
theorem box23860_30_gram41_right_eq : splitChild? row23860Orientation.signs box23860_30_gram41_run0 0 0 1 11 (88356662682082) true = box23860_30_gram41_right := by decide +kernel

def box23860_30_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram6_right.bind (run row23860Orientation.signs 1 0x61b5))).map Grid.toRows)
def box23860_30_gram56_run0 : Option (Grid 12) := box23860_30_gram56_run0Rows.map Grid.ofRows
theorem box23860_30_gram56_run0_eq : (box23860_30_gram6_right.bind (run row23860Orientation.signs 1 0x61b5)) = box23860_30_gram56_run0 := by decide +kernel

theorem box23860_30_gram56_run : box23860_30_gram6_right.bind (run row23860Orientation.signs 1 0x61b5) = box23860_30_gram56_run0 :=
  box23860_30_gram56_run0_eq

def box23860_30_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram56_run0 0 0 1 11 (83040272615857) false).map Grid.toRows)
def box23860_30_gram56_left : Option (Grid 12) := box23860_30_gram56_leftRows.map Grid.ofRows
theorem box23860_30_gram56_left_eq : splitChild? row23860Orientation.signs box23860_30_gram56_run0 0 0 1 11 (83040272615857) false = box23860_30_gram56_left := by decide +kernel

def box23860_30_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram56_run0 0 0 1 11 (83040272615857) true).map Grid.toRows)
def box23860_30_gram56_right : Option (Grid 12) := box23860_30_gram56_rightRows.map Grid.ofRows
theorem box23860_30_gram56_right_eq : splitChild? row23860Orientation.signs box23860_30_gram56_run0 0 0 1 11 (83040272615857) true = box23860_30_gram56_right := by decide +kernel

def box23860_30_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram56_left.bind (run row23860Orientation.signs 1 0xa5b4))).map Grid.toRows)
def box23860_30_gram57_run0 : Option (Grid 12) := box23860_30_gram57_run0Rows.map Grid.ofRows
theorem box23860_30_gram57_run0_eq : (box23860_30_gram56_left.bind (run row23860Orientation.signs 1 0xa5b4)) = box23860_30_gram57_run0 := by decide +kernel

theorem box23860_30_gram57_run : box23860_30_gram56_left.bind (run row23860Orientation.signs 1 0xa5b4) = box23860_30_gram57_run0 :=
  box23860_30_gram57_run0_eq

def box23860_30_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram57_run0 0 0 0 5 (199301886361199) false).map Grid.toRows)
def box23860_30_gram57_left : Option (Grid 12) := box23860_30_gram57_leftRows.map Grid.ofRows
theorem box23860_30_gram57_left_eq : splitChild? row23860Orientation.signs box23860_30_gram57_run0 0 0 0 5 (199301886361199) false = box23860_30_gram57_left := by decide +kernel

def box23860_30_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram57_run0 0 0 0 5 (199301886361199) true).map Grid.toRows)
def box23860_30_gram57_right : Option (Grid 12) := box23860_30_gram57_rightRows.map Grid.ofRows
theorem box23860_30_gram57_right_eq : splitChild? row23860Orientation.signs box23860_30_gram57_run0 0 0 0 5 (199301886361199) true = box23860_30_gram57_right := by decide +kernel

def box23860_30_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram57_left.bind (run row23860Orientation.signs 10 0x6543703263403240738542534351405195305310))).map Grid.toRows)
def box23860_30_gram58_run0 : Option (Grid 12) := box23860_30_gram58_run0Rows.map Grid.ofRows
theorem box23860_30_gram58_run0_eq : (box23860_30_gram57_left.bind (run row23860Orientation.signs 10 0x6543703263403240738542534351405195305310)) = box23860_30_gram58_run0 := by decide +kernel

theorem box23860_30_gram58_run : box23860_30_gram57_left.bind (run row23860Orientation.signs 10 0x6543703263403240738542534351405195305310) = box23860_30_gram58_run0 :=
  box23860_30_gram58_run0_eq

def box23860_30_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram58_run0 0 0 1 11 (77723882549631) false).map Grid.toRows)
def box23860_30_gram58_left : Option (Grid 12) := box23860_30_gram58_leftRows.map Grid.ofRows
theorem box23860_30_gram58_left_eq : splitChild? row23860Orientation.signs box23860_30_gram58_run0 0 0 1 11 (77723882549631) false = box23860_30_gram58_left := by decide +kernel

def box23860_30_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram58_run0 0 0 1 11 (77723882549631) true).map Grid.toRows)
def box23860_30_gram58_right : Option (Grid 12) := box23860_30_gram58_rightRows.map Grid.ofRows
theorem box23860_30_gram58_right_eq : splitChild? row23860Orientation.signs box23860_30_gram58_run0 0 0 1 11 (77723882549631) true = box23860_30_gram58_right := by decide +kernel

def box23860_30_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram57_right.bind (run row23860Orientation.signs 9 0x654363427032324073854253435195305310))).map Grid.toRows)
def box23860_30_gram69_run0 : Option (Grid 12) := box23860_30_gram69_run0Rows.map Grid.ofRows
theorem box23860_30_gram69_run0_eq : (box23860_30_gram57_right.bind (run row23860Orientation.signs 9 0x654363427032324073854253435195305310)) = box23860_30_gram69_run0 := by decide +kernel

theorem box23860_30_gram69_run : box23860_30_gram57_right.bind (run row23860Orientation.signs 9 0x654363427032324073854253435195305310) = box23860_30_gram69_run0 :=
  box23860_30_gram69_run0_eq

def box23860_30_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram69_run0 0 0 1 11 (77723882549631) false).map Grid.toRows)
def box23860_30_gram69_left : Option (Grid 12) := box23860_30_gram69_leftRows.map Grid.ofRows
theorem box23860_30_gram69_left_eq : splitChild? row23860Orientation.signs box23860_30_gram69_run0 0 0 1 11 (77723882549631) false = box23860_30_gram69_left := by decide +kernel

def box23860_30_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram69_run0 0 0 1 11 (77723882549631) true).map Grid.toRows)
def box23860_30_gram69_right : Option (Grid 12) := box23860_30_gram69_rightRows.map Grid.ofRows
theorem box23860_30_gram69_right_eq : splitChild? row23860Orientation.signs box23860_30_gram69_run0 0 0 1 11 (77723882549631) true = box23860_30_gram69_right := by decide +kernel

def box23860_30_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram56_right.bind (run row23860Orientation.signs 1 0xa5b4))).map Grid.toRows)
def box23860_30_gram80_run0 : Option (Grid 12) := box23860_30_gram80_run0Rows.map Grid.ofRows
theorem box23860_30_gram80_run0_eq : (box23860_30_gram56_right.bind (run row23860Orientation.signs 1 0xa5b4)) = box23860_30_gram80_run0 := by decide +kernel

theorem box23860_30_gram80_run : box23860_30_gram56_right.bind (run row23860Orientation.signs 1 0xa5b4) = box23860_30_gram80_run0 :=
  box23860_30_gram80_run0_eq

def box23860_30_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram80_run0 0 0 0 5 (199301886361199) false).map Grid.toRows)
def box23860_30_gram80_left : Option (Grid 12) := box23860_30_gram80_leftRows.map Grid.ofRows
theorem box23860_30_gram80_left_eq : splitChild? row23860Orientation.signs box23860_30_gram80_run0 0 0 0 5 (199301886361199) false = box23860_30_gram80_left := by decide +kernel

def box23860_30_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram80_run0 0 0 0 5 (199301886361199) true).map Grid.toRows)
def box23860_30_gram80_right : Option (Grid 12) := box23860_30_gram80_rightRows.map Grid.ofRows
theorem box23860_30_gram80_right_eq : splitChild? row23860Orientation.signs box23860_30_gram80_run0 0 0 0 5 (199301886361199) true = box23860_30_gram80_right := by decide +kernel

def box23860_30_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram80_left.bind (run row23860Orientation.signs 2 0x95305310))).map Grid.toRows)
def box23860_30_gram81_run0 : Option (Grid 12) := box23860_30_gram81_run0Rows.map Grid.ofRows
theorem box23860_30_gram81_run0_eq : (box23860_30_gram80_left.bind (run row23860Orientation.signs 2 0x95305310)) = box23860_30_gram81_run0 := by decide +kernel

theorem box23860_30_gram81_run : box23860_30_gram80_left.bind (run row23860Orientation.signs 2 0x95305310) = box23860_30_gram81_run0 :=
  box23860_30_gram81_run0_eq

def box23860_30_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram81_run0 0 0 1 11 (88356662682082) false).map Grid.toRows)
def box23860_30_gram81_left : Option (Grid 12) := box23860_30_gram81_leftRows.map Grid.ofRows
theorem box23860_30_gram81_left_eq : splitChild? row23860Orientation.signs box23860_30_gram81_run0 0 0 1 11 (88356662682082) false = box23860_30_gram81_left := by decide +kernel

def box23860_30_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram81_run0 0 0 1 11 (88356662682082) true).map Grid.toRows)
def box23860_30_gram81_right : Option (Grid 12) := box23860_30_gram81_rightRows.map Grid.ofRows
theorem box23860_30_gram81_right_eq : splitChild? row23860Orientation.signs box23860_30_gram81_run0 0 0 1 11 (88356662682082) true = box23860_30_gram81_right := by decide +kernel

def box23860_30_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram80_right.bind (run row23860Orientation.signs 2 0x95305310))).map Grid.toRows)
def box23860_30_gram96_run0 : Option (Grid 12) := box23860_30_gram96_run0Rows.map Grid.ofRows
theorem box23860_30_gram96_run0_eq : (box23860_30_gram80_right.bind (run row23860Orientation.signs 2 0x95305310)) = box23860_30_gram96_run0 := by decide +kernel

theorem box23860_30_gram96_run : box23860_30_gram80_right.bind (run row23860Orientation.signs 2 0x95305310) = box23860_30_gram96_run0 :=
  box23860_30_gram96_run0_eq

def box23860_30_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram96_run0 0 0 1 11 (88356662682082) false).map Grid.toRows)
def box23860_30_gram96_left : Option (Grid 12) := box23860_30_gram96_leftRows.map Grid.ofRows
theorem box23860_30_gram96_left_eq : splitChild? row23860Orientation.signs box23860_30_gram96_run0 0 0 1 11 (88356662682082) false = box23860_30_gram96_left := by decide +kernel

def box23860_30_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram96_run0 0 0 1 11 (88356662682082) true).map Grid.toRows)
def box23860_30_gram96_right : Option (Grid 12) := box23860_30_gram96_rightRows.map Grid.ofRows
theorem box23860_30_gram96_right_eq : splitChild? row23860Orientation.signs box23860_30_gram96_run0 0 0 1 11 (88356662682082) true = box23860_30_gram96_right := by decide +kernel

def box23860_30_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram96_right.bind (run row23860Orientation.signs 9 0xa37270323240738542534351405154b1b051))).map Grid.toRows)
def box23860_30_gram104_run0 : Option (Grid 12) := box23860_30_gram104_run0Rows.map Grid.ofRows
theorem box23860_30_gram104_run0_eq : (box23860_30_gram96_right.bind (run row23860Orientation.signs 9 0xa37270323240738542534351405154b1b051)) = box23860_30_gram104_run0 := by decide +kernel

theorem box23860_30_gram104_run : box23860_30_gram96_right.bind (run row23860Orientation.signs 9 0xa37270323240738542534351405154b1b051) = box23860_30_gram104_run0 :=
  box23860_30_gram104_run0_eq

def box23860_30_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram104_run0 0 0 0 5 (204408013028585) false).map Grid.toRows)
def box23860_30_gram104_left : Option (Grid 12) := box23860_30_gram104_leftRows.map Grid.ofRows
theorem box23860_30_gram104_left_eq : splitChild? row23860Orientation.signs box23860_30_gram104_run0 0 0 0 5 (204408013028585) false = box23860_30_gram104_left := by decide +kernel

def box23860_30_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram104_run0 0 0 0 5 (204408013028585) true).map Grid.toRows)
def box23860_30_gram104_right : Option (Grid 12) := box23860_30_gram104_rightRows.map Grid.ofRows
theorem box23860_30_gram104_right_eq : splitChild? row23860Orientation.signs box23860_30_gram104_run0 0 0 0 5 (204408013028585) true = box23860_30_gram104_right := by decide +kernel

def box23860_30_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram5_right.bind (run row23860Orientation.signs 1 0x4381))).map Grid.toRows)
def box23860_30_gram111_run0 : Option (Grid 12) := box23860_30_gram111_run0Rows.map Grid.ofRows
theorem box23860_30_gram111_run0_eq : (box23860_30_gram5_right.bind (run row23860Orientation.signs 1 0x4381)) = box23860_30_gram111_run0 := by decide +kernel

theorem box23860_30_gram111_run : box23860_30_gram5_right.bind (run row23860Orientation.signs 1 0x4381) = box23860_30_gram111_run0 :=
  box23860_30_gram111_run0_eq

def box23860_30_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram111_run0 0 0 0 5 (189089633026427) false).map Grid.toRows)
def box23860_30_gram111_left : Option (Grid 12) := box23860_30_gram111_leftRows.map Grid.ofRows
theorem box23860_30_gram111_left_eq : splitChild? row23860Orientation.signs box23860_30_gram111_run0 0 0 0 5 (189089633026427) false = box23860_30_gram111_left := by decide +kernel

def box23860_30_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram111_run0 0 0 0 5 (189089633026427) true).map Grid.toRows)
def box23860_30_gram111_right : Option (Grid 12) := box23860_30_gram111_rightRows.map Grid.ofRows
theorem box23860_30_gram111_right_eq : splitChild? row23860Orientation.signs box23860_30_gram111_run0 0 0 0 5 (189089633026427) true = box23860_30_gram111_right := by decide +kernel

def box23860_30_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram111_left.bind (run row23860Orientation.signs 5 0x651061b061b5b0518051))).map Grid.toRows)
def box23860_30_gram112_run0 : Option (Grid 12) := box23860_30_gram112_run0Rows.map Grid.ofRows
theorem box23860_30_gram112_run0_eq : (box23860_30_gram111_left.bind (run row23860Orientation.signs 5 0x651061b061b5b0518051)) = box23860_30_gram112_run0 := by decide +kernel

theorem box23860_30_gram112_run : box23860_30_gram111_left.bind (run row23860Orientation.signs 5 0x651061b061b5b0518051) = box23860_30_gram112_run0 :=
  box23860_30_gram112_run0_eq

def box23860_30_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram112_run0 0 0 1 11 (104305832880759) false).map Grid.toRows)
def box23860_30_gram112_left : Option (Grid 12) := box23860_30_gram112_leftRows.map Grid.ofRows
theorem box23860_30_gram112_left_eq : splitChild? row23860Orientation.signs box23860_30_gram112_run0 0 0 1 11 (104305832880759) false = box23860_30_gram112_left := by decide +kernel

def box23860_30_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram112_run0 0 0 1 11 (104305832880759) true).map Grid.toRows)
def box23860_30_gram112_right : Option (Grid 12) := box23860_30_gram112_rightRows.map Grid.ofRows
theorem box23860_30_gram112_right_eq : splitChild? row23860Orientation.signs box23860_30_gram112_run0 0 0 1 11 (104305832880759) true = box23860_30_gram112_right := by decide +kernel

def box23860_30_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram112_left.bind (run row23860Orientation.signs 3 0x4310405154b1))).map Grid.toRows)
def box23860_30_gram113_run0 : Option (Grid 12) := box23860_30_gram113_run0Rows.map Grid.ofRows
theorem box23860_30_gram113_run0_eq : (box23860_30_gram112_left.bind (run row23860Orientation.signs 3 0x4310405154b1)) = box23860_30_gram113_run0 := by decide +kernel

theorem box23860_30_gram113_run : box23860_30_gram112_left.bind (run row23860Orientation.signs 3 0x4310405154b1) = box23860_30_gram113_run0 :=
  box23860_30_gram113_run0_eq

def box23860_30_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram113_run0 0 0 0 5 (178877379691654) false).map Grid.toRows)
def box23860_30_gram113_left : Option (Grid 12) := box23860_30_gram113_leftRows.map Grid.ofRows
theorem box23860_30_gram113_left_eq : splitChild? row23860Orientation.signs box23860_30_gram113_run0 0 0 0 5 (178877379691654) false = box23860_30_gram113_left := by decide +kernel

def box23860_30_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram113_run0 0 0 0 5 (178877379691654) true).map Grid.toRows)
def box23860_30_gram113_right : Option (Grid 12) := box23860_30_gram113_rightRows.map Grid.ofRows
theorem box23860_30_gram113_right_eq : splitChild? row23860Orientation.signs box23860_30_gram113_run0 0 0 0 5 (178877379691654) true = box23860_30_gram113_right := by decide +kernel

def box23860_30_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram113_right.bind (run row23860Orientation.signs 2 0xa5b45310))).map Grid.toRows)
def box23860_30_gram121_run0 : Option (Grid 12) := box23860_30_gram121_run0Rows.map Grid.ofRows
theorem box23860_30_gram121_run0_eq : (box23860_30_gram113_right.bind (run row23860Orientation.signs 2 0xa5b45310)) = box23860_30_gram121_run0 := by decide +kernel

theorem box23860_30_gram121_run : box23860_30_gram113_right.bind (run row23860Orientation.signs 2 0xa5b45310) = box23860_30_gram121_run0 :=
  box23860_30_gram121_run0_eq

def box23860_30_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram121_run0 0 0 1 11 (98989442814533) false).map Grid.toRows)
def box23860_30_gram121_left : Option (Grid 12) := box23860_30_gram121_leftRows.map Grid.ofRows
theorem box23860_30_gram121_left_eq : splitChild? row23860Orientation.signs box23860_30_gram121_run0 0 0 1 11 (98989442814533) false = box23860_30_gram121_left := by decide +kernel

def box23860_30_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram121_run0 0 0 1 11 (98989442814533) true).map Grid.toRows)
def box23860_30_gram121_right : Option (Grid 12) := box23860_30_gram121_rightRows.map Grid.ofRows
theorem box23860_30_gram121_right_eq : splitChild? row23860Orientation.signs box23860_30_gram121_run0 0 0 1 11 (98989442814533) true = box23860_30_gram121_right := by decide +kernel

def box23860_30_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram112_right.bind (run row23860Orientation.signs 4 0xa5b4ba6461b554b1))).map Grid.toRows)
def box23860_30_gram136_run0 : Option (Grid 12) := box23860_30_gram136_run0Rows.map Grid.ofRows
theorem box23860_30_gram136_run0_eq : (box23860_30_gram112_right.bind (run row23860Orientation.signs 4 0xa5b4ba6461b554b1)) = box23860_30_gram136_run0 := by decide +kernel

theorem box23860_30_gram136_run : box23860_30_gram112_right.bind (run row23860Orientation.signs 4 0xa5b4ba6461b554b1) = box23860_30_gram136_run0 :=
  box23860_30_gram136_run0_eq

def box23860_30_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram136_run0 0 0 0 5 (178877379691654) false).map Grid.toRows)
def box23860_30_gram136_left : Option (Grid 12) := box23860_30_gram136_leftRows.map Grid.ofRows
theorem box23860_30_gram136_left_eq : splitChild? row23860Orientation.signs box23860_30_gram136_run0 0 0 0 5 (178877379691654) false = box23860_30_gram136_left := by decide +kernel

def box23860_30_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram136_run0 0 0 0 5 (178877379691654) true).map Grid.toRows)
def box23860_30_gram136_right : Option (Grid 12) := box23860_30_gram136_rightRows.map Grid.ofRows
theorem box23860_30_gram136_right_eq : splitChild? row23860Orientation.signs box23860_30_gram136_run0 0 0 0 5 (178877379691654) true = box23860_30_gram136_right := by decide +kernel

theorem box23860_30_gram147_run : box23860_30_gram111_right.bind (run row23860Orientation.signs 0 0x0) = box23860_30_gram111_right :=
  run_from_zero row23860Orientation.signs 0 box23860_30_gram111_right

def box23860_30_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram111_right 0 0 1 11 (104305832880759) false).map Grid.toRows)
def box23860_30_gram147_left : Option (Grid 12) := box23860_30_gram147_leftRows.map Grid.ofRows
theorem box23860_30_gram147_left_eq : splitChild? row23860Orientation.signs box23860_30_gram111_right 0 0 1 11 (104305832880759) false = box23860_30_gram147_left := by decide +kernel

def box23860_30_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram111_right 0 0 1 11 (104305832880759) true).map Grid.toRows)
def box23860_30_gram147_right : Option (Grid 12) := box23860_30_gram147_rightRows.map Grid.ofRows
theorem box23860_30_gram147_right_eq : splitChild? row23860Orientation.signs box23860_30_gram111_right 0 0 1 11 (104305832880759) true = box23860_30_gram147_right := by decide +kernel

def box23860_30_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram147_left.bind (run row23860Orientation.signs 2 0xa5b454b1))).map Grid.toRows)
def box23860_30_gram148_run0 : Option (Grid 12) := box23860_30_gram148_run0Rows.map Grid.ofRows
theorem box23860_30_gram148_run0_eq : (box23860_30_gram147_left.bind (run row23860Orientation.signs 2 0xa5b454b1)) = box23860_30_gram148_run0 := by decide +kernel

theorem box23860_30_gram148_run : box23860_30_gram147_left.bind (run row23860Orientation.signs 2 0xa5b454b1) = box23860_30_gram148_run0 :=
  box23860_30_gram148_run0_eq

def box23860_30_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram148_run0 0 0 0 5 (199301886361199) false).map Grid.toRows)
def box23860_30_gram148_left : Option (Grid 12) := box23860_30_gram148_leftRows.map Grid.ofRows
theorem box23860_30_gram148_left_eq : splitChild? row23860Orientation.signs box23860_30_gram148_run0 0 0 0 5 (199301886361199) false = box23860_30_gram148_left := by decide +kernel

def box23860_30_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram148_run0 0 0 0 5 (199301886361199) true).map Grid.toRows)
def box23860_30_gram148_right : Option (Grid 12) := box23860_30_gram148_rightRows.map Grid.ofRows
theorem box23860_30_gram148_right_eq : splitChild? row23860Orientation.signs box23860_30_gram148_run0 0 0 0 5 (199301886361199) true = box23860_30_gram148_right := by decide +kernel

def box23860_30_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram148_left.bind (run row23860Orientation.signs 4 0x6540614040515310))).map Grid.toRows)
def box23860_30_gram149_run0 : Option (Grid 12) := box23860_30_gram149_run0Rows.map Grid.ofRows
theorem box23860_30_gram149_run0_eq : (box23860_30_gram148_left.bind (run row23860Orientation.signs 4 0x6540614040515310)) = box23860_30_gram149_run0 := by decide +kernel

theorem box23860_30_gram149_run : box23860_30_gram148_left.bind (run row23860Orientation.signs 4 0x6540614040515310) = box23860_30_gram149_run0 :=
  box23860_30_gram149_run0_eq

def box23860_30_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram149_run0 0 0 1 11 (98989442814533) false).map Grid.toRows)
def box23860_30_gram149_left : Option (Grid 12) := box23860_30_gram149_leftRows.map Grid.ofRows
theorem box23860_30_gram149_left_eq : splitChild? row23860Orientation.signs box23860_30_gram149_run0 0 0 1 11 (98989442814533) false = box23860_30_gram149_left := by decide +kernel

def box23860_30_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram149_run0 0 0 1 11 (98989442814533) true).map Grid.toRows)
def box23860_30_gram149_right : Option (Grid 12) := box23860_30_gram149_rightRows.map Grid.ofRows
theorem box23860_30_gram149_right_eq : splitChild? row23860Orientation.signs box23860_30_gram149_run0 0 0 1 11 (98989442814533) true = box23860_30_gram149_right := by decide +kernel

def box23860_30_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram149_left.bind (run row23860Orientation.signs 19 0x94b0b960a37260424253a243a372703232407385425343514051954194b091b0b96054b1b051))).map Grid.toRows)
def box23860_30_gram150_run0 : Option (Grid 12) := box23860_30_gram150_run0Rows.map Grid.ofRows
theorem box23860_30_gram150_run0_eq : (box23860_30_gram149_left.bind (run row23860Orientation.signs 19 0x94b0b960a37260424253a243a372703232407385425343514051954194b091b0b96054b1b051)) = box23860_30_gram150_run0 := by decide +kernel

theorem box23860_30_gram150_run : box23860_30_gram149_left.bind (run row23860Orientation.signs 19 0x94b0b960a37260424253a243a372703232407385425343514051954194b091b0b96054b1b051) = box23860_30_gram150_run0 :=
  box23860_30_gram150_run0_eq

def box23860_30_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram150_run0 0 0 0 5 (194195759693813) false).map Grid.toRows)
def box23860_30_gram150_left : Option (Grid 12) := box23860_30_gram150_leftRows.map Grid.ofRows
theorem box23860_30_gram150_left_eq : splitChild? row23860Orientation.signs box23860_30_gram150_run0 0 0 0 5 (194195759693813) false = box23860_30_gram150_left := by decide +kernel

def box23860_30_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram150_run0 0 0 0 5 (194195759693813) true).map Grid.toRows)
def box23860_30_gram150_right : Option (Grid 12) := box23860_30_gram150_rightRows.map Grid.ofRows
theorem box23860_30_gram150_right_eq : splitChild? row23860Orientation.signs box23860_30_gram150_run0 0 0 0 5 (194195759693813) true = box23860_30_gram150_right := by decide +kernel

def box23860_30_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram148_right.bind (run row23860Orientation.signs 2 0x95305310))).map Grid.toRows)
def box23860_30_gram174_run0 : Option (Grid 12) := box23860_30_gram174_run0Rows.map Grid.ofRows
theorem box23860_30_gram174_run0_eq : (box23860_30_gram148_right.bind (run row23860Orientation.signs 2 0x95305310)) = box23860_30_gram174_run0 := by decide +kernel

theorem box23860_30_gram174_run : box23860_30_gram148_right.bind (run row23860Orientation.signs 2 0x95305310) = box23860_30_gram174_run0 :=
  box23860_30_gram174_run0_eq

def box23860_30_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram174_run0 0 0 1 11 (98989442814533) false).map Grid.toRows)
def box23860_30_gram174_left : Option (Grid 12) := box23860_30_gram174_leftRows.map Grid.ofRows
theorem box23860_30_gram174_left_eq : splitChild? row23860Orientation.signs box23860_30_gram174_run0 0 0 1 11 (98989442814533) false = box23860_30_gram174_left := by decide +kernel

def box23860_30_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram174_run0 0 0 1 11 (98989442814533) true).map Grid.toRows)
def box23860_30_gram174_right : Option (Grid 12) := box23860_30_gram174_rightRows.map Grid.ofRows
theorem box23860_30_gram174_right_eq : splitChild? row23860Orientation.signs box23860_30_gram174_run0 0 0 1 11 (98989442814533) true = box23860_30_gram174_right := by decide +kernel

def box23860_30_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram174_left.bind (run row23860Orientation.signs 9 0x703291b0b960324042534351405154b1b051))).map Grid.toRows)
def box23860_30_gram175_run0 : Option (Grid 12) := box23860_30_gram175_run0Rows.map Grid.ofRows
theorem box23860_30_gram175_run0_eq : (box23860_30_gram174_left.bind (run row23860Orientation.signs 9 0x703291b0b960324042534351405154b1b051)) = box23860_30_gram175_run0 := by decide +kernel

theorem box23860_30_gram175_run : box23860_30_gram174_left.bind (run row23860Orientation.signs 9 0x703291b0b960324042534351405154b1b051) = box23860_30_gram175_run0 :=
  box23860_30_gram175_run0_eq

def box23860_30_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram175_run0 0 0 0 5 (204408013028585) false).map Grid.toRows)
def box23860_30_gram175_left : Option (Grid 12) := box23860_30_gram175_leftRows.map Grid.ofRows
theorem box23860_30_gram175_left_eq : splitChild? row23860Orientation.signs box23860_30_gram175_run0 0 0 0 5 (204408013028585) false = box23860_30_gram175_left := by decide +kernel

def box23860_30_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram175_run0 0 0 0 5 (204408013028585) true).map Grid.toRows)
def box23860_30_gram175_right : Option (Grid 12) := box23860_30_gram175_rightRows.map Grid.ofRows
theorem box23860_30_gram175_right_eq : splitChild? row23860Orientation.signs box23860_30_gram175_run0 0 0 0 5 (204408013028585) true = box23860_30_gram175_right := by decide +kernel

def box23860_30_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram174_right.bind (run row23860Orientation.signs 9 0x703291b0b960324073854253435154b1b051))).map Grid.toRows)
def box23860_30_gram184_run0 : Option (Grid 12) := box23860_30_gram184_run0Rows.map Grid.ofRows
theorem box23860_30_gram184_run0_eq : (box23860_30_gram174_right.bind (run row23860Orientation.signs 9 0x703291b0b960324073854253435154b1b051)) = box23860_30_gram184_run0 := by decide +kernel

theorem box23860_30_gram184_run : box23860_30_gram174_right.bind (run row23860Orientation.signs 9 0x703291b0b960324073854253435154b1b051) = box23860_30_gram184_run0 :=
  box23860_30_gram184_run0_eq

def box23860_30_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram184_run0 0 0 0 5 (204408013028585) false).map Grid.toRows)
def box23860_30_gram184_left : Option (Grid 12) := box23860_30_gram184_leftRows.map Grid.ofRows
theorem box23860_30_gram184_left_eq : splitChild? row23860Orientation.signs box23860_30_gram184_run0 0 0 0 5 (204408013028585) false = box23860_30_gram184_left := by decide +kernel

def box23860_30_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram184_run0 0 0 0 5 (204408013028585) true).map Grid.toRows)
def box23860_30_gram184_right : Option (Grid 12) := box23860_30_gram184_rightRows.map Grid.ofRows
theorem box23860_30_gram184_right_eq : splitChild? row23860Orientation.signs box23860_30_gram184_run0 0 0 0 5 (204408013028585) true = box23860_30_gram184_right := by decide +kernel

def box23860_30_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram147_right.bind (run row23860Orientation.signs 2 0xa5b454b1))).map Grid.toRows)
def box23860_30_gram195_run0 : Option (Grid 12) := box23860_30_gram195_run0Rows.map Grid.ofRows
theorem box23860_30_gram195_run0_eq : (box23860_30_gram147_right.bind (run row23860Orientation.signs 2 0xa5b454b1)) = box23860_30_gram195_run0 := by decide +kernel

theorem box23860_30_gram195_run : box23860_30_gram147_right.bind (run row23860Orientation.signs 2 0xa5b454b1) = box23860_30_gram195_run0 :=
  box23860_30_gram195_run0_eq

def box23860_30_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram195_run0 0 0 0 5 (199301886361199) false).map Grid.toRows)
def box23860_30_gram195_left : Option (Grid 12) := box23860_30_gram195_leftRows.map Grid.ofRows
theorem box23860_30_gram195_left_eq : splitChild? row23860Orientation.signs box23860_30_gram195_run0 0 0 0 5 (199301886361199) false = box23860_30_gram195_left := by decide +kernel

def box23860_30_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram195_run0 0 0 0 5 (199301886361199) true).map Grid.toRows)
def box23860_30_gram195_right : Option (Grid 12) := box23860_30_gram195_rightRows.map Grid.ofRows
theorem box23860_30_gram195_right_eq : splitChild? row23860Orientation.signs box23860_30_gram195_run0 0 0 0 5 (199301886361199) true = box23860_30_gram195_right := by decide +kernel

def box23860_30_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram195_left.bind (run row23860Orientation.signs 3 0x738565405310))).map Grid.toRows)
def box23860_30_gram196_run0 : Option (Grid 12) := box23860_30_gram196_run0Rows.map Grid.ofRows
theorem box23860_30_gram196_run0_eq : (box23860_30_gram195_left.bind (run row23860Orientation.signs 3 0x738565405310)) = box23860_30_gram196_run0 := by decide +kernel

theorem box23860_30_gram196_run : box23860_30_gram195_left.bind (run row23860Orientation.signs 3 0x738565405310) = box23860_30_gram196_run0 :=
  box23860_30_gram196_run0_eq

def box23860_30_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram196_run0 0 0 1 11 (109622222946984) false).map Grid.toRows)
def box23860_30_gram196_left : Option (Grid 12) := box23860_30_gram196_leftRows.map Grid.ofRows
theorem box23860_30_gram196_left_eq : splitChild? row23860Orientation.signs box23860_30_gram196_run0 0 0 1 11 (109622222946984) false = box23860_30_gram196_left := by decide +kernel

def box23860_30_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram196_run0 0 0 1 11 (109622222946984) true).map Grid.toRows)
def box23860_30_gram196_right : Option (Grid 12) := box23860_30_gram196_rightRows.map Grid.ofRows
theorem box23860_30_gram196_right_eq : splitChild? row23860Orientation.signs box23860_30_gram196_run0 0 0 1 11 (109622222946984) true = box23860_30_gram196_right := by decide +kernel

def box23860_30_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram196_left.bind (run row23860Orientation.signs 13 0x703232408253425343514051954194b091b0b96061b554b1b051))).map Grid.toRows)
def box23860_30_gram197_run0 : Option (Grid 12) := box23860_30_gram197_run0Rows.map Grid.ofRows
theorem box23860_30_gram197_run0_eq : (box23860_30_gram196_left.bind (run row23860Orientation.signs 13 0x703232408253425343514051954194b091b0b96061b554b1b051)) = box23860_30_gram197_run0 := by decide +kernel

theorem box23860_30_gram197_run : box23860_30_gram196_left.bind (run row23860Orientation.signs 13 0x703232408253425343514051954194b091b0b96061b554b1b051) = box23860_30_gram197_run0 :=
  box23860_30_gram197_run0_eq

def box23860_30_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram197_run0 0 0 0 5 (194195759693813) false).map Grid.toRows)
def box23860_30_gram197_left : Option (Grid 12) := box23860_30_gram197_leftRows.map Grid.ofRows
theorem box23860_30_gram197_left_eq : splitChild? row23860Orientation.signs box23860_30_gram197_run0 0 0 0 5 (194195759693813) false = box23860_30_gram197_left := by decide +kernel

def box23860_30_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram197_run0 0 0 0 5 (194195759693813) true).map Grid.toRows)
def box23860_30_gram197_right : Option (Grid 12) := box23860_30_gram197_rightRows.map Grid.ofRows
theorem box23860_30_gram197_right_eq : splitChild? row23860Orientation.signs box23860_30_gram197_run0 0 0 0 5 (194195759693813) true = box23860_30_gram197_right := by decide +kernel

def box23860_30_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram195_right.bind (run row23860Orientation.signs 3 0x825343515310))).map Grid.toRows)
def box23860_30_gram209_run0 : Option (Grid 12) := box23860_30_gram209_run0Rows.map Grid.ofRows
theorem box23860_30_gram209_run0_eq : (box23860_30_gram195_right.bind (run row23860Orientation.signs 3 0x825343515310)) = box23860_30_gram209_run0 := by decide +kernel

theorem box23860_30_gram209_run : box23860_30_gram195_right.bind (run row23860Orientation.signs 3 0x825343515310) = box23860_30_gram209_run0 :=
  box23860_30_gram209_run0_eq

def box23860_30_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram209_run0 0 0 1 11 (109622222946984) false).map Grid.toRows)
def box23860_30_gram209_left : Option (Grid 12) := box23860_30_gram209_leftRows.map Grid.ofRows
theorem box23860_30_gram209_left_eq : splitChild? row23860Orientation.signs box23860_30_gram209_run0 0 0 1 11 (109622222946984) false = box23860_30_gram209_left := by decide +kernel

def box23860_30_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram209_run0 0 0 1 11 (109622222946984) true).map Grid.toRows)
def box23860_30_gram209_right : Option (Grid 12) := box23860_30_gram209_rightRows.map Grid.ofRows
theorem box23860_30_gram209_right_eq : splitChild? row23860Orientation.signs box23860_30_gram209_run0 0 0 1 11 (109622222946984) true = box23860_30_gram209_right := by decide +kernel

def box23860_30_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram209_left.bind (run row23860Orientation.signs 13 0xa37270323240425395434051954194b091b0b96061b554b1b051))).map Grid.toRows)
def box23860_30_gram210_run0 : Option (Grid 12) := box23860_30_gram210_run0Rows.map Grid.ofRows
theorem box23860_30_gram210_run0_eq : (box23860_30_gram209_left.bind (run row23860Orientation.signs 13 0xa37270323240425395434051954194b091b0b96061b554b1b051)) = box23860_30_gram210_run0 := by decide +kernel

theorem box23860_30_gram210_run : box23860_30_gram209_left.bind (run row23860Orientation.signs 13 0xa37270323240425395434051954194b091b0b96061b554b1b051) = box23860_30_gram210_run0 :=
  box23860_30_gram210_run0_eq

def box23860_30_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram210_run0 0 0 0 5 (204408013028585) false).map Grid.toRows)
def box23860_30_gram210_left : Option (Grid 12) := box23860_30_gram210_leftRows.map Grid.ofRows
theorem box23860_30_gram210_left_eq : splitChild? row23860Orientation.signs box23860_30_gram210_run0 0 0 0 5 (204408013028585) false = box23860_30_gram210_left := by decide +kernel

def box23860_30_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram210_run0 0 0 0 5 (204408013028585) true).map Grid.toRows)
def box23860_30_gram210_right : Option (Grid 12) := box23860_30_gram210_rightRows.map Grid.ofRows
theorem box23860_30_gram210_right_eq : splitChild? row23860Orientation.signs box23860_30_gram210_run0 0 0 0 5 (204408013028585) true = box23860_30_gram210_right := by decide +kernel

def box23860_30_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram209_right.bind (run row23860Orientation.signs 18 0x4253a3727032324073854253843243514051954194b091b0b960324061b5425354b1b051))).map Grid.toRows)
def box23860_30_gram223_run0 : Option (Grid 12) := box23860_30_gram223_run0Rows.map Grid.ofRows
theorem box23860_30_gram223_run0_eq : (box23860_30_gram209_right.bind (run row23860Orientation.signs 18 0x4253a3727032324073854253843243514051954194b091b0b960324061b5425354b1b051)) = box23860_30_gram223_run0 := by decide +kernel

theorem box23860_30_gram223_run : box23860_30_gram209_right.bind (run row23860Orientation.signs 18 0x4253a3727032324073854253843243514051954194b091b0b960324061b5425354b1b051) = box23860_30_gram223_run0 :=
  box23860_30_gram223_run0_eq

def box23860_30_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram223_run0 0 0 0 5 (204408013028585) false).map Grid.toRows)
def box23860_30_gram223_left : Option (Grid 12) := box23860_30_gram223_leftRows.map Grid.ofRows
theorem box23860_30_gram223_left_eq : splitChild? row23860Orientation.signs box23860_30_gram223_run0 0 0 0 5 (204408013028585) false = box23860_30_gram223_left := by decide +kernel

def box23860_30_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram223_run0 0 0 0 5 (204408013028585) true).map Grid.toRows)
def box23860_30_gram223_right : Option (Grid 12) := box23860_30_gram223_rightRows.map Grid.ofRows
theorem box23860_30_gram223_right_eq : splitChild? row23860Orientation.signs box23860_30_gram223_run0 0 0 0 5 (204408013028585) true = box23860_30_gram223_right := by decide +kernel

def box23860_30_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram0_right.bind (run row23860Orientation.signs 16 0x5021213032102153213032102153213032102153213032102153213032102153))).map Grid.toRows)
def box23860_30_gram230_run0 : Option (Grid 12) := box23860_30_gram230_run0Rows.map Grid.ofRows
theorem box23860_30_gram230_run0_eq : (box23860_30_gram0_right.bind (run row23860Orientation.signs 16 0x5021213032102153213032102153213032102153213032102153213032102153)) = box23860_30_gram230_run0 := by decide +kernel

theorem box23860_30_gram230_run : box23860_30_gram0_right.bind (run row23860Orientation.signs 16 0x5021213032102153213032102153213032102153213032102153213032102153) = box23860_30_gram230_run0 :=
  box23860_30_gram230_run0_eq

def box23860_30_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram230_run0 0 0 1 11 (157469733543014) false).map Grid.toRows)
def box23860_30_gram230_left : Option (Grid 12) := box23860_30_gram230_leftRows.map Grid.ofRows
theorem box23860_30_gram230_left_eq : splitChild? row23860Orientation.signs box23860_30_gram230_run0 0 0 1 11 (157469733543014) false = box23860_30_gram230_left := by decide +kernel

def box23860_30_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram230_run0 0 0 1 11 (157469733543014) true).map Grid.toRows)
def box23860_30_gram230_right : Option (Grid 12) := box23860_30_gram230_rightRows.map Grid.ofRows
theorem box23860_30_gram230_right_eq : splitChild? row23860Orientation.signs box23860_30_gram230_run0 0 0 1 11 (157469733543014) true = box23860_30_gram230_right := by decide +kernel

theorem box23860_30_gram231_run : box23860_30_gram230_left.bind (run row23860Orientation.signs 0 0x0) = box23860_30_gram230_left :=
  run_from_zero row23860Orientation.signs 0 box23860_30_gram230_left

def box23860_30_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram230_left 0 0 0 5 (168665126356882) false).map Grid.toRows)
def box23860_30_gram231_left : Option (Grid 12) := box23860_30_gram231_leftRows.map Grid.ofRows
theorem box23860_30_gram231_left_eq : splitChild? row23860Orientation.signs box23860_30_gram230_left 0 0 0 5 (168665126356882) false = box23860_30_gram231_left := by decide +kernel

def box23860_30_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram230_left 0 0 0 5 (168665126356882) true).map Grid.toRows)
def box23860_30_gram231_right : Option (Grid 12) := box23860_30_gram231_rightRows.map Grid.ofRows
theorem box23860_30_gram231_right_eq : splitChild? row23860Orientation.signs box23860_30_gram230_left 0 0 0 5 (168665126356882) true = box23860_30_gram231_right := by decide +kernel

theorem box23860_30_gram233_run : box23860_30_gram231_right.bind (run row23860Orientation.signs 0 0x0) = box23860_30_gram231_right :=
  run_from_zero row23860Orientation.signs 0 box23860_30_gram231_right

def box23860_30_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram231_right 0 0 1 11 (136204173278112) false).map Grid.toRows)
def box23860_30_gram233_left : Option (Grid 12) := box23860_30_gram233_leftRows.map Grid.ofRows
theorem box23860_30_gram233_left_eq : splitChild? row23860Orientation.signs box23860_30_gram231_right 0 0 1 11 (136204173278112) false = box23860_30_gram233_left := by decide +kernel

def box23860_30_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram231_right 0 0 1 11 (136204173278112) true).map Grid.toRows)
def box23860_30_gram233_right : Option (Grid 12) := box23860_30_gram233_rightRows.map Grid.ofRows
theorem box23860_30_gram233_right_eq : splitChild? row23860Orientation.signs box23860_30_gram231_right 0 0 1 11 (136204173278112) true = box23860_30_gram233_right := by decide +kernel

def box23860_30_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram233_left.bind (run row23860Orientation.signs 3 0x61b5654054b1))).map Grid.toRows)
def box23860_30_gram234_run0 : Option (Grid 12) := box23860_30_gram234_run0Rows.map Grid.ofRows
theorem box23860_30_gram234_run0_eq : (box23860_30_gram233_left.bind (run row23860Orientation.signs 3 0x61b5654054b1)) = box23860_30_gram234_run0 := by decide +kernel

theorem box23860_30_gram234_run : box23860_30_gram233_left.bind (run row23860Orientation.signs 3 0x61b5654054b1) = box23860_30_gram234_run0 :=
  box23860_30_gram234_run0_eq

def box23860_30_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram234_run0 0 0 0 5 (189089633026427) false).map Grid.toRows)
def box23860_30_gram234_left : Option (Grid 12) := box23860_30_gram234_leftRows.map Grid.ofRows
theorem box23860_30_gram234_left_eq : splitChild? row23860Orientation.signs box23860_30_gram234_run0 0 0 0 5 (189089633026427) false = box23860_30_gram234_left := by decide +kernel

def box23860_30_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram234_run0 0 0 0 5 (189089633026427) true).map Grid.toRows)
def box23860_30_gram234_right : Option (Grid 12) := box23860_30_gram234_rightRows.map Grid.ofRows
theorem box23860_30_gram234_right_eq : splitChild? row23860Orientation.signs box23860_30_gram234_run0 0 0 0 5 (189089633026427) true = box23860_30_gram234_right := by decide +kernel

def box23860_30_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram234_right.bind (run row23860Orientation.signs 2 0x73855310))).map Grid.toRows)
def box23860_30_gram242_run0 : Option (Grid 12) := box23860_30_gram242_run0Rows.map Grid.ofRows
theorem box23860_30_gram242_run0_eq : (box23860_30_gram234_right.bind (run row23860Orientation.signs 2 0x73855310)) = box23860_30_gram242_run0 := by decide +kernel

theorem box23860_30_gram242_run : box23860_30_gram234_right.bind (run row23860Orientation.signs 2 0x73855310) = box23860_30_gram242_run0 :=
  box23860_30_gram242_run0_eq

def box23860_30_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram242_run0 0 0 1 11 (125571393145661) false).map Grid.toRows)
def box23860_30_gram242_left : Option (Grid 12) := box23860_30_gram242_leftRows.map Grid.ofRows
theorem box23860_30_gram242_left_eq : splitChild? row23860Orientation.signs box23860_30_gram242_run0 0 0 1 11 (125571393145661) false = box23860_30_gram242_left := by decide +kernel

def box23860_30_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram242_run0 0 0 1 11 (125571393145661) true).map Grid.toRows)
def box23860_30_gram242_right : Option (Grid 12) := box23860_30_gram242_rightRows.map Grid.ofRows
theorem box23860_30_gram242_right_eq : splitChild? row23860Orientation.signs box23860_30_gram242_run0 0 0 1 11 (125571393145661) true = box23860_30_gram242_right := by decide +kernel

def box23860_30_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram242_left.bind (run row23860Orientation.signs 2 0xa5b454b1))).map Grid.toRows)
def box23860_30_gram243_run0 : Option (Grid 12) := box23860_30_gram243_run0Rows.map Grid.ofRows
theorem box23860_30_gram243_run0_eq : (box23860_30_gram242_left.bind (run row23860Orientation.signs 2 0xa5b454b1)) = box23860_30_gram243_run0 := by decide +kernel

theorem box23860_30_gram243_run : box23860_30_gram242_left.bind (run row23860Orientation.signs 2 0xa5b454b1) = box23860_30_gram243_run0 :=
  box23860_30_gram243_run0_eq

def box23860_30_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram243_run0 0 0 0 5 (199301886361199) false).map Grid.toRows)
def box23860_30_gram243_left : Option (Grid 12) := box23860_30_gram243_leftRows.map Grid.ofRows
theorem box23860_30_gram243_left_eq : splitChild? row23860Orientation.signs box23860_30_gram243_run0 0 0 0 5 (199301886361199) false = box23860_30_gram243_left := by decide +kernel

def box23860_30_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram243_run0 0 0 0 5 (199301886361199) true).map Grid.toRows)
def box23860_30_gram243_right : Option (Grid 12) := box23860_30_gram243_rightRows.map Grid.ofRows
theorem box23860_30_gram243_right_eq : splitChild? row23860Orientation.signs box23860_30_gram243_run0 0 0 0 5 (199301886361199) true = box23860_30_gram243_right := by decide +kernel

def box23860_30_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram243_right.bind (run row23860Orientation.signs 3 0x845343515310))).map Grid.toRows)
def box23860_30_gram251_run0 : Option (Grid 12) := box23860_30_gram251_run0Rows.map Grid.ofRows
theorem box23860_30_gram251_run0_eq : (box23860_30_gram243_right.bind (run row23860Orientation.signs 3 0x845343515310)) = box23860_30_gram251_run0 := by decide +kernel

theorem box23860_30_gram251_run : box23860_30_gram243_right.bind (run row23860Orientation.signs 3 0x845343515310) = box23860_30_gram251_run0 :=
  box23860_30_gram251_run0_eq

def box23860_30_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram251_run0 0 0 1 11 (120255003079435) false).map Grid.toRows)
def box23860_30_gram251_left : Option (Grid 12) := box23860_30_gram251_leftRows.map Grid.ofRows
theorem box23860_30_gram251_left_eq : splitChild? row23860Orientation.signs box23860_30_gram251_run0 0 0 1 11 (120255003079435) false = box23860_30_gram251_left := by decide +kernel

def box23860_30_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram251_run0 0 0 1 11 (120255003079435) true).map Grid.toRows)
def box23860_30_gram251_right : Option (Grid 12) := box23860_30_gram251_rightRows.map Grid.ofRows
theorem box23860_30_gram251_right_eq : splitChild? row23860Orientation.signs box23860_30_gram251_run0 0 0 1 11 (120255003079435) true = box23860_30_gram251_right := by decide +kernel

def box23860_30_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram242_right.bind (run row23860Orientation.signs 4 0x61b061b554b1b051))).map Grid.toRows)
def box23860_30_gram262_run0 : Option (Grid 12) := box23860_30_gram262_run0Rows.map Grid.ofRows
theorem box23860_30_gram262_run0_eq : (box23860_30_gram242_right.bind (run row23860Orientation.signs 4 0x61b061b554b1b051)) = box23860_30_gram262_run0 := by decide +kernel

theorem box23860_30_gram262_run : box23860_30_gram242_right.bind (run row23860Orientation.signs 4 0x61b061b554b1b051) = box23860_30_gram262_run0 :=
  box23860_30_gram262_run0_eq

def box23860_30_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram262_run0 0 0 0 5 (199301886361199) false).map Grid.toRows)
def box23860_30_gram262_left : Option (Grid 12) := box23860_30_gram262_leftRows.map Grid.ofRows
theorem box23860_30_gram262_left_eq : splitChild? row23860Orientation.signs box23860_30_gram262_run0 0 0 0 5 (199301886361199) false = box23860_30_gram262_left := by decide +kernel

def box23860_30_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram262_run0 0 0 0 5 (199301886361199) true).map Grid.toRows)
def box23860_30_gram262_right : Option (Grid 12) := box23860_30_gram262_rightRows.map Grid.ofRows
theorem box23860_30_gram262_right_eq : splitChild? row23860Orientation.signs box23860_30_gram262_run0 0 0 0 5 (199301886361199) true = box23860_30_gram262_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
