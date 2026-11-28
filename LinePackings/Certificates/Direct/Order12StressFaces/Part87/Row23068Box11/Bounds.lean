module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23068 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23068_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23068Pattern row23068Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box23068_11_start : Option (Grid 12) := box23068_11_startRows.map Grid.ofRows
theorem box23068_11_start_eq : (some (angleStart row23068Pattern row23068Cuts (207851678114774, 208221114021707))) = box23068_11_start := by decide +kernel

def box23068_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_start.bind (run row23068Orientation.signs 3 0x8273b4814390))).map Grid.toRows)
def box23068_11_gram0_run0 : Option (Grid 12) := box23068_11_gram0_run0Rows.map Grid.ofRows
theorem box23068_11_gram0_run0_eq : (box23068_11_start.bind (run row23068Orientation.signs 3 0x8273b4814390)) = box23068_11_gram0_run0 := by decide +kernel

theorem box23068_11_gram0_run : box23068_11_start.bind (run row23068Orientation.signs 3 0x8273b4814390) = box23068_11_gram0_run0 :=
  box23068_11_gram0_run0_eq

def box23068_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram0_run0 0 0 1 11 (83292127491669) false).map Grid.toRows)
def box23068_11_gram0_left : Option (Grid 12) := box23068_11_gram0_leftRows.map Grid.ofRows
theorem box23068_11_gram0_left_eq : splitChild? row23068Orientation.signs box23068_11_gram0_run0 0 0 1 11 (83292127491669) false = box23068_11_gram0_left := by decide +kernel

def box23068_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram0_run0 0 0 1 11 (83292127491669) true).map Grid.toRows)
def box23068_11_gram0_right : Option (Grid 12) := box23068_11_gram0_rightRows.map Grid.ofRows
theorem box23068_11_gram0_right_eq : splitChild? row23068Orientation.signs box23068_11_gram0_run0 0 0 1 11 (83292127491669) true = box23068_11_gram0_right := by decide +kernel

def box23068_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram0_left.bind (run row23068Orientation.signs 19 0x5021213071203210215370322130321021532130321021532130321021533210215321303210))).map Grid.toRows)
def box23068_11_gram1_run0 : Option (Grid 12) := box23068_11_gram1_run0Rows.map Grid.ofRows
theorem box23068_11_gram1_run0_eq : (box23068_11_gram0_left.bind (run row23068Orientation.signs 19 0x5021213071203210215370322130321021532130321021532130321021533210215321303210)) = box23068_11_gram1_run0 := by decide +kernel

theorem box23068_11_gram1_run : box23068_11_gram0_left.bind (run row23068Orientation.signs 19 0x5021213071203210215370322130321021532130321021532130321021533210215321303210) = box23068_11_gram1_run0 :=
  box23068_11_gram1_run0_eq

def box23068_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram1_run0 0 0 0 5 (165254104490454) false).map Grid.toRows)
def box23068_11_gram1_left : Option (Grid 12) := box23068_11_gram1_leftRows.map Grid.ofRows
theorem box23068_11_gram1_left_eq : splitChild? row23068Orientation.signs box23068_11_gram1_run0 0 0 0 5 (165254104490454) false = box23068_11_gram1_left := by decide +kernel

def box23068_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram1_run0 0 0 0 5 (165254104490454) true).map Grid.toRows)
def box23068_11_gram1_right : Option (Grid 12) := box23068_11_gram1_rightRows.map Grid.ofRows
theorem box23068_11_gram1_right_eq : splitChild? row23068Orientation.signs box23068_11_gram1_run0 0 0 0 5 (165254104490454) true = box23068_11_gram1_right := by decide +kernel

theorem box23068_11_gram3_run : box23068_11_gram1_right.bind (run row23068Orientation.signs 0 0x0) = box23068_11_gram1_right :=
  run_from_zero row23068Orientation.signs 0 box23068_11_gram1_right

def box23068_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram1_right 0 0 1 11 (54394048948383) false).map Grid.toRows)
def box23068_11_gram3_left : Option (Grid 12) := box23068_11_gram3_leftRows.map Grid.ofRows
theorem box23068_11_gram3_left_eq : splitChild? row23068Orientation.signs box23068_11_gram1_right 0 0 1 11 (54394048948383) false = box23068_11_gram3_left := by decide +kernel

def box23068_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram1_right 0 0 1 11 (54394048948383) true).map Grid.toRows)
def box23068_11_gram3_right : Option (Grid 12) := box23068_11_gram3_rightRows.map Grid.ofRows
theorem box23068_11_gram3_right_eq : splitChild? row23068Orientation.signs box23068_11_gram1_right 0 0 1 11 (54394048948383) true = box23068_11_gram3_right := by decide +kernel

def box23068_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram3_left.bind (run row23068Orientation.signs 4 0x54b1b941b460b051))).map Grid.toRows)
def box23068_11_gram4_run0 : Option (Grid 12) := box23068_11_gram4_run0Rows.map Grid.ofRows
theorem box23068_11_gram4_run0_eq : (box23068_11_gram3_left.bind (run row23068Orientation.signs 4 0x54b1b941b460b051)) = box23068_11_gram4_run0 := by decide +kernel

theorem box23068_11_gram4_run : box23068_11_gram3_left.bind (run row23068Orientation.signs 4 0x54b1b941b460b051) = box23068_11_gram4_run0 :=
  box23068_11_gram4_run0_eq

def box23068_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram4_run0 0 0 0 5 (186737609256080) false).map Grid.toRows)
def box23068_11_gram4_left : Option (Grid 12) := box23068_11_gram4_leftRows.map Grid.ofRows
theorem box23068_11_gram4_left_eq : splitChild? row23068Orientation.signs box23068_11_gram4_run0 0 0 0 5 (186737609256080) false = box23068_11_gram4_left := by decide +kernel

def box23068_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram4_run0 0 0 0 5 (186737609256080) true).map Grid.toRows)
def box23068_11_gram4_right : Option (Grid 12) := box23068_11_gram4_rightRows.map Grid.ofRows
theorem box23068_11_gram4_right_eq : splitChild? row23068Orientation.signs box23068_11_gram4_run0 0 0 0 5 (186737609256080) true = box23068_11_gram4_right := by decide +kernel

def box23068_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram3_right.bind (run row23068Orientation.signs 1 0x85b1))).map Grid.toRows)
def box23068_11_gram25_run0 : Option (Grid 12) := box23068_11_gram25_run0Rows.map Grid.ofRows
theorem box23068_11_gram25_run0_eq : (box23068_11_gram3_right.bind (run row23068Orientation.signs 1 0x85b1)) = box23068_11_gram25_run0 := by decide +kernel

theorem box23068_11_gram25_run : box23068_11_gram3_right.bind (run row23068Orientation.signs 1 0x85b1) = box23068_11_gram25_run0 :=
  box23068_11_gram25_run0_eq

def box23068_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram25_run0 0 0 0 5 (186737609256080) false).map Grid.toRows)
def box23068_11_gram25_left : Option (Grid 12) := box23068_11_gram25_leftRows.map Grid.ofRows
theorem box23068_11_gram25_left_eq : splitChild? row23068Orientation.signs box23068_11_gram25_run0 0 0 0 5 (186737609256080) false = box23068_11_gram25_left := by decide +kernel

def box23068_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram25_run0 0 0 0 5 (186737609256080) true).map Grid.toRows)
def box23068_11_gram25_right : Option (Grid 12) := box23068_11_gram25_rightRows.map Grid.ofRows
theorem box23068_11_gram25_right_eq : splitChild? row23068Orientation.signs box23068_11_gram25_run0 0 0 0 5 (186737609256080) true = box23068_11_gram25_right := by decide +kernel

def box23068_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram25_left.bind (run row23068Orientation.signs 3 0x805132505310))).map Grid.toRows)
def box23068_11_gram26_run0 : Option (Grid 12) := box23068_11_gram26_run0Rows.map Grid.ofRows
theorem box23068_11_gram26_run0_eq : (box23068_11_gram25_left.bind (run row23068Orientation.signs 3 0x805132505310)) = box23068_11_gram26_run0 := by decide +kernel

theorem box23068_11_gram26_run : box23068_11_gram25_left.bind (run row23068Orientation.signs 3 0x805132505310) = box23068_11_gram26_run0 :=
  box23068_11_gram26_run0_eq

def box23068_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram26_run0 0 0 1 11 (68843088220026) false).map Grid.toRows)
def box23068_11_gram26_left : Option (Grid 12) := box23068_11_gram26_leftRows.map Grid.ofRows
theorem box23068_11_gram26_left_eq : splitChild? row23068Orientation.signs box23068_11_gram26_run0 0 0 1 11 (68843088220026) false = box23068_11_gram26_left := by decide +kernel

def box23068_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram26_run0 0 0 1 11 (68843088220026) true).map Grid.toRows)
def box23068_11_gram26_right : Option (Grid 12) := box23068_11_gram26_rightRows.map Grid.ofRows
theorem box23068_11_gram26_right_eq : splitChild? row23068Orientation.signs box23068_11_gram26_run0 0 0 1 11 (68843088220026) true = box23068_11_gram26_right := by decide +kernel

def box23068_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram25_right.bind (run row23068Orientation.signs 2 0x61b57150))).map Grid.toRows)
def box23068_11_gram47_run0 : Option (Grid 12) := box23068_11_gram47_run0Rows.map Grid.ofRows
theorem box23068_11_gram47_run0_eq : (box23068_11_gram25_right.bind (run row23068Orientation.signs 2 0x61b57150)) = box23068_11_gram47_run0 := by decide +kernel

theorem box23068_11_gram47_run : box23068_11_gram25_right.bind (run row23068Orientation.signs 2 0x61b57150) = box23068_11_gram47_run0 :=
  box23068_11_gram47_run0_eq

def box23068_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram47_run0 0 0 1 11 (68843088220026) false).map Grid.toRows)
def box23068_11_gram47_left : Option (Grid 12) := box23068_11_gram47_leftRows.map Grid.ofRows
theorem box23068_11_gram47_left_eq : splitChild? row23068Orientation.signs box23068_11_gram47_run0 0 0 1 11 (68843088220026) false = box23068_11_gram47_left := by decide +kernel

def box23068_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram47_run0 0 0 1 11 (68843088220026) true).map Grid.toRows)
def box23068_11_gram47_right : Option (Grid 12) := box23068_11_gram47_rightRows.map Grid.ofRows
theorem box23068_11_gram47_right_eq : splitChild? row23068Orientation.signs box23068_11_gram47_run0 0 0 1 11 (68843088220026) true = box23068_11_gram47_right := by decide +kernel

def box23068_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram0_right.bind (run row23068Orientation.signs 19 0x5021213071203210215321303210215370322130321021532130321021533210215321303210))).map Grid.toRows)
def box23068_11_gram74_run0 : Option (Grid 12) := box23068_11_gram74_run0Rows.map Grid.ofRows
theorem box23068_11_gram74_run0_eq : (box23068_11_gram0_right.bind (run row23068Orientation.signs 19 0x5021213071203210215321303210215370322130321021532130321021533210215321303210)) = box23068_11_gram74_run0 := by decide +kernel

theorem box23068_11_gram74_run : box23068_11_gram0_right.bind (run row23068Orientation.signs 19 0x5021213071203210215321303210215370322130321021532130321021533210215321303210) = box23068_11_gram74_run0 :=
  box23068_11_gram74_run0_eq

def box23068_11_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram74_run0 0 0 0 5 (165254104490454) false).map Grid.toRows)
def box23068_11_gram74_left : Option (Grid 12) := box23068_11_gram74_leftRows.map Grid.ofRows
theorem box23068_11_gram74_left_eq : splitChild? row23068Orientation.signs box23068_11_gram74_run0 0 0 0 5 (165254104490454) false = box23068_11_gram74_left := by decide +kernel

def box23068_11_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram74_run0 0 0 0 5 (165254104490454) true).map Grid.toRows)
def box23068_11_gram74_right : Option (Grid 12) := box23068_11_gram74_rightRows.map Grid.ofRows
theorem box23068_11_gram74_right_eq : splitChild? row23068Orientation.signs box23068_11_gram74_run0 0 0 0 5 (165254104490454) true = box23068_11_gram74_right := by decide +kernel

theorem box23068_11_gram76_run : box23068_11_gram74_right.bind (run row23068Orientation.signs 0 0x0) = box23068_11_gram74_right :=
  run_from_zero row23068Orientation.signs 0 box23068_11_gram74_right

def box23068_11_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram74_right 0 0 1 11 (110911517575509) false).map Grid.toRows)
def box23068_11_gram76_left : Option (Grid 12) := box23068_11_gram76_leftRows.map Grid.ofRows
theorem box23068_11_gram76_left_eq : splitChild? row23068Orientation.signs box23068_11_gram74_right 0 0 1 11 (110911517575509) false = box23068_11_gram76_left := by decide +kernel

def box23068_11_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram74_right 0 0 1 11 (110911517575509) true).map Grid.toRows)
def box23068_11_gram76_right : Option (Grid 12) := box23068_11_gram76_rightRows.map Grid.ofRows
theorem box23068_11_gram76_right_eq : splitChild? row23068Orientation.signs box23068_11_gram74_right 0 0 1 11 (110911517575509) true = box23068_11_gram76_right := by decide +kernel

theorem box23068_11_gram77_run : box23068_11_gram76_left.bind (run row23068Orientation.signs 0 0x0) = box23068_11_gram76_left :=
  run_from_zero row23068Orientation.signs 0 box23068_11_gram76_left

def box23068_11_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram76_left 0 0 0 5 (186737609256080) false).map Grid.toRows)
def box23068_11_gram77_left : Option (Grid 12) := box23068_11_gram77_leftRows.map Grid.ofRows
theorem box23068_11_gram77_left_eq : splitChild? row23068Orientation.signs box23068_11_gram76_left 0 0 0 5 (186737609256080) false = box23068_11_gram77_left := by decide +kernel

def box23068_11_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram76_left 0 0 0 5 (186737609256080) true).map Grid.toRows)
def box23068_11_gram77_right : Option (Grid 12) := box23068_11_gram77_rightRows.map Grid.ofRows
theorem box23068_11_gram77_right_eq : splitChild? row23068Orientation.signs box23068_11_gram76_left 0 0 0 5 (186737609256080) true = box23068_11_gram77_right := by decide +kernel

def box23068_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram77_left.bind (run row23068Orientation.signs 14 0xb75260522130651032106052651061b5605265b061b0b251b0512150))).map Grid.toRows)
def box23068_11_gram78_run0 : Option (Grid 12) := box23068_11_gram78_run0Rows.map Grid.ofRows
theorem box23068_11_gram78_run0_eq : (box23068_11_gram77_left.bind (run row23068Orientation.signs 14 0xb75260522130651032106052651061b5605265b061b0b251b0512150)) = box23068_11_gram78_run0 := by decide +kernel

theorem box23068_11_gram78_run : box23068_11_gram77_left.bind (run row23068Orientation.signs 14 0xb75260522130651032106052651061b5605265b061b0b251b0512150) = box23068_11_gram78_run0 :=
  box23068_11_gram78_run0_eq

def box23068_11_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram78_run0 0 0 1 11 (97101822533589) false).map Grid.toRows)
def box23068_11_gram78_left : Option (Grid 12) := box23068_11_gram78_leftRows.map Grid.ofRows
theorem box23068_11_gram78_left_eq : splitChild? row23068Orientation.signs box23068_11_gram78_run0 0 0 1 11 (97101822533589) false = box23068_11_gram78_left := by decide +kernel

def box23068_11_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram78_run0 0 0 1 11 (97101822533589) true).map Grid.toRows)
def box23068_11_gram78_right : Option (Grid 12) := box23068_11_gram78_rightRows.map Grid.ofRows
theorem box23068_11_gram78_right_eq : splitChild? row23068Orientation.signs box23068_11_gram78_run0 0 0 1 11 (97101822533589) true = box23068_11_gram78_right := by decide +kernel

def box23068_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram77_right.bind (run row23068Orientation.signs 6 0x713232102153715021505310))).map Grid.toRows)
def box23068_11_gram97_run0 : Option (Grid 12) := box23068_11_gram97_run0Rows.map Grid.ofRows
theorem box23068_11_gram97_run0_eq : (box23068_11_gram77_right.bind (run row23068Orientation.signs 6 0x713232102153715021505310)) = box23068_11_gram97_run0 := by decide +kernel

theorem box23068_11_gram97_run : box23068_11_gram77_right.bind (run row23068Orientation.signs 6 0x713232102153715021505310) = box23068_11_gram97_run0 :=
  box23068_11_gram97_run0_eq

def box23068_11_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram97_run0 0 0 1 11 (97101822533589) false).map Grid.toRows)
def box23068_11_gram97_left : Option (Grid 12) := box23068_11_gram97_leftRows.map Grid.ofRows
theorem box23068_11_gram97_left_eq : splitChild? row23068Orientation.signs box23068_11_gram97_run0 0 0 1 11 (97101822533589) false = box23068_11_gram97_left := by decide +kernel

def box23068_11_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram97_run0 0 0 1 11 (97101822533589) true).map Grid.toRows)
def box23068_11_gram97_right : Option (Grid 12) := box23068_11_gram97_rightRows.map Grid.ofRows
theorem box23068_11_gram97_right_eq : splitChild? row23068Orientation.signs box23068_11_gram97_run0 0 0 1 11 (97101822533589) true = box23068_11_gram97_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
