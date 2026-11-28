module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17503_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17503Pattern row17503Cuts (197656654458315, 198086519524310)))).map Grid.toRows)
def box17503_8_start : Option (Grid 11) := box17503_8_startRows.map Grid.ofRows
theorem box17503_8_start_eq : (some (angleStart row17503Pattern row17503Cuts (197656654458315, 198086519524310))) = box17503_8_start := by decide +kernel

def box17503_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_start.bind (run row17503Orientation.signs 8 0x612021303210213032102130321021303210213032102130321040312130))).map Grid.toRows)
def box17503_8_gram0_run0 : Option (Grid 11) := box17503_8_gram0_run0Rows.map Grid.ofRows
theorem box17503_8_gram0_run0_eq : (box17503_8_start.bind (run row17503Orientation.signs 8 0x612021303210213032102130321021303210213032102130321040312130)) = box17503_8_gram0_run0 := by decide +kernel

def box17503_8_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram0_run0.bind (run row17503Orientation.signs 7 0x6120213032102130321021303210))).map Grid.toRows)
def box17503_8_gram0_run8 : Option (Grid 11) := box17503_8_gram0_run8Rows.map Grid.ofRows
theorem box17503_8_gram0_run8_eq : (box17503_8_gram0_run0.bind (run row17503Orientation.signs 7 0x6120213032102130321021303210)) = box17503_8_gram0_run8 := by decide +kernel

theorem box17503_8_gram0_run : box17503_8_start.bind (run row17503Orientation.signs 15 0x612021303210213032102130321021303210213032102130321040312130) = box17503_8_gram0_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x612021303210213032102130321021303210213032102130321040312130 box17503_8_gram0_run0_eq (box17503_8_gram0_run8_eq)

def box17503_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram0_run8 0 0 1 10 (97103733158908) false).map Grid.toRows)
def box17503_8_gram0_left : Option (Grid 11) := box17503_8_gram0_leftRows.map Grid.ofRows
theorem box17503_8_gram0_left_eq : splitChild? row17503Orientation.signs box17503_8_gram0_run8 0 0 1 10 (97103733158908) false = box17503_8_gram0_left := by decide +kernel

def box17503_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram0_run8 0 0 1 10 (97103733158908) true).map Grid.toRows)
def box17503_8_gram0_right : Option (Grid 11) := box17503_8_gram0_rightRows.map Grid.ofRows
theorem box17503_8_gram0_right_eq : splitChild? row17503Orientation.signs box17503_8_gram0_run8 0 0 1 10 (97103733158908) true = box17503_8_gram0_right := by decide +kernel

theorem box17503_8_gram1_run : box17503_8_gram0_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram0_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram0_left

def box17503_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram0_left 0 0 8 10 (-97103733158908) false).map Grid.toRows)
def box17503_8_gram1_left : Option (Grid 11) := box17503_8_gram1_leftRows.map Grid.ofRows
theorem box17503_8_gram1_left_eq : splitChild? row17503Orientation.signs box17503_8_gram0_left 0 0 8 10 (-97103733158908) false = box17503_8_gram1_left := by decide +kernel

def box17503_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram0_left 0 0 8 10 (-97103733158908) true).map Grid.toRows)
def box17503_8_gram1_right : Option (Grid 11) := box17503_8_gram1_rightRows.map Grid.ofRows
theorem box17503_8_gram1_right_eq : splitChild? row17503Orientation.signs box17503_8_gram0_left 0 0 8 10 (-97103733158908) true = box17503_8_gram1_right := by decide +kernel

def box17503_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1_left.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
def box17503_8_gram2_run0 : Option (Grid 11) := box17503_8_gram2_run0Rows.map Grid.ofRows
theorem box17503_8_gram2_run0_eq : (box17503_8_gram1_left.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_8_gram2_run0 := by decide +kernel

theorem box17503_8_gram2_run : box17503_8_gram1_left.bind (run row17503Orientation.signs 1 0x82a5) = box17503_8_gram2_run0 :=
  box17503_8_gram2_run0_eq

def box17503_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram2_run0 0 0 1 8 (100187561889340) false).map Grid.toRows)
def box17503_8_gram2_left : Option (Grid 11) := box17503_8_gram2_leftRows.map Grid.ofRows
theorem box17503_8_gram2_left_eq : splitChild? row17503Orientation.signs box17503_8_gram2_run0 0 0 1 8 (100187561889340) false = box17503_8_gram2_left := by decide +kernel

def box17503_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram2_run0 0 0 1 8 (100187561889340) true).map Grid.toRows)
def box17503_8_gram2_right : Option (Grid 11) := box17503_8_gram2_rightRows.map Grid.ofRows
theorem box17503_8_gram2_right_eq : splitChild? row17503Orientation.signs box17503_8_gram2_run0 0 0 1 8 (100187561889340) true = box17503_8_gram2_right := by decide +kernel

theorem box17503_8_gram32_run : box17503_8_gram2_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram2_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram2_right

def box17503_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram2_right 0 0 1 10 (46612339976207) false).map Grid.toRows)
def box17503_8_gram32_left : Option (Grid 11) := box17503_8_gram32_leftRows.map Grid.ofRows
theorem box17503_8_gram32_left_eq : splitChild? row17503Orientation.signs box17503_8_gram2_right 0 0 1 10 (46612339976207) false = box17503_8_gram32_left := by decide +kernel

def box17503_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram2_right 0 0 1 10 (46612339976207) true).map Grid.toRows)
def box17503_8_gram32_right : Option (Grid 11) := box17503_8_gram32_rightRows.map Grid.ofRows
theorem box17503_8_gram32_right_eq : splitChild? row17503Orientation.signs box17503_8_gram2_right 0 0 1 10 (46612339976207) true = box17503_8_gram32_right := by decide +kernel

theorem box17503_8_gram33_run : box17503_8_gram32_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram32_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram32_left

def box17503_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram32_left 0 0 8 10 (-147595126341609) false).map Grid.toRows)
def box17503_8_gram33_left : Option (Grid 11) := box17503_8_gram33_leftRows.map Grid.ofRows
theorem box17503_8_gram33_left_eq : splitChild? row17503Orientation.signs box17503_8_gram32_left 0 0 8 10 (-147595126341609) false = box17503_8_gram33_left := by decide +kernel

def box17503_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram32_left 0 0 8 10 (-147595126341609) true).map Grid.toRows)
def box17503_8_gram33_right : Option (Grid 11) := box17503_8_gram33_rightRows.map Grid.ofRows
theorem box17503_8_gram33_right_eq : splitChild? row17503Orientation.signs box17503_8_gram32_left 0 0 8 10 (-147595126341609) true = box17503_8_gram33_right := by decide +kernel

theorem box17503_8_gram104_run : box17503_8_gram32_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram32_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram32_right

def box17503_8_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram32_right 0 0 8 10 (-147595126341609) false).map Grid.toRows)
def box17503_8_gram104_left : Option (Grid 11) := box17503_8_gram104_leftRows.map Grid.ofRows
theorem box17503_8_gram104_left_eq : splitChild? row17503Orientation.signs box17503_8_gram32_right 0 0 8 10 (-147595126341609) false = box17503_8_gram104_left := by decide +kernel

def box17503_8_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram32_right 0 0 8 10 (-147595126341609) true).map Grid.toRows)
def box17503_8_gram104_right : Option (Grid 11) := box17503_8_gram104_rightRows.map Grid.ofRows
theorem box17503_8_gram104_right_eq : splitChild? row17503Orientation.signs box17503_8_gram32_right 0 0 8 10 (-147595126341609) true = box17503_8_gram104_right := by decide +kernel

def box17503_8_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram104_left.bind (run row17503Orientation.signs 7 0xa28582a5a28582a5a28582a5a285))).map Grid.toRows)
def box17503_8_gram105_run0 : Option (Grid 11) := box17503_8_gram105_run0Rows.map Grid.ofRows
theorem box17503_8_gram105_run0_eq : (box17503_8_gram104_left.bind (run row17503Orientation.signs 7 0xa28582a5a28582a5a28582a5a285)) = box17503_8_gram105_run0 := by decide +kernel

theorem box17503_8_gram105_run : box17503_8_gram104_left.bind (run row17503Orientation.signs 7 0xa28582a5a28582a5a28582a5a285) = box17503_8_gram105_run0 :=
  box17503_8_gram105_run0_eq

def box17503_8_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram105_run0 0 0 1 8 (149137040706825) false).map Grid.toRows)
def box17503_8_gram105_left : Option (Grid 11) := box17503_8_gram105_leftRows.map Grid.ofRows
theorem box17503_8_gram105_left_eq : splitChild? row17503Orientation.signs box17503_8_gram105_run0 0 0 1 8 (149137040706825) false = box17503_8_gram105_left := by decide +kernel

def box17503_8_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram105_run0 0 0 1 8 (149137040706825) true).map Grid.toRows)
def box17503_8_gram105_right : Option (Grid 11) := box17503_8_gram105_rightRows.map Grid.ofRows
theorem box17503_8_gram105_right_eq : splitChild? row17503Orientation.signs box17503_8_gram105_run0 0 0 1 8 (149137040706825) true = box17503_8_gram105_right := by decide +kernel

theorem box17503_8_gram200_run : box17503_8_gram104_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram104_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram104_right

def box17503_8_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram104_right 0 0 1 8 (149137040706825) false).map Grid.toRows)
def box17503_8_gram200_left : Option (Grid 11) := box17503_8_gram200_leftRows.map Grid.ofRows
theorem box17503_8_gram200_left_eq : splitChild? row17503Orientation.signs box17503_8_gram104_right 0 0 1 8 (149137040706825) false = box17503_8_gram200_left := by decide +kernel

def box17503_8_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram104_right 0 0 1 8 (149137040706825) true).map Grid.toRows)
def box17503_8_gram200_right : Option (Grid 11) := box17503_8_gram200_rightRows.map Grid.ofRows
theorem box17503_8_gram200_right_eq : splitChild? row17503Orientation.signs box17503_8_gram104_right 0 0 1 8 (149137040706825) true = box17503_8_gram200_right := by decide +kernel

def box17503_8_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram200_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_8_gram230_run0 : Option (Grid 11) := box17503_8_gram230_run0Rows.map Grid.ofRows
theorem box17503_8_gram230_run0_eq : (box17503_8_gram200_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_8_gram230_run0 := by decide +kernel

theorem box17503_8_gram230_run : box17503_8_gram200_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_8_gram230_run0 :=
  box17503_8_gram230_run0_eq

def box17503_8_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram230_run0 0 0 1 10 (71858036567557) false).map Grid.toRows)
def box17503_8_gram230_left : Option (Grid 11) := box17503_8_gram230_leftRows.map Grid.ofRows
theorem box17503_8_gram230_left_eq : splitChild? row17503Orientation.signs box17503_8_gram230_run0 0 0 1 10 (71858036567557) false = box17503_8_gram230_left := by decide +kernel

def box17503_8_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram230_run0 0 0 1 10 (71858036567557) true).map Grid.toRows)
def box17503_8_gram230_right : Option (Grid 11) := box17503_8_gram230_rightRows.map Grid.ofRows
theorem box17503_8_gram230_right_eq : splitChild? row17503Orientation.signs box17503_8_gram230_run0 0 0 1 10 (71858036567557) true = box17503_8_gram230_right := by decide +kernel

theorem box17503_8_gram272_run : box17503_8_gram230_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram230_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram230_right

def box17503_8_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram230_right 0 0 8 10 (-122349429750259) false).map Grid.toRows)
def box17503_8_gram272_left : Option (Grid 11) := box17503_8_gram272_leftRows.map Grid.ofRows
theorem box17503_8_gram272_left_eq : splitChild? row17503Orientation.signs box17503_8_gram230_right 0 0 8 10 (-122349429750259) false = box17503_8_gram272_left := by decide +kernel

def box17503_8_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram230_right 0 0 8 10 (-122349429750259) true).map Grid.toRows)
def box17503_8_gram272_right : Option (Grid 11) := box17503_8_gram272_rightRows.map Grid.ofRows
theorem box17503_8_gram272_right_eq : splitChild? row17503Orientation.signs box17503_8_gram230_right 0 0 8 10 (-122349429750259) true = box17503_8_gram272_right := by decide +kernel

theorem box17503_8_gram333_run : box17503_8_gram1_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1_right

def box17503_8_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1_right 0 0 1 8 (100187561889340) false).map Grid.toRows)
def box17503_8_gram333_left : Option (Grid 11) := box17503_8_gram333_leftRows.map Grid.ofRows
theorem box17503_8_gram333_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1_right 0 0 1 8 (100187561889340) false = box17503_8_gram333_left := by decide +kernel

def box17503_8_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1_right 0 0 1 8 (100187561889340) true).map Grid.toRows)
def box17503_8_gram333_right : Option (Grid 11) := box17503_8_gram333_rightRows.map Grid.ofRows
theorem box17503_8_gram333_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1_right 0 0 1 8 (100187561889340) true = box17503_8_gram333_right := by decide +kernel

theorem box17503_8_gram339_run : box17503_8_gram333_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram333_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram333_right

def box17503_8_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram333_right 0 0 1 10 (46612339976207) false).map Grid.toRows)
def box17503_8_gram339_left : Option (Grid 11) := box17503_8_gram339_leftRows.map Grid.ofRows
theorem box17503_8_gram339_left_eq : splitChild? row17503Orientation.signs box17503_8_gram333_right 0 0 1 10 (46612339976207) false = box17503_8_gram339_left := by decide +kernel

def box17503_8_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram333_right 0 0 1 10 (46612339976207) true).map Grid.toRows)
def box17503_8_gram339_right : Option (Grid 11) := box17503_8_gram339_rightRows.map Grid.ofRows
theorem box17503_8_gram339_right_eq : splitChild? row17503Orientation.signs box17503_8_gram333_right 0 0 1 10 (46612339976207) true = box17503_8_gram339_right := by decide +kernel

theorem box17503_8_gram351_run : box17503_8_gram339_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram339_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram339_right

def box17503_8_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram339_right 0 0 8 10 (-46612339976207) false).map Grid.toRows)
def box17503_8_gram351_left : Option (Grid 11) := box17503_8_gram351_leftRows.map Grid.ofRows
theorem box17503_8_gram351_left_eq : splitChild? row17503Orientation.signs box17503_8_gram339_right 0 0 8 10 (-46612339976207) false = box17503_8_gram351_left := by decide +kernel

def box17503_8_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram339_right 0 0 8 10 (-46612339976207) true).map Grid.toRows)
def box17503_8_gram351_right : Option (Grid 11) := box17503_8_gram351_rightRows.map Grid.ofRows
theorem box17503_8_gram351_right_eq : splitChild? row17503Orientation.signs box17503_8_gram339_right 0 0 8 10 (-46612339976207) true = box17503_8_gram351_right := by decide +kernel

theorem box17503_8_gram352_run : box17503_8_gram351_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram351_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram351_left

def box17503_8_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram351_left 0 0 1 8 (149137040706825) false).map Grid.toRows)
def box17503_8_gram352_left : Option (Grid 11) := box17503_8_gram352_leftRows.map Grid.ofRows
theorem box17503_8_gram352_left_eq : splitChild? row17503Orientation.signs box17503_8_gram351_left 0 0 1 8 (149137040706825) false = box17503_8_gram352_left := by decide +kernel

def box17503_8_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram351_left 0 0 1 8 (149137040706825) true).map Grid.toRows)
def box17503_8_gram352_right : Option (Grid 11) := box17503_8_gram352_rightRows.map Grid.ofRows
theorem box17503_8_gram352_right_eq : splitChild? row17503Orientation.signs box17503_8_gram351_left 0 0 1 8 (149137040706825) true = box17503_8_gram352_right := by decide +kernel

def box17503_8_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram352_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_8_gram366_run0 : Option (Grid 11) := box17503_8_gram366_run0Rows.map Grid.ofRows
theorem box17503_8_gram366_run0_eq : (box17503_8_gram352_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_8_gram366_run0 := by decide +kernel

theorem box17503_8_gram366_run : box17503_8_gram352_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_8_gram366_run0 :=
  box17503_8_gram366_run0_eq

def box17503_8_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram366_run0 0 0 1 10 (71858036567557) false).map Grid.toRows)
def box17503_8_gram366_left : Option (Grid 11) := box17503_8_gram366_leftRows.map Grid.ofRows
theorem box17503_8_gram366_left_eq : splitChild? row17503Orientation.signs box17503_8_gram366_run0 0 0 1 10 (71858036567557) false = box17503_8_gram366_left := by decide +kernel

def box17503_8_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram366_run0 0 0 1 10 (71858036567557) true).map Grid.toRows)
def box17503_8_gram366_right : Option (Grid 11) := box17503_8_gram366_rightRows.map Grid.ofRows
theorem box17503_8_gram366_right_eq : splitChild? row17503Orientation.signs box17503_8_gram366_run0 0 0 1 10 (71858036567557) true = box17503_8_gram366_right := by decide +kernel

def box17503_8_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_8_gram426_run0 : Option (Grid 11) := box17503_8_gram426_run0Rows.map Grid.ofRows
theorem box17503_8_gram426_run0_eq : (box17503_8_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_8_gram426_run0 := by decide +kernel

theorem box17503_8_gram426_run : box17503_8_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_8_gram426_run0 :=
  box17503_8_gram426_run0_eq

def box17503_8_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram426_run0 0 0 8 10 (-97103733158908) false).map Grid.toRows)
def box17503_8_gram426_left : Option (Grid 11) := box17503_8_gram426_leftRows.map Grid.ofRows
theorem box17503_8_gram426_left_eq : splitChild? row17503Orientation.signs box17503_8_gram426_run0 0 0 8 10 (-97103733158908) false = box17503_8_gram426_left := by decide +kernel

def box17503_8_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram426_run0 0 0 8 10 (-97103733158908) true).map Grid.toRows)
def box17503_8_gram426_right : Option (Grid 11) := box17503_8_gram426_rightRows.map Grid.ofRows
theorem box17503_8_gram426_right_eq : splitChild? row17503Orientation.signs box17503_8_gram426_run0 0 0 8 10 (-97103733158908) true = box17503_8_gram426_right := by decide +kernel

def box17503_8_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram426_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
def box17503_8_gram427_run0 : Option (Grid 11) := box17503_8_gram427_run0Rows.map Grid.ofRows
theorem box17503_8_gram427_run0_eq : (box17503_8_gram426_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_8_gram427_run0 := by decide +kernel

theorem box17503_8_gram427_run : box17503_8_gram426_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_8_gram427_run0 :=
  box17503_8_gram427_run0_eq

def box17503_8_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram427_run0 0 0 1 8 (100187561889340) false).map Grid.toRows)
def box17503_8_gram427_left : Option (Grid 11) := box17503_8_gram427_leftRows.map Grid.ofRows
theorem box17503_8_gram427_left_eq : splitChild? row17503Orientation.signs box17503_8_gram427_run0 0 0 1 8 (100187561889340) false = box17503_8_gram427_left := by decide +kernel

def box17503_8_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram427_run0 0 0 1 8 (100187561889340) true).map Grid.toRows)
def box17503_8_gram427_right : Option (Grid 11) := box17503_8_gram427_rightRows.map Grid.ofRows
theorem box17503_8_gram427_right_eq : splitChild? row17503Orientation.signs box17503_8_gram427_run0 0 0 1 8 (100187561889340) true = box17503_8_gram427_right := by decide +kernel

def box17503_8_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram427_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
def box17503_8_gram428_run0 : Option (Grid 11) := box17503_8_gram428_run0Rows.map Grid.ofRows
theorem box17503_8_gram428_run0_eq : (box17503_8_gram427_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_8_gram428_run0 := by decide +kernel

theorem box17503_8_gram428_run : box17503_8_gram427_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_8_gram428_run0 :=
  box17503_8_gram428_run0_eq

def box17503_8_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram428_run0 0 0 1 10 (147595126341609) false).map Grid.toRows)
def box17503_8_gram428_left : Option (Grid 11) := box17503_8_gram428_leftRows.map Grid.ofRows
theorem box17503_8_gram428_left_eq : splitChild? row17503Orientation.signs box17503_8_gram428_run0 0 0 1 10 (147595126341609) false = box17503_8_gram428_left := by decide +kernel

def box17503_8_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram428_run0 0 0 1 10 (147595126341609) true).map Grid.toRows)
def box17503_8_gram428_right : Option (Grid 11) := box17503_8_gram428_rightRows.map Grid.ofRows
theorem box17503_8_gram428_right_eq : splitChild? row17503Orientation.signs box17503_8_gram428_run0 0 0 1 10 (147595126341609) true = box17503_8_gram428_right := by decide +kernel

theorem box17503_8_gram429_run : box17503_8_gram428_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram428_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram428_left

def box17503_8_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram428_left 0 0 8 10 (-147595126341609) false).map Grid.toRows)
def box17503_8_gram429_left : Option (Grid 11) := box17503_8_gram429_leftRows.map Grid.ofRows
theorem box17503_8_gram429_left_eq : splitChild? row17503Orientation.signs box17503_8_gram428_left 0 0 8 10 (-147595126341609) false = box17503_8_gram429_left := by decide +kernel

def box17503_8_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram428_left 0 0 8 10 (-147595126341609) true).map Grid.toRows)
def box17503_8_gram429_right : Option (Grid 11) := box17503_8_gram429_rightRows.map Grid.ofRows
theorem box17503_8_gram429_right_eq : splitChild? row17503Orientation.signs box17503_8_gram428_left 0 0 8 10 (-147595126341609) true = box17503_8_gram429_right := by decide +kernel

def box17503_8_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram428_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_8_gram484_run0 : Option (Grid 11) := box17503_8_gram484_run0Rows.map Grid.ofRows
theorem box17503_8_gram484_run0_eq : (box17503_8_gram428_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_8_gram484_run0 := by decide +kernel

theorem box17503_8_gram484_run : box17503_8_gram428_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_8_gram484_run0 :=
  box17503_8_gram484_run0_eq

def box17503_8_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram484_run0 0 0 8 10 (-147595126341609) false).map Grid.toRows)
def box17503_8_gram484_left : Option (Grid 11) := box17503_8_gram484_leftRows.map Grid.ofRows
theorem box17503_8_gram484_left_eq : splitChild? row17503Orientation.signs box17503_8_gram484_run0 0 0 8 10 (-147595126341609) false = box17503_8_gram484_left := by decide +kernel

def box17503_8_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram484_run0 0 0 8 10 (-147595126341609) true).map Grid.toRows)
def box17503_8_gram484_right : Option (Grid 11) := box17503_8_gram484_rightRows.map Grid.ofRows
theorem box17503_8_gram484_right_eq : splitChild? row17503Orientation.signs box17503_8_gram484_run0 0 0 8 10 (-147595126341609) true = box17503_8_gram484_right := by decide +kernel

theorem box17503_8_gram508_run : box17503_8_gram484_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram484_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram484_right

def box17503_8_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram484_right 0 0 1 8 (51238083071855) false).map Grid.toRows)
def box17503_8_gram508_left : Option (Grid 11) := box17503_8_gram508_leftRows.map Grid.ofRows
theorem box17503_8_gram508_left_eq : splitChild? row17503Orientation.signs box17503_8_gram484_right 0 0 1 8 (51238083071855) false = box17503_8_gram508_left := by decide +kernel

def box17503_8_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram484_right 0 0 1 8 (51238083071855) true).map Grid.toRows)
def box17503_8_gram508_right : Option (Grid 11) := box17503_8_gram508_rightRows.map Grid.ofRows
theorem box17503_8_gram508_right_eq : splitChild? row17503Orientation.signs box17503_8_gram484_right 0 0 1 8 (51238083071855) true = box17503_8_gram508_right := by decide +kernel

theorem box17503_8_gram520_run : box17503_8_gram508_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram508_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram508_right

def box17503_8_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram508_right 0 0 1 10 (172840822932959) false).map Grid.toRows)
def box17503_8_gram520_left : Option (Grid 11) := box17503_8_gram520_leftRows.map Grid.ofRows
theorem box17503_8_gram520_left_eq : splitChild? row17503Orientation.signs box17503_8_gram508_right 0 0 1 10 (172840822932959) false = box17503_8_gram520_left := by decide +kernel

def box17503_8_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram508_right 0 0 1 10 (172840822932959) true).map Grid.toRows)
def box17503_8_gram520_right : Option (Grid 11) := box17503_8_gram520_rightRows.map Grid.ofRows
theorem box17503_8_gram520_right_eq : splitChild? row17503Orientation.signs box17503_8_gram508_right 0 0 1 10 (172840822932959) true = box17503_8_gram520_right := by decide +kernel

theorem box17503_8_gram559_run : box17503_8_gram427_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram427_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram427_right

def box17503_8_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram427_right 0 0 1 10 (147595126341609) false).map Grid.toRows)
def box17503_8_gram559_left : Option (Grid 11) := box17503_8_gram559_leftRows.map Grid.ofRows
theorem box17503_8_gram559_left_eq : splitChild? row17503Orientation.signs box17503_8_gram427_right 0 0 1 10 (147595126341609) false = box17503_8_gram559_left := by decide +kernel

def box17503_8_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram427_right 0 0 1 10 (147595126341609) true).map Grid.toRows)
def box17503_8_gram559_right : Option (Grid 11) := box17503_8_gram559_rightRows.map Grid.ofRows
theorem box17503_8_gram559_right_eq : splitChild? row17503Orientation.signs box17503_8_gram427_right 0 0 1 10 (147595126341609) true = box17503_8_gram559_right := by decide +kernel

theorem box17503_8_gram560_run : box17503_8_gram559_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram559_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram559_left

def box17503_8_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram559_left 0 0 8 10 (-147595126341609) false).map Grid.toRows)
def box17503_8_gram560_left : Option (Grid 11) := box17503_8_gram560_leftRows.map Grid.ofRows
theorem box17503_8_gram560_left_eq : splitChild? row17503Orientation.signs box17503_8_gram559_left 0 0 8 10 (-147595126341609) false = box17503_8_gram560_left := by decide +kernel

def box17503_8_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram559_left 0 0 8 10 (-147595126341609) true).map Grid.toRows)
def box17503_8_gram560_right : Option (Grid 11) := box17503_8_gram560_rightRows.map Grid.ofRows
theorem box17503_8_gram560_right_eq : splitChild? row17503Orientation.signs box17503_8_gram559_left 0 0 8 10 (-147595126341609) true = box17503_8_gram560_right := by decide +kernel

def box17503_8_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram560_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5))).map Grid.toRows)
def box17503_8_gram561_run0 : Option (Grid 11) := box17503_8_gram561_run0Rows.map Grid.ofRows
theorem box17503_8_gram561_run0_eq : (box17503_8_gram560_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5)) = box17503_8_gram561_run0 := by decide +kernel

theorem box17503_8_gram561_run : box17503_8_gram560_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5) = box17503_8_gram561_run0 :=
  box17503_8_gram561_run0_eq

def box17503_8_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram561_run0 0 0 1 8 (149137040706825) false).map Grid.toRows)
def box17503_8_gram561_left : Option (Grid 11) := box17503_8_gram561_leftRows.map Grid.ofRows
theorem box17503_8_gram561_left_eq : splitChild? row17503Orientation.signs box17503_8_gram561_run0 0 0 1 8 (149137040706825) false = box17503_8_gram561_left := by decide +kernel

def box17503_8_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram561_run0 0 0 1 8 (149137040706825) true).map Grid.toRows)
def box17503_8_gram561_right : Option (Grid 11) := box17503_8_gram561_rightRows.map Grid.ofRows
theorem box17503_8_gram561_right_eq : splitChild? row17503Orientation.signs box17503_8_gram561_run0 0 0 1 8 (149137040706825) true = box17503_8_gram561_right := by decide +kernel

theorem box17503_8_gram598_run : box17503_8_gram560_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram560_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram560_right

def box17503_8_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram560_right 0 0 1 8 (149137040706825) false).map Grid.toRows)
def box17503_8_gram598_left : Option (Grid 11) := box17503_8_gram598_leftRows.map Grid.ofRows
theorem box17503_8_gram598_left_eq : splitChild? row17503Orientation.signs box17503_8_gram560_right 0 0 1 8 (149137040706825) false = box17503_8_gram598_left := by decide +kernel

def box17503_8_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram560_right 0 0 1 8 (149137040706825) true).map Grid.toRows)
def box17503_8_gram598_right : Option (Grid 11) := box17503_8_gram598_rightRows.map Grid.ofRows
theorem box17503_8_gram598_right_eq : splitChild? row17503Orientation.signs box17503_8_gram560_right 0 0 1 8 (149137040706825) true = box17503_8_gram598_right := by decide +kernel

theorem box17503_8_gram599_run : box17503_8_gram598_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram598_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram598_left

def box17503_8_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram598_left 0 0 1 10 (122349429750258) false).map Grid.toRows)
def box17503_8_gram599_left : Option (Grid 11) := box17503_8_gram599_leftRows.map Grid.ofRows
theorem box17503_8_gram599_left_eq : splitChild? row17503Orientation.signs box17503_8_gram598_left 0 0 1 10 (122349429750258) false = box17503_8_gram599_left := by decide +kernel

def box17503_8_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram598_left 0 0 1 10 (122349429750258) true).map Grid.toRows)
def box17503_8_gram599_right : Option (Grid 11) := box17503_8_gram599_rightRows.map Grid.ofRows
theorem box17503_8_gram599_right_eq : splitChild? row17503Orientation.signs box17503_8_gram598_left 0 0 1 10 (122349429750258) true = box17503_8_gram599_right := by decide +kernel

def box17503_8_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram599_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box17503_8_gram641_run0 : Option (Grid 11) := box17503_8_gram641_run0Rows.map Grid.ofRows
theorem box17503_8_gram641_run0_eq : (box17503_8_gram599_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_8_gram641_run0 := by decide +kernel

theorem box17503_8_gram641_run : box17503_8_gram599_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_8_gram641_run0 :=
  box17503_8_gram641_run0_eq

def box17503_8_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram641_run0 0 0 8 10 (-122349429750259) false).map Grid.toRows)
def box17503_8_gram641_left : Option (Grid 11) := box17503_8_gram641_leftRows.map Grid.ofRows
theorem box17503_8_gram641_left_eq : splitChild? row17503Orientation.signs box17503_8_gram641_run0 0 0 8 10 (-122349429750259) false = box17503_8_gram641_left := by decide +kernel

def box17503_8_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram641_run0 0 0 8 10 (-122349429750259) true).map Grid.toRows)
def box17503_8_gram641_right : Option (Grid 11) := box17503_8_gram641_rightRows.map Grid.ofRows
theorem box17503_8_gram641_right_eq : splitChild? row17503Orientation.signs box17503_8_gram641_run0 0 0 8 10 (-122349429750259) true = box17503_8_gram641_right := by decide +kernel

def box17503_8_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram598_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_8_gram694_run0 : Option (Grid 11) := box17503_8_gram694_run0Rows.map Grid.ofRows
theorem box17503_8_gram694_run0_eq : (box17503_8_gram598_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_8_gram694_run0 := by decide +kernel

theorem box17503_8_gram694_run : box17503_8_gram598_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_8_gram694_run0 :=
  box17503_8_gram694_run0_eq

def box17503_8_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram694_run0 0 0 1 10 (122349429750258) false).map Grid.toRows)
def box17503_8_gram694_left : Option (Grid 11) := box17503_8_gram694_leftRows.map Grid.ofRows
theorem box17503_8_gram694_left_eq : splitChild? row17503Orientation.signs box17503_8_gram694_run0 0 0 1 10 (122349429750258) false = box17503_8_gram694_left := by decide +kernel

def box17503_8_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram694_run0 0 0 1 10 (122349429750258) true).map Grid.toRows)
def box17503_8_gram694_right : Option (Grid 11) := box17503_8_gram694_rightRows.map Grid.ofRows
theorem box17503_8_gram694_right_eq : splitChild? row17503Orientation.signs box17503_8_gram694_run0 0 0 1 10 (122349429750258) true = box17503_8_gram694_right := by decide +kernel

theorem box17503_8_gram695_run : box17503_8_gram694_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram694_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram694_left

def box17503_8_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram694_left 0 0 8 10 (-122349429750259) false).map Grid.toRows)
def box17503_8_gram695_left : Option (Grid 11) := box17503_8_gram695_leftRows.map Grid.ofRows
theorem box17503_8_gram695_left_eq : splitChild? row17503Orientation.signs box17503_8_gram694_left 0 0 8 10 (-122349429750259) false = box17503_8_gram695_left := by decide +kernel

def box17503_8_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram694_left 0 0 8 10 (-122349429750259) true).map Grid.toRows)
def box17503_8_gram695_right : Option (Grid 11) := box17503_8_gram695_rightRows.map Grid.ofRows
theorem box17503_8_gram695_right_eq : splitChild? row17503Orientation.signs box17503_8_gram694_left 0 0 8 10 (-122349429750259) true = box17503_8_gram695_right := by decide +kernel

theorem box17503_8_gram723_run : box17503_8_gram695_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram695_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram695_right

def box17503_8_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram695_right 0 0 1 8 (173611780115567) false).map Grid.toRows)
def box17503_8_gram723_left : Option (Grid 11) := box17503_8_gram723_leftRows.map Grid.ofRows
theorem box17503_8_gram723_left_eq : splitChild? row17503Orientation.signs box17503_8_gram695_right 0 0 1 8 (173611780115567) false = box17503_8_gram723_left := by decide +kernel

def box17503_8_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram695_right 0 0 1 8 (173611780115567) true).map Grid.toRows)
def box17503_8_gram723_right : Option (Grid 11) := box17503_8_gram723_rightRows.map Grid.ofRows
theorem box17503_8_gram723_right_eq : splitChild? row17503Orientation.signs box17503_8_gram695_right 0 0 1 8 (173611780115567) true = box17503_8_gram723_right := by decide +kernel

def box17503_8_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram723_right.bind (run row17503Orientation.signs 4 0x938191a8a0818431))).map Grid.toRows)
def box17503_8_gram743_run0 : Option (Grid 11) := box17503_8_gram743_run0Rows.map Grid.ofRows
theorem box17503_8_gram743_run0_eq : (box17503_8_gram723_right.bind (run row17503Orientation.signs 4 0x938191a8a0818431)) = box17503_8_gram743_run0 := by decide +kernel

theorem box17503_8_gram743_run : box17503_8_gram723_right.bind (run row17503Orientation.signs 4 0x938191a8a0818431) = box17503_8_gram743_run0 :=
  box17503_8_gram743_run0_eq

def box17503_8_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram743_run0 0 0 8 10 (-109726581454584) false).map Grid.toRows)
def box17503_8_gram743_left : Option (Grid 11) := box17503_8_gram743_leftRows.map Grid.ofRows
theorem box17503_8_gram743_left_eq : splitChild? row17503Orientation.signs box17503_8_gram743_run0 0 0 8 10 (-109726581454584) false = box17503_8_gram743_left := by decide +kernel

def box17503_8_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram743_run0 0 0 8 10 (-109726581454584) true).map Grid.toRows)
def box17503_8_gram743_right : Option (Grid 11) := box17503_8_gram743_rightRows.map Grid.ofRows
theorem box17503_8_gram743_right_eq : splitChild? row17503Orientation.signs box17503_8_gram743_run0 0 0 8 10 (-109726581454584) true = box17503_8_gram743_right := by decide +kernel

def box17503_8_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram694_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box17503_8_gram770_run0 : Option (Grid 11) := box17503_8_gram770_run0Rows.map Grid.ofRows
theorem box17503_8_gram770_run0_eq : (box17503_8_gram694_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_8_gram770_run0 := by decide +kernel

theorem box17503_8_gram770_run : box17503_8_gram694_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_8_gram770_run0 :=
  box17503_8_gram770_run0_eq

def box17503_8_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram770_run0 0 0 8 10 (-122349429750259) false).map Grid.toRows)
def box17503_8_gram770_left : Option (Grid 11) := box17503_8_gram770_leftRows.map Grid.ofRows
theorem box17503_8_gram770_left_eq : splitChild? row17503Orientation.signs box17503_8_gram770_run0 0 0 8 10 (-122349429750259) false = box17503_8_gram770_left := by decide +kernel

def box17503_8_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram770_run0 0 0 8 10 (-122349429750259) true).map Grid.toRows)
def box17503_8_gram770_right : Option (Grid 11) := box17503_8_gram770_rightRows.map Grid.ofRows
theorem box17503_8_gram770_right_eq : splitChild? row17503Orientation.signs box17503_8_gram770_run0 0 0 8 10 (-122349429750259) true = box17503_8_gram770_right := by decide +kernel

theorem box17503_8_gram805_run : box17503_8_gram559_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram559_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram559_right

def box17503_8_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram559_right 0 0 8 10 (-147595126341609) false).map Grid.toRows)
def box17503_8_gram805_left : Option (Grid 11) := box17503_8_gram805_leftRows.map Grid.ofRows
theorem box17503_8_gram805_left_eq : splitChild? row17503Orientation.signs box17503_8_gram559_right 0 0 8 10 (-147595126341609) false = box17503_8_gram805_left := by decide +kernel

def box17503_8_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram559_right 0 0 8 10 (-147595126341609) true).map Grid.toRows)
def box17503_8_gram805_right : Option (Grid 11) := box17503_8_gram805_rightRows.map Grid.ofRows
theorem box17503_8_gram805_right_eq : splitChild? row17503Orientation.signs box17503_8_gram559_right 0 0 8 10 (-147595126341609) true = box17503_8_gram805_right := by decide +kernel

theorem box17503_8_gram809_run : box17503_8_gram805_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram805_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram805_right

def box17503_8_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram805_right 0 0 1 8 (149137040706825) false).map Grid.toRows)
def box17503_8_gram809_left : Option (Grid 11) := box17503_8_gram809_leftRows.map Grid.ofRows
theorem box17503_8_gram809_left_eq : splitChild? row17503Orientation.signs box17503_8_gram805_right 0 0 1 8 (149137040706825) false = box17503_8_gram809_left := by decide +kernel

def box17503_8_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram805_right 0 0 1 8 (149137040706825) true).map Grid.toRows)
def box17503_8_gram809_right : Option (Grid 11) := box17503_8_gram809_rightRows.map Grid.ofRows
theorem box17503_8_gram809_right_eq : splitChild? row17503Orientation.signs box17503_8_gram805_right 0 0 1 8 (149137040706825) true = box17503_8_gram809_right := by decide +kernel

theorem box17503_8_gram810_run : box17503_8_gram809_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram809_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram809_left

def box17503_8_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram809_left 0 0 1 10 (172840822932959) false).map Grid.toRows)
def box17503_8_gram810_left : Option (Grid 11) := box17503_8_gram810_leftRows.map Grid.ofRows
theorem box17503_8_gram810_left_eq : splitChild? row17503Orientation.signs box17503_8_gram809_left 0 0 1 10 (172840822932959) false = box17503_8_gram810_left := by decide +kernel

def box17503_8_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram809_left 0 0 1 10 (172840822932959) true).map Grid.toRows)
def box17503_8_gram810_right : Option (Grid 11) := box17503_8_gram810_rightRows.map Grid.ofRows
theorem box17503_8_gram810_right_eq : splitChild? row17503Orientation.signs box17503_8_gram809_left 0 0 1 10 (172840822932959) true = box17503_8_gram810_right := by decide +kernel

def box17503_8_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram810_left.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
def box17503_8_gram811_run0 : Option (Grid 11) := box17503_8_gram811_run0Rows.map Grid.ofRows
theorem box17503_8_gram811_run0_eq : (box17503_8_gram810_left.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_8_gram811_run0 := by decide +kernel

theorem box17503_8_gram811_run : box17503_8_gram810_left.bind (run row17503Orientation.signs 1 0x91a4) = box17503_8_gram811_run0 :=
  box17503_8_gram811_run0_eq

def box17503_8_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram811_run0 0 0 8 10 (-122349429750259) false).map Grid.toRows)
def box17503_8_gram811_left : Option (Grid 11) := box17503_8_gram811_leftRows.map Grid.ofRows
theorem box17503_8_gram811_left_eq : splitChild? row17503Orientation.signs box17503_8_gram811_run0 0 0 8 10 (-122349429750259) false = box17503_8_gram811_left := by decide +kernel

def box17503_8_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram811_run0 0 0 8 10 (-122349429750259) true).map Grid.toRows)
def box17503_8_gram811_right : Option (Grid 11) := box17503_8_gram811_rightRows.map Grid.ofRows
theorem box17503_8_gram811_right_eq : splitChild? row17503Orientation.signs box17503_8_gram811_run0 0 0 8 10 (-122349429750259) true = box17503_8_gram811_right := by decide +kernel

theorem box17503_8_gram876_run : box17503_8_gram426_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram426_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram426_right

def box17503_8_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram426_right 0 0 1 8 (100187561889340) false).map Grid.toRows)
def box17503_8_gram876_left : Option (Grid 11) := box17503_8_gram876_leftRows.map Grid.ofRows
theorem box17503_8_gram876_left_eq : splitChild? row17503Orientation.signs box17503_8_gram426_right 0 0 1 8 (100187561889340) false = box17503_8_gram876_left := by decide +kernel

def box17503_8_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram426_right 0 0 1 8 (100187561889340) true).map Grid.toRows)
def box17503_8_gram876_right : Option (Grid 11) := box17503_8_gram876_rightRows.map Grid.ofRows
theorem box17503_8_gram876_right_eq : splitChild? row17503Orientation.signs box17503_8_gram426_right 0 0 1 8 (100187561889340) true = box17503_8_gram876_right := by decide +kernel

def box17503_8_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram876_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
def box17503_8_gram877_run0 : Option (Grid 11) := box17503_8_gram877_run0Rows.map Grid.ofRows
theorem box17503_8_gram877_run0_eq : (box17503_8_gram876_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_8_gram877_run0 := by decide +kernel

theorem box17503_8_gram877_run : box17503_8_gram876_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_8_gram877_run0 :=
  box17503_8_gram877_run0_eq

def box17503_8_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram877_run0 0 0 1 10 (147595126341609) false).map Grid.toRows)
def box17503_8_gram877_left : Option (Grid 11) := box17503_8_gram877_leftRows.map Grid.ofRows
theorem box17503_8_gram877_left_eq : splitChild? row17503Orientation.signs box17503_8_gram877_run0 0 0 1 10 (147595126341609) false = box17503_8_gram877_left := by decide +kernel

def box17503_8_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram877_run0 0 0 1 10 (147595126341609) true).map Grid.toRows)
def box17503_8_gram877_right : Option (Grid 11) := box17503_8_gram877_rightRows.map Grid.ofRows
theorem box17503_8_gram877_right_eq : splitChild? row17503Orientation.signs box17503_8_gram877_run0 0 0 1 10 (147595126341609) true = box17503_8_gram877_right := by decide +kernel

theorem box17503_8_gram922_run : box17503_8_gram876_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram876_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram876_right

def box17503_8_gram922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram876_right 0 0 1 10 (147595126341609) false).map Grid.toRows)
def box17503_8_gram922_left : Option (Grid 11) := box17503_8_gram922_leftRows.map Grid.ofRows
theorem box17503_8_gram922_left_eq : splitChild? row17503Orientation.signs box17503_8_gram876_right 0 0 1 10 (147595126341609) false = box17503_8_gram922_left := by decide +kernel

def box17503_8_gram922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram876_right 0 0 1 10 (147595126341609) true).map Grid.toRows)
def box17503_8_gram922_right : Option (Grid 11) := box17503_8_gram922_rightRows.map Grid.ofRows
theorem box17503_8_gram922_right_eq : splitChild? row17503Orientation.signs box17503_8_gram876_right 0 0 1 10 (147595126341609) true = box17503_8_gram922_right := by decide +kernel

theorem box17503_8_gram923_run : box17503_8_gram922_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram922_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram922_left

def box17503_8_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram922_left 0 0 8 10 (-46612339976207) false).map Grid.toRows)
def box17503_8_gram923_left : Option (Grid 11) := box17503_8_gram923_leftRows.map Grid.ofRows
theorem box17503_8_gram923_left_eq : splitChild? row17503Orientation.signs box17503_8_gram922_left 0 0 8 10 (-46612339976207) false = box17503_8_gram923_left := by decide +kernel

def box17503_8_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram922_left 0 0 8 10 (-46612339976207) true).map Grid.toRows)
def box17503_8_gram923_right : Option (Grid 11) := box17503_8_gram923_rightRows.map Grid.ofRows
theorem box17503_8_gram923_right_eq : splitChild? row17503Orientation.signs box17503_8_gram922_left 0 0 8 10 (-46612339976207) true = box17503_8_gram923_right := by decide +kernel

theorem box17503_8_gram924_run : box17503_8_gram923_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram923_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram923_left

def box17503_8_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram923_left 0 0 1 8 (149137040706825) false).map Grid.toRows)
def box17503_8_gram924_left : Option (Grid 11) := box17503_8_gram924_leftRows.map Grid.ofRows
theorem box17503_8_gram924_left_eq : splitChild? row17503Orientation.signs box17503_8_gram923_left 0 0 1 8 (149137040706825) false = box17503_8_gram924_left := by decide +kernel

def box17503_8_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram923_left 0 0 1 8 (149137040706825) true).map Grid.toRows)
def box17503_8_gram924_right : Option (Grid 11) := box17503_8_gram924_rightRows.map Grid.ofRows
theorem box17503_8_gram924_right_eq : splitChild? row17503Orientation.signs box17503_8_gram923_left 0 0 1 8 (149137040706825) true = box17503_8_gram924_right := by decide +kernel

def box17503_8_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram924_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
def box17503_8_gram925_run0 : Option (Grid 11) := box17503_8_gram925_run0Rows.map Grid.ofRows
theorem box17503_8_gram925_run0_eq : (box17503_8_gram924_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_8_gram925_run0 := by decide +kernel

theorem box17503_8_gram925_run : box17503_8_gram924_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_8_gram925_run0 :=
  box17503_8_gram925_run0_eq

def box17503_8_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram925_run0 0 0 1 10 (122349429750258) false).map Grid.toRows)
def box17503_8_gram925_left : Option (Grid 11) := box17503_8_gram925_leftRows.map Grid.ofRows
theorem box17503_8_gram925_left_eq : splitChild? row17503Orientation.signs box17503_8_gram925_run0 0 0 1 10 (122349429750258) false = box17503_8_gram925_left := by decide +kernel

def box17503_8_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram925_run0 0 0 1 10 (122349429750258) true).map Grid.toRows)
def box17503_8_gram925_right : Option (Grid 11) := box17503_8_gram925_rightRows.map Grid.ofRows
theorem box17503_8_gram925_right_eq : splitChild? row17503Orientation.signs box17503_8_gram925_run0 0 0 1 10 (122349429750258) true = box17503_8_gram925_right := by decide +kernel

def box17503_8_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram924_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_8_gram978_run0 : Option (Grid 11) := box17503_8_gram978_run0Rows.map Grid.ofRows
theorem box17503_8_gram978_run0_eq : (box17503_8_gram924_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_8_gram978_run0 := by decide +kernel

theorem box17503_8_gram978_run : box17503_8_gram924_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_8_gram978_run0 :=
  box17503_8_gram978_run0_eq

def box17503_8_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram978_run0 0 0 1 10 (122349429750258) false).map Grid.toRows)
def box17503_8_gram978_left : Option (Grid 11) := box17503_8_gram978_leftRows.map Grid.ofRows
theorem box17503_8_gram978_left_eq : splitChild? row17503Orientation.signs box17503_8_gram978_run0 0 0 1 10 (122349429750258) false = box17503_8_gram978_left := by decide +kernel

def box17503_8_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram978_run0 0 0 1 10 (122349429750258) true).map Grid.toRows)
def box17503_8_gram978_right : Option (Grid 11) := box17503_8_gram978_rightRows.map Grid.ofRows
theorem box17503_8_gram978_right_eq : splitChild? row17503Orientation.signs box17503_8_gram978_run0 0 0 1 10 (122349429750258) true = box17503_8_gram978_right := by decide +kernel

def box17503_8_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram978_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
def box17503_8_gram979_run0 : Option (Grid 11) := box17503_8_gram979_run0Rows.map Grid.ofRows
theorem box17503_8_gram979_run0_eq : (box17503_8_gram978_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_8_gram979_run0 := by decide +kernel

theorem box17503_8_gram979_run : box17503_8_gram978_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_8_gram979_run0 :=
  box17503_8_gram979_run0_eq

def box17503_8_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram979_run0 0 0 8 10 (-71858036567558) false).map Grid.toRows)
def box17503_8_gram979_left : Option (Grid 11) := box17503_8_gram979_leftRows.map Grid.ofRows
theorem box17503_8_gram979_left_eq : splitChild? row17503Orientation.signs box17503_8_gram979_run0 0 0 8 10 (-71858036567558) false = box17503_8_gram979_left := by decide +kernel

def box17503_8_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram979_run0 0 0 8 10 (-71858036567558) true).map Grid.toRows)
def box17503_8_gram979_right : Option (Grid 11) := box17503_8_gram979_rightRows.map Grid.ofRows
theorem box17503_8_gram979_right_eq : splitChild? row17503Orientation.signs box17503_8_gram979_run0 0 0 8 10 (-71858036567558) true = box17503_8_gram979_right := by decide +kernel

theorem box17503_8_gram980_run : box17503_8_gram979_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram979_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram979_left

def box17503_8_gram980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram979_left 0 0 1 8 (173611780115567) false).map Grid.toRows)
def box17503_8_gram980_left : Option (Grid 11) := box17503_8_gram980_leftRows.map Grid.ofRows
theorem box17503_8_gram980_left_eq : splitChild? row17503Orientation.signs box17503_8_gram979_left 0 0 1 8 (173611780115567) false = box17503_8_gram980_left := by decide +kernel

def box17503_8_gram980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram979_left 0 0 1 8 (173611780115567) true).map Grid.toRows)
def box17503_8_gram980_right : Option (Grid 11) := box17503_8_gram980_rightRows.map Grid.ofRows
theorem box17503_8_gram980_right_eq : splitChild? row17503Orientation.signs box17503_8_gram979_left 0 0 1 8 (173611780115567) true = box17503_8_gram980_right := by decide +kernel

def box17503_8_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram980_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
def box17503_8_gram996_run0 : Option (Grid 11) := box17503_8_gram996_run0Rows.map Grid.ofRows
theorem box17503_8_gram996_run0_eq : (box17503_8_gram980_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_8_gram996_run0 := by decide +kernel

theorem box17503_8_gram996_run : box17503_8_gram980_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_8_gram996_run0 :=
  box17503_8_gram996_run0_eq

def box17503_8_gram996_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram996_run0 0 0 1 10 (109726581454583) false).map Grid.toRows)
def box17503_8_gram996_left : Option (Grid 11) := box17503_8_gram996_leftRows.map Grid.ofRows
theorem box17503_8_gram996_left_eq : splitChild? row17503Orientation.signs box17503_8_gram996_run0 0 0 1 10 (109726581454583) false = box17503_8_gram996_left := by decide +kernel

def box17503_8_gram996_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram996_run0 0 0 1 10 (109726581454583) true).map Grid.toRows)
def box17503_8_gram996_right : Option (Grid 11) := box17503_8_gram996_rightRows.map Grid.ofRows
theorem box17503_8_gram996_right_eq : splitChild? row17503Orientation.signs box17503_8_gram996_run0 0 0 1 10 (109726581454583) true = box17503_8_gram996_right := by decide +kernel

def box17503_8_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram978_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_8_gram1062_run0 : Option (Grid 11) := box17503_8_gram1062_run0Rows.map Grid.ofRows
theorem box17503_8_gram1062_run0_eq : (box17503_8_gram978_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_8_gram1062_run0 := by decide +kernel

theorem box17503_8_gram1062_run : box17503_8_gram978_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_8_gram1062_run0 :=
  box17503_8_gram1062_run0_eq

def box17503_8_gram1062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1062_run0 0 0 8 10 (-71858036567558) false).map Grid.toRows)
def box17503_8_gram1062_left : Option (Grid 11) := box17503_8_gram1062_leftRows.map Grid.ofRows
theorem box17503_8_gram1062_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1062_run0 0 0 8 10 (-71858036567558) false = box17503_8_gram1062_left := by decide +kernel

def box17503_8_gram1062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1062_run0 0 0 8 10 (-71858036567558) true).map Grid.toRows)
def box17503_8_gram1062_right : Option (Grid 11) := box17503_8_gram1062_rightRows.map Grid.ofRows
theorem box17503_8_gram1062_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1062_run0 0 0 8 10 (-71858036567558) true = box17503_8_gram1062_right := by decide +kernel

theorem box17503_8_gram1063_run : box17503_8_gram1062_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1062_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1062_left

def box17503_8_gram1063_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1062_left 0 0 1 8 (173611780115567) false).map Grid.toRows)
def box17503_8_gram1063_left : Option (Grid 11) := box17503_8_gram1063_leftRows.map Grid.ofRows
theorem box17503_8_gram1063_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1062_left 0 0 1 8 (173611780115567) false = box17503_8_gram1063_left := by decide +kernel

def box17503_8_gram1063_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1062_left 0 0 1 8 (173611780115567) true).map Grid.toRows)
def box17503_8_gram1063_right : Option (Grid 11) := box17503_8_gram1063_rightRows.map Grid.ofRows
theorem box17503_8_gram1063_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1062_left 0 0 1 8 (173611780115567) true = box17503_8_gram1063_right := by decide +kernel

theorem box17503_8_gram1110_run : box17503_8_gram1062_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1062_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1062_right

def box17503_8_gram1110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1062_right 0 0 1 8 (173611780115567) false).map Grid.toRows)
def box17503_8_gram1110_left : Option (Grid 11) := box17503_8_gram1110_leftRows.map Grid.ofRows
theorem box17503_8_gram1110_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1062_right 0 0 1 8 (173611780115567) false = box17503_8_gram1110_left := by decide +kernel

def box17503_8_gram1110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1062_right 0 0 1 8 (173611780115567) true).map Grid.toRows)
def box17503_8_gram1110_right : Option (Grid 11) := box17503_8_gram1110_rightRows.map Grid.ofRows
theorem box17503_8_gram1110_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1062_right 0 0 1 8 (173611780115567) true = box17503_8_gram1110_right := by decide +kernel

def box17503_8_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1110_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_8_gram1126_run0 : Option (Grid 11) := box17503_8_gram1126_run0Rows.map Grid.ofRows
theorem box17503_8_gram1126_run0_eq : (box17503_8_gram1110_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_8_gram1126_run0 := by decide +kernel

theorem box17503_8_gram1126_run : box17503_8_gram1110_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_8_gram1126_run0 :=
  box17503_8_gram1126_run0_eq

def box17503_8_gram1126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1126_run0 0 0 1 10 (134972278045933) false).map Grid.toRows)
def box17503_8_gram1126_left : Option (Grid 11) := box17503_8_gram1126_leftRows.map Grid.ofRows
theorem box17503_8_gram1126_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1126_run0 0 0 1 10 (134972278045933) false = box17503_8_gram1126_left := by decide +kernel

def box17503_8_gram1126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1126_run0 0 0 1 10 (134972278045933) true).map Grid.toRows)
def box17503_8_gram1126_right : Option (Grid 11) := box17503_8_gram1126_rightRows.map Grid.ofRows
theorem box17503_8_gram1126_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1126_run0 0 0 1 10 (134972278045933) true = box17503_8_gram1126_right := by decide +kernel

theorem box17503_8_gram1157_run : box17503_8_gram923_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram923_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram923_right

def box17503_8_gram1157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram923_right 0 0 1 8 (149137040706825) false).map Grid.toRows)
def box17503_8_gram1157_left : Option (Grid 11) := box17503_8_gram1157_leftRows.map Grid.ofRows
theorem box17503_8_gram1157_left_eq : splitChild? row17503Orientation.signs box17503_8_gram923_right 0 0 1 8 (149137040706825) false = box17503_8_gram1157_left := by decide +kernel

def box17503_8_gram1157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram923_right 0 0 1 8 (149137040706825) true).map Grid.toRows)
def box17503_8_gram1157_right : Option (Grid 11) := box17503_8_gram1157_rightRows.map Grid.ofRows
theorem box17503_8_gram1157_right_eq : splitChild? row17503Orientation.signs box17503_8_gram923_right 0 0 1 8 (149137040706825) true = box17503_8_gram1157_right := by decide +kernel

def box17503_8_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1157_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_8_gram1181_run0 : Option (Grid 11) := box17503_8_gram1181_run0Rows.map Grid.ofRows
theorem box17503_8_gram1181_run0_eq : (box17503_8_gram1157_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_8_gram1181_run0 := by decide +kernel

theorem box17503_8_gram1181_run : box17503_8_gram1157_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_8_gram1181_run0 :=
  box17503_8_gram1181_run0_eq

def box17503_8_gram1181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1181_run0 0 0 1 10 (122349429750258) false).map Grid.toRows)
def box17503_8_gram1181_left : Option (Grid 11) := box17503_8_gram1181_leftRows.map Grid.ofRows
theorem box17503_8_gram1181_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1181_run0 0 0 1 10 (122349429750258) false = box17503_8_gram1181_left := by decide +kernel

def box17503_8_gram1181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1181_run0 0 0 1 10 (122349429750258) true).map Grid.toRows)
def box17503_8_gram1181_right : Option (Grid 11) := box17503_8_gram1181_rightRows.map Grid.ofRows
theorem box17503_8_gram1181_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1181_run0 0 0 1 10 (122349429750258) true = box17503_8_gram1181_right := by decide +kernel

def box17503_8_gram1217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1181_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_8_gram1217_run0 : Option (Grid 11) := box17503_8_gram1217_run0Rows.map Grid.ofRows
theorem box17503_8_gram1217_run0_eq : (box17503_8_gram1181_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_8_gram1217_run0 := by decide +kernel

theorem box17503_8_gram1217_run : box17503_8_gram1181_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_8_gram1217_run0 :=
  box17503_8_gram1217_run0_eq

def box17503_8_gram1217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1217_run0 0 0 8 10 (-21366643384857) false).map Grid.toRows)
def box17503_8_gram1217_left : Option (Grid 11) := box17503_8_gram1217_leftRows.map Grid.ofRows
theorem box17503_8_gram1217_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1217_run0 0 0 8 10 (-21366643384857) false = box17503_8_gram1217_left := by decide +kernel

def box17503_8_gram1217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1217_run0 0 0 8 10 (-21366643384857) true).map Grid.toRows)
def box17503_8_gram1217_right : Option (Grid 11) := box17503_8_gram1217_rightRows.map Grid.ofRows
theorem box17503_8_gram1217_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1217_run0 0 0 8 10 (-21366643384857) true = box17503_8_gram1217_right := by decide +kernel

theorem box17503_8_gram1218_run : box17503_8_gram1217_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1217_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1217_left

def box17503_8_gram1218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1217_left 0 0 1 8 (173611780115567) false).map Grid.toRows)
def box17503_8_gram1218_left : Option (Grid 11) := box17503_8_gram1218_leftRows.map Grid.ofRows
theorem box17503_8_gram1218_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1217_left 0 0 1 8 (173611780115567) false = box17503_8_gram1218_left := by decide +kernel

def box17503_8_gram1218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1217_left 0 0 1 8 (173611780115567) true).map Grid.toRows)
def box17503_8_gram1218_right : Option (Grid 11) := box17503_8_gram1218_rightRows.map Grid.ofRows
theorem box17503_8_gram1218_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1217_left 0 0 1 8 (173611780115567) true = box17503_8_gram1218_right := by decide +kernel

def box17503_8_gram1286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram922_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_8_gram1286_run0 : Option (Grid 11) := box17503_8_gram1286_run0Rows.map Grid.ofRows
theorem box17503_8_gram1286_run0_eq : (box17503_8_gram922_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_8_gram1286_run0 := by decide +kernel

theorem box17503_8_gram1286_run : box17503_8_gram922_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_8_gram1286_run0 :=
  box17503_8_gram1286_run0_eq

def box17503_8_gram1286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1286_run0 0 0 8 10 (-46612339976207) false).map Grid.toRows)
def box17503_8_gram1286_left : Option (Grid 11) := box17503_8_gram1286_leftRows.map Grid.ofRows
theorem box17503_8_gram1286_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1286_run0 0 0 8 10 (-46612339976207) false = box17503_8_gram1286_left := by decide +kernel

def box17503_8_gram1286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1286_run0 0 0 8 10 (-46612339976207) true).map Grid.toRows)
def box17503_8_gram1286_right : Option (Grid 11) := box17503_8_gram1286_rightRows.map Grid.ofRows
theorem box17503_8_gram1286_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1286_run0 0 0 8 10 (-46612339976207) true = box17503_8_gram1286_right := by decide +kernel

theorem box17503_8_gram1287_run : box17503_8_gram1286_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1286_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1286_left

def box17503_8_gram1287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1286_left 0 0 1 8 (149137040706825) false).map Grid.toRows)
def box17503_8_gram1287_left : Option (Grid 11) := box17503_8_gram1287_leftRows.map Grid.ofRows
theorem box17503_8_gram1287_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1286_left 0 0 1 8 (149137040706825) false = box17503_8_gram1287_left := by decide +kernel

def box17503_8_gram1287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1286_left 0 0 1 8 (149137040706825) true).map Grid.toRows)
def box17503_8_gram1287_right : Option (Grid 11) := box17503_8_gram1287_rightRows.map Grid.ofRows
theorem box17503_8_gram1287_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1286_left 0 0 1 8 (149137040706825) true = box17503_8_gram1287_right := by decide +kernel

theorem box17503_8_gram1288_run : box17503_8_gram1287_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1287_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1287_left

def box17503_8_gram1288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1287_left 0 0 1 10 (172840822932959) false).map Grid.toRows)
def box17503_8_gram1288_left : Option (Grid 11) := box17503_8_gram1288_leftRows.map Grid.ofRows
theorem box17503_8_gram1288_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1287_left 0 0 1 10 (172840822932959) false = box17503_8_gram1288_left := by decide +kernel

def box17503_8_gram1288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1287_left 0 0 1 10 (172840822932959) true).map Grid.toRows)
def box17503_8_gram1288_right : Option (Grid 11) := box17503_8_gram1288_rightRows.map Grid.ofRows
theorem box17503_8_gram1288_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1287_left 0 0 1 10 (172840822932959) true = box17503_8_gram1288_right := by decide +kernel

theorem box17503_8_gram1289_run : box17503_8_gram1288_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1288_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1288_left

def box17503_8_gram1289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1288_left 0 0 8 10 (-71858036567558) false).map Grid.toRows)
def box17503_8_gram1289_left : Option (Grid 11) := box17503_8_gram1289_leftRows.map Grid.ofRows
theorem box17503_8_gram1289_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1288_left 0 0 8 10 (-71858036567558) false = box17503_8_gram1289_left := by decide +kernel

def box17503_8_gram1289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1288_left 0 0 8 10 (-71858036567558) true).map Grid.toRows)
def box17503_8_gram1289_right : Option (Grid 11) := box17503_8_gram1289_rightRows.map Grid.ofRows
theorem box17503_8_gram1289_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1288_left 0 0 8 10 (-71858036567558) true = box17503_8_gram1289_right := by decide +kernel

def box17503_8_gram1336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1288_right.bind (run row17503Orientation.signs 2 0xa041a031))).map Grid.toRows)
def box17503_8_gram1336_run0 : Option (Grid 11) := box17503_8_gram1336_run0Rows.map Grid.ofRows
theorem box17503_8_gram1336_run0_eq : (box17503_8_gram1288_right.bind (run row17503Orientation.signs 2 0xa041a031)) = box17503_8_gram1336_run0 := by decide +kernel

theorem box17503_8_gram1336_run : box17503_8_gram1288_right.bind (run row17503Orientation.signs 2 0xa041a031) = box17503_8_gram1336_run0 :=
  box17503_8_gram1336_run0_eq

def box17503_8_gram1336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1336_run0 0 0 8 10 (-71858036567558) false).map Grid.toRows)
def box17503_8_gram1336_left : Option (Grid 11) := box17503_8_gram1336_leftRows.map Grid.ofRows
theorem box17503_8_gram1336_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1336_run0 0 0 8 10 (-71858036567558) false = box17503_8_gram1336_left := by decide +kernel

def box17503_8_gram1336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1336_run0 0 0 8 10 (-71858036567558) true).map Grid.toRows)
def box17503_8_gram1336_right : Option (Grid 11) := box17503_8_gram1336_rightRows.map Grid.ofRows
theorem box17503_8_gram1336_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1336_run0 0 0 8 10 (-71858036567558) true = box17503_8_gram1336_right := by decide +kernel

def box17503_8_gram1383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1287_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_8_gram1383_run0 : Option (Grid 11) := box17503_8_gram1383_run0Rows.map Grid.ofRows
theorem box17503_8_gram1383_run0_eq : (box17503_8_gram1287_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_8_gram1383_run0 := by decide +kernel

theorem box17503_8_gram1383_run : box17503_8_gram1287_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_8_gram1383_run0 :=
  box17503_8_gram1383_run0_eq

def box17503_8_gram1383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1383_run0 0 0 1 10 (172840822932959) false).map Grid.toRows)
def box17503_8_gram1383_left : Option (Grid 11) := box17503_8_gram1383_leftRows.map Grid.ofRows
theorem box17503_8_gram1383_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1383_run0 0 0 1 10 (172840822932959) false = box17503_8_gram1383_left := by decide +kernel

def box17503_8_gram1383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1383_run0 0 0 1 10 (172840822932959) true).map Grid.toRows)
def box17503_8_gram1383_right : Option (Grid 11) := box17503_8_gram1383_rightRows.map Grid.ofRows
theorem box17503_8_gram1383_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1383_run0 0 0 1 10 (172840822932959) true = box17503_8_gram1383_right := by decide +kernel

theorem box17503_8_gram1384_run : box17503_8_gram1383_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1383_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1383_left

def box17503_8_gram1384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1383_left 0 0 8 10 (-71858036567558) false).map Grid.toRows)
def box17503_8_gram1384_left : Option (Grid 11) := box17503_8_gram1384_leftRows.map Grid.ofRows
theorem box17503_8_gram1384_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1383_left 0 0 8 10 (-71858036567558) false = box17503_8_gram1384_left := by decide +kernel

def box17503_8_gram1384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1383_left 0 0 8 10 (-71858036567558) true).map Grid.toRows)
def box17503_8_gram1384_right : Option (Grid 11) := box17503_8_gram1384_rightRows.map Grid.ofRows
theorem box17503_8_gram1384_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1383_left 0 0 8 10 (-71858036567558) true = box17503_8_gram1384_right := by decide +kernel

theorem box17503_8_gram1440_run : box17503_8_gram1286_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1286_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1286_right

def box17503_8_gram1440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1286_right 0 0 1 8 (149137040706825) false).map Grid.toRows)
def box17503_8_gram1440_left : Option (Grid 11) := box17503_8_gram1440_leftRows.map Grid.ofRows
theorem box17503_8_gram1440_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1286_right 0 0 1 8 (149137040706825) false = box17503_8_gram1440_left := by decide +kernel

def box17503_8_gram1440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1286_right 0 0 1 8 (149137040706825) true).map Grid.toRows)
def box17503_8_gram1440_right : Option (Grid 11) := box17503_8_gram1440_rightRows.map Grid.ofRows
theorem box17503_8_gram1440_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1286_right 0 0 1 8 (149137040706825) true = box17503_8_gram1440_right := by decide +kernel

def box17503_8_gram1441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1440_left.bind (run row17503Orientation.signs 2 0xa0838031))).map Grid.toRows)
def box17503_8_gram1441_run0 : Option (Grid 11) := box17503_8_gram1441_run0Rows.map Grid.ofRows
theorem box17503_8_gram1441_run0_eq : (box17503_8_gram1440_left.bind (run row17503Orientation.signs 2 0xa0838031)) = box17503_8_gram1441_run0 := by decide +kernel

theorem box17503_8_gram1441_run : box17503_8_gram1440_left.bind (run row17503Orientation.signs 2 0xa0838031) = box17503_8_gram1441_run0 :=
  box17503_8_gram1441_run0_eq

def box17503_8_gram1441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1441_run0 0 0 1 10 (172840822932959) false).map Grid.toRows)
def box17503_8_gram1441_left : Option (Grid 11) := box17503_8_gram1441_leftRows.map Grid.ofRows
theorem box17503_8_gram1441_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1441_run0 0 0 1 10 (172840822932959) false = box17503_8_gram1441_left := by decide +kernel

def box17503_8_gram1441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1441_run0 0 0 1 10 (172840822932959) true).map Grid.toRows)
def box17503_8_gram1441_right : Option (Grid 11) := box17503_8_gram1441_rightRows.map Grid.ofRows
theorem box17503_8_gram1441_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1441_run0 0 0 1 10 (172840822932959) true = box17503_8_gram1441_right := by decide +kernel

def box17503_8_gram1502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1440_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_8_gram1502_run0 : Option (Grid 11) := box17503_8_gram1502_run0Rows.map Grid.ofRows
theorem box17503_8_gram1502_run0_eq : (box17503_8_gram1440_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_8_gram1502_run0 := by decide +kernel

theorem box17503_8_gram1502_run : box17503_8_gram1440_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_8_gram1502_run0 :=
  box17503_8_gram1502_run0_eq

def box17503_8_gram1502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1502_run0 0 0 1 10 (172840822932959) false).map Grid.toRows)
def box17503_8_gram1502_left : Option (Grid 11) := box17503_8_gram1502_leftRows.map Grid.ofRows
theorem box17503_8_gram1502_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1502_run0 0 0 1 10 (172840822932959) false = box17503_8_gram1502_left := by decide +kernel

def box17503_8_gram1502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1502_run0 0 0 1 10 (172840822932959) true).map Grid.toRows)
def box17503_8_gram1502_right : Option (Grid 11) := box17503_8_gram1502_rightRows.map Grid.ofRows
theorem box17503_8_gram1502_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1502_run0 0 0 1 10 (172840822932959) true = box17503_8_gram1502_right := by decide +kernel

theorem box17503_8_gram1503_run : box17503_8_gram1502_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1502_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1502_left

def box17503_8_gram1503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1502_left 0 0 8 10 (-21366643384857) false).map Grid.toRows)
def box17503_8_gram1503_left : Option (Grid 11) := box17503_8_gram1503_leftRows.map Grid.ofRows
theorem box17503_8_gram1503_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1502_left 0 0 8 10 (-21366643384857) false = box17503_8_gram1503_left := by decide +kernel

def box17503_8_gram1503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1502_left 0 0 8 10 (-21366643384857) true).map Grid.toRows)
def box17503_8_gram1503_right : Option (Grid 11) := box17503_8_gram1503_rightRows.map Grid.ofRows
theorem box17503_8_gram1503_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1502_left 0 0 8 10 (-21366643384857) true = box17503_8_gram1503_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
