module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30597 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30597_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30597Pattern row30597Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box30597_15_start : Option (Grid 12) := box30597_15_startRows.map Grid.ofRows
theorem box30597_15_start_eq : (some (angleStart row30597Pattern row30597Cuts (209329421742506, 209698857649439))) = box30597_15_start := by decide +kernel

def box30597_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_start.bind (run row30597Orientation.signs 6 0xa675a1752175a7b2b5a2b062))).map Grid.toRows)
def box30597_15_gram0_run0 : Option (Grid 12) := box30597_15_gram0_run0Rows.map Grid.ofRows
theorem box30597_15_gram0_run0_eq : (box30597_15_start.bind (run row30597Orientation.signs 6 0xa675a1752175a7b2b5a2b062)) = box30597_15_gram0_run0 := by decide +kernel

theorem box30597_15_gram0_run : box30597_15_start.bind (run row30597Orientation.signs 6 0xa675a1752175a7b2b5a2b062) = box30597_15_gram0_run0 :=
  box30597_15_gram0_run0_eq

def box30597_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram0_run0 0 0 1 10 (148124412832368) false).map Grid.toRows)
def box30597_15_gram0_left : Option (Grid 12) := box30597_15_gram0_leftRows.map Grid.ofRows
theorem box30597_15_gram0_left_eq : splitChild? row30597Orientation.signs box30597_15_gram0_run0 0 0 1 10 (148124412832368) false = box30597_15_gram0_left := by decide +kernel

def box30597_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram0_run0 0 0 1 10 (148124412832368) true).map Grid.toRows)
def box30597_15_gram0_right : Option (Grid 12) := box30597_15_gram0_rightRows.map Grid.ofRows
theorem box30597_15_gram0_right_eq : splitChild? row30597Orientation.signs box30597_15_gram0_run0 0 0 1 10 (148124412832368) true = box30597_15_gram0_right := by decide +kernel

def box30597_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051))).map Grid.toRows)
def box30597_15_gram1_run0 : Option (Grid 12) := box30597_15_gram1_run0Rows.map Grid.ofRows
theorem box30597_15_gram1_run0_eq : (box30597_15_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051)) = box30597_15_gram1_run0 := by decide +kernel

theorem box30597_15_gram1_run : box30597_15_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051) = box30597_15_gram1_run0 :=
  box30597_15_gram1_run0_eq

def box30597_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram1_run0 0 0 1 2 (114214096899535) false).map Grid.toRows)
def box30597_15_gram1_left : Option (Grid 12) := box30597_15_gram1_leftRows.map Grid.ofRows
theorem box30597_15_gram1_left_eq : splitChild? row30597Orientation.signs box30597_15_gram1_run0 0 0 1 2 (114214096899535) false = box30597_15_gram1_left := by decide +kernel

def box30597_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram1_run0 0 0 1 2 (114214096899535) true).map Grid.toRows)
def box30597_15_gram1_right : Option (Grid 12) := box30597_15_gram1_rightRows.map Grid.ofRows
theorem box30597_15_gram1_right_eq : splitChild? row30597Orientation.signs box30597_15_gram1_run0 0 0 1 2 (114214096899535) true = box30597_15_gram1_right := by decide +kernel

def box30597_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram1_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
def box30597_15_gram3_run0 : Option (Grid 12) := box30597_15_gram3_run0Rows.map Grid.ofRows
theorem box30597_15_gram3_run0_eq : (box30597_15_gram1_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_15_gram3_run0 := by decide +kernel

theorem box30597_15_gram3_run : box30597_15_gram1_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_15_gram3_run0 :=
  box30597_15_gram3_run0_eq

def box30597_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram3_run0 0 0 1 10 (117337190423833) false).map Grid.toRows)
def box30597_15_gram3_left : Option (Grid 12) := box30597_15_gram3_leftRows.map Grid.ofRows
theorem box30597_15_gram3_left_eq : splitChild? row30597Orientation.signs box30597_15_gram3_run0 0 0 1 10 (117337190423833) false = box30597_15_gram3_left := by decide +kernel

def box30597_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram3_run0 0 0 1 10 (117337190423833) true).map Grid.toRows)
def box30597_15_gram3_right : Option (Grid 12) := box30597_15_gram3_rightRows.map Grid.ofRows
theorem box30597_15_gram3_right_eq : splitChild? row30597Orientation.signs box30597_15_gram3_run0 0 0 1 10 (117337190423833) true = box30597_15_gram3_right := by decide +kernel

def box30597_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram0_right.bind (run row30597Orientation.signs 2 0xb1a5a451))).map Grid.toRows)
def box30597_15_gram46_run0 : Option (Grid 12) := box30597_15_gram46_run0Rows.map Grid.ofRows
theorem box30597_15_gram46_run0_eq : (box30597_15_gram0_right.bind (run row30597Orientation.signs 2 0xb1a5a451)) = box30597_15_gram46_run0 := by decide +kernel

theorem box30597_15_gram46_run : box30597_15_gram0_right.bind (run row30597Orientation.signs 2 0xb1a5a451) = box30597_15_gram46_run0 :=
  box30597_15_gram46_run0_eq

def box30597_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram46_run0 0 0 1 2 (112048712844270) false).map Grid.toRows)
def box30597_15_gram46_left : Option (Grid 12) := box30597_15_gram46_leftRows.map Grid.ofRows
theorem box30597_15_gram46_left_eq : splitChild? row30597Orientation.signs box30597_15_gram46_run0 0 0 1 2 (112048712844270) false = box30597_15_gram46_left := by decide +kernel

def box30597_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram46_run0 0 0 1 2 (112048712844270) true).map Grid.toRows)
def box30597_15_gram46_right : Option (Grid 12) := box30597_15_gram46_rightRows.map Grid.ofRows
theorem box30597_15_gram46_right_eq : splitChild? row30597Orientation.signs box30597_15_gram46_run0 0 0 1 2 (112048712844270) true = box30597_15_gram46_right := by decide +kernel

def box30597_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram46_left.bind (run row30597Orientation.signs 8 0x71545471715454717154547171522160))).map Grid.toRows)
def box30597_15_gram47_run0 : Option (Grid 12) := box30597_15_gram47_run0Rows.map Grid.ofRows
theorem box30597_15_gram47_run0_eq : (box30597_15_gram46_left.bind (run row30597Orientation.signs 8 0x71545471715454717154547171522160)) = box30597_15_gram47_run0 := by decide +kernel

theorem box30597_15_gram47_run : box30597_15_gram46_left.bind (run row30597Orientation.signs 8 0x71545471715454717154547171522160) = box30597_15_gram47_run0 :=
  box30597_15_gram47_run0_eq

def box30597_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram47_run0 0 0 1 10 (178911635240903) false).map Grid.toRows)
def box30597_15_gram47_left : Option (Grid 12) := box30597_15_gram47_leftRows.map Grid.ofRows
theorem box30597_15_gram47_left_eq : splitChild? row30597Orientation.signs box30597_15_gram47_run0 0 0 1 10 (178911635240903) false = box30597_15_gram47_left := by decide +kernel

def box30597_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram47_run0 0 0 1 10 (178911635240903) true).map Grid.toRows)
def box30597_15_gram47_right : Option (Grid 12) := box30597_15_gram47_rightRows.map Grid.ofRows
theorem box30597_15_gram47_right_eq : splitChild? row30597Orientation.signs box30597_15_gram47_run0 0 0 1 10 (178911635240903) true = box30597_15_gram47_right := by decide +kernel

def box30597_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram47_right.bind (run row30597Orientation.signs 1 0xa451))).map Grid.toRows)
def box30597_15_gram49_run0 : Option (Grid 12) := box30597_15_gram49_run0Rows.map Grid.ofRows
theorem box30597_15_gram49_run0_eq : (box30597_15_gram47_right.bind (run row30597Orientation.signs 1 0xa451)) = box30597_15_gram49_run0 := by decide +kernel

theorem box30597_15_gram49_run : box30597_15_gram47_right.bind (run row30597Orientation.signs 1 0xa451) = box30597_15_gram49_run0 :=
  box30597_15_gram49_run0_eq

def box30597_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram49_run0 0 0 1 2 (85764612199986) false).map Grid.toRows)
def box30597_15_gram49_left : Option (Grid 12) := box30597_15_gram49_leftRows.map Grid.ofRows
theorem box30597_15_gram49_left_eq : splitChild? row30597Orientation.signs box30597_15_gram49_run0 0 0 1 2 (85764612199986) false = box30597_15_gram49_left := by decide +kernel

def box30597_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram49_run0 0 0 1 2 (85764612199986) true).map Grid.toRows)
def box30597_15_gram49_right : Option (Grid 12) := box30597_15_gram49_rightRows.map Grid.ofRows
theorem box30597_15_gram49_right_eq : splitChild? row30597Orientation.signs box30597_15_gram49_run0 0 0 1 2 (85764612199986) true = box30597_15_gram49_right := by decide +kernel

def box30597_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram49_right.bind (run row30597Orientation.signs 32 0x7385427521757154715270526052547140515021857053702175807571547152547121757154547150217154715254716350217571547152705260525471b321502132705320312021757154b1a2715270525471502132702175a2657154715270525471a621502121757154a4b264527152547121757152))).map Grid.toRows)
def box30597_15_gram51_run0 : Option (Grid 12) := box30597_15_gram51_run0Rows.map Grid.ofRows
theorem box30597_15_gram51_run0_eq : (box30597_15_gram49_right.bind (run row30597Orientation.signs 32 0x7385427521757154715270526052547140515021857053702175807571547152547121757154547150217154715254716350217571547152705260525471b321502132705320312021757154b1a2715270525471502132702175a2657154715270525471a621502121757154a4b264527152547121757152)) = box30597_15_gram51_run0 := by decide +kernel

def box30597_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram51_run0.bind (run row30597Orientation.signs 28 0x7385427521757154715270526052547140515021857053702175807571547152547121757154547150217154715254716350217571547152))).map Grid.toRows)
def box30597_15_gram51_run32 : Option (Grid 12) := box30597_15_gram51_run32Rows.map Grid.ofRows
theorem box30597_15_gram51_run32_eq : (box30597_15_gram51_run0.bind (run row30597Orientation.signs 28 0x7385427521757154715270526052547140515021857053702175807571547152547121757154547150217154715254716350217571547152)) = box30597_15_gram51_run32 := by decide +kernel

theorem box30597_15_gram51_run : box30597_15_gram49_right.bind (run row30597Orientation.signs 60 0x7385427521757154715270526052547140515021857053702175807571547152547121757154547150217154715254716350217571547152705260525471b321502132705320312021757154b1a2715270525471502132702175a2657154715270525471a621502121757154a4b264527152547121757152) = box30597_15_gram51_run32 :=
  run_from_eq row30597Orientation.signs 32 28 0x7385427521757154715270526052547140515021857053702175807571547152547121757154547150217154715254716350217571547152705260525471b321502132705320312021757154b1a2715270525471502132702175a2657154715270525471a621502121757154a4b264527152547121757152 box30597_15_gram51_run0_eq (box30597_15_gram51_run32_eq)

def box30597_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram51_run32 0 0 1 10 (194305246445171) false).map Grid.toRows)
def box30597_15_gram51_left : Option (Grid 12) := box30597_15_gram51_leftRows.map Grid.ofRows
theorem box30597_15_gram51_left_eq : splitChild? row30597Orientation.signs box30597_15_gram51_run32 0 0 1 10 (194305246445171) false = box30597_15_gram51_left := by decide +kernel

def box30597_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram51_run32 0 0 1 10 (194305246445171) true).map Grid.toRows)
def box30597_15_gram51_right : Option (Grid 12) := box30597_15_gram51_rightRows.map Grid.ofRows
theorem box30597_15_gram51_right_eq : splitChild? row30597Orientation.signs box30597_15_gram51_run32 0 0 1 10 (194305246445171) true = box30597_15_gram51_right := by decide +kernel

def box30597_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram46_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
def box30597_15_gram58_run0 : Option (Grid 12) := box30597_15_gram58_run0Rows.map Grid.ofRows
theorem box30597_15_gram58_run0_eq : (box30597_15_gram46_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_15_gram58_run0 := by decide +kernel

theorem box30597_15_gram58_run : box30597_15_gram46_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_15_gram58_run0 :=
  box30597_15_gram58_run0_eq

def box30597_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram58_run0 0 0 1 10 (178911635240903) false).map Grid.toRows)
def box30597_15_gram58_left : Option (Grid 12) := box30597_15_gram58_leftRows.map Grid.ofRows
theorem box30597_15_gram58_left_eq : splitChild? row30597Orientation.signs box30597_15_gram58_run0 0 0 1 10 (178911635240903) false = box30597_15_gram58_left := by decide +kernel

def box30597_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram58_run0 0 0 1 10 (178911635240903) true).map Grid.toRows)
def box30597_15_gram58_right : Option (Grid 12) := box30597_15_gram58_rightRows.map Grid.ofRows
theorem box30597_15_gram58_right_eq : splitChild? row30597Orientation.signs box30597_15_gram58_run0 0 0 1 10 (178911635240903) true = box30597_15_gram58_right := by decide +kernel

theorem box30597_15_gram84_run : box30597_15_gram58_right.bind (run row30597Orientation.signs 0 0x0) = box30597_15_gram58_right :=
  run_from_zero row30597Orientation.signs 0 box30597_15_gram58_right

def box30597_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram58_right 0 0 1 2 (139078078831328) false).map Grid.toRows)
def box30597_15_gram84_left : Option (Grid 12) := box30597_15_gram84_leftRows.map Grid.ofRows
theorem box30597_15_gram84_left_eq : splitChild? row30597Orientation.signs box30597_15_gram58_right 0 0 1 2 (139078078831328) false = box30597_15_gram84_left := by decide +kernel

def box30597_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram58_right 0 0 1 2 (139078078831328) true).map Grid.toRows)
def box30597_15_gram84_right : Option (Grid 12) := box30597_15_gram84_rightRows.map Grid.ofRows
theorem box30597_15_gram84_right_eq : splitChild? row30597Orientation.signs box30597_15_gram58_right 0 0 1 2 (139078078831328) true = box30597_15_gram84_right := by decide +kernel

def box30597_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram84_left.bind (run row30597Orientation.signs 2 0x54717152))).map Grid.toRows)
def box30597_15_gram85_run0 : Option (Grid 12) := box30597_15_gram85_run0Rows.map Grid.ofRows
theorem box30597_15_gram85_run0_eq : (box30597_15_gram84_left.bind (run row30597Orientation.signs 2 0x54717152)) = box30597_15_gram85_run0 := by decide +kernel

theorem box30597_15_gram85_run : box30597_15_gram84_left.bind (run row30597Orientation.signs 2 0x54717152) = box30597_15_gram85_run0 :=
  box30597_15_gram85_run0_eq

def box30597_15_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram85_run0 0 0 1 10 (194305246445171) false).map Grid.toRows)
def box30597_15_gram85_left : Option (Grid 12) := box30597_15_gram85_leftRows.map Grid.ofRows
theorem box30597_15_gram85_left_eq : splitChild? row30597Orientation.signs box30597_15_gram85_run0 0 0 1 10 (194305246445171) false = box30597_15_gram85_left := by decide +kernel

def box30597_15_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram85_run0 0 0 1 10 (194305246445171) true).map Grid.toRows)
def box30597_15_gram85_right : Option (Grid 12) := box30597_15_gram85_rightRows.map Grid.ofRows
theorem box30597_15_gram85_right_eq : splitChild? row30597Orientation.signs box30597_15_gram85_run0 0 0 1 10 (194305246445171) true = box30597_15_gram85_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
