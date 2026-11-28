module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13172 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box13172_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13172Pattern row13172Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box13172_15_start : Option (Grid 12) := box13172_15_startRows.map Grid.ofRows
theorem box13172_15_start_eq : (some (angleStart row13172Pattern row13172Cuts (209329421742506, 209698857649439))) = box13172_15_start := by decide +kernel

def box13172_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_start.bind (run row13172Orientation.signs 9 0x84b995b842a7a9b6a276b085a574b7a2a372))).map Grid.toRows)
def box13172_15_gram0_run0 : Option (Grid 12) := box13172_15_gram0_run0Rows.map Grid.ofRows
theorem box13172_15_gram0_run0_eq : (box13172_15_start.bind (run row13172Orientation.signs 9 0x84b995b842a7a9b6a276b085a574b7a2a372)) = box13172_15_gram0_run0 := by decide +kernel

theorem box13172_15_gram0_run : box13172_15_start.bind (run row13172Orientation.signs 9 0x84b995b842a7a9b6a276b085a574b7a2a372) = box13172_15_gram0_run0 :=
  box13172_15_gram0_run0_eq

def box13172_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram0_run0 0 0 3 10 (-129539168934938) false).map Grid.toRows)
def box13172_15_gram0_left : Option (Grid 12) := box13172_15_gram0_leftRows.map Grid.ofRows
theorem box13172_15_gram0_left_eq : splitChild? row13172Orientation.signs box13172_15_gram0_run0 0 0 3 10 (-129539168934938) false = box13172_15_gram0_left := by decide +kernel

def box13172_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram0_run0 0 0 3 10 (-129539168934938) true).map Grid.toRows)
def box13172_15_gram0_right : Option (Grid 12) := box13172_15_gram0_rightRows.map Grid.ofRows
theorem box13172_15_gram0_right_eq : splitChild? row13172Orientation.signs box13172_15_gram0_run0 0 0 3 10 (-129539168934938) true = box13172_15_gram0_right := by decide +kernel

theorem box13172_15_gram16_run : box13172_15_gram0_right.bind (run row13172Orientation.signs 0 0x0) = box13172_15_gram0_right :=
  run_from_zero row13172Orientation.signs 0 box13172_15_gram0_right

def box13172_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram0_right 0 0 3 4 (108219688388556) false).map Grid.toRows)
def box13172_15_gram16_left : Option (Grid 12) := box13172_15_gram16_leftRows.map Grid.ofRows
theorem box13172_15_gram16_left_eq : splitChild? row13172Orientation.signs box13172_15_gram0_right 0 0 3 4 (108219688388556) false = box13172_15_gram16_left := by decide +kernel

def box13172_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram0_right 0 0 3 4 (108219688388556) true).map Grid.toRows)
def box13172_15_gram16_right : Option (Grid 12) := box13172_15_gram16_rightRows.map Grid.ofRows
theorem box13172_15_gram16_right_eq : splitChild? row13172Orientation.signs box13172_15_gram0_right 0 0 3 4 (108219688388556) true = box13172_15_gram16_right := by decide +kernel

def box13172_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram16_left.bind (run row13172Orientation.signs 1 0x4031))).map Grid.toRows)
def box13172_15_gram17_run0 : Option (Grid 12) := box13172_15_gram17_run0Rows.map Grid.ofRows
theorem box13172_15_gram17_run0_eq : (box13172_15_gram16_left.bind (run row13172Orientation.signs 1 0x4031)) = box13172_15_gram17_run0 := by decide +kernel

theorem box13172_15_gram17_run : box13172_15_gram16_left.bind (run row13172Orientation.signs 1 0x4031) = box13172_15_gram17_run0 :=
  box13172_15_gram17_run0_eq

def box13172_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram17_run0 0 0 3 10 (-89459324577688) false).map Grid.toRows)
def box13172_15_gram17_left : Option (Grid 12) := box13172_15_gram17_leftRows.map Grid.ofRows
theorem box13172_15_gram17_left_eq : splitChild? row13172Orientation.signs box13172_15_gram17_run0 0 0 3 10 (-89459324577688) false = box13172_15_gram17_left := by decide +kernel

def box13172_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram17_run0 0 0 3 10 (-89459324577688) true).map Grid.toRows)
def box13172_15_gram17_right : Option (Grid 12) := box13172_15_gram17_rightRows.map Grid.ofRows
theorem box13172_15_gram17_right_eq : splitChild? row13172Orientation.signs box13172_15_gram17_run0 0 0 3 10 (-89459324577688) true = box13172_15_gram17_right := by decide +kernel

def box13172_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram17_left.bind (run row13172Orientation.signs 1 0x63a7))).map Grid.toRows)
def box13172_15_gram18_run0 : Option (Grid 12) := box13172_15_gram18_run0Rows.map Grid.ofRows
theorem box13172_15_gram18_run0_eq : (box13172_15_gram17_left.bind (run row13172Orientation.signs 1 0x63a7)) = box13172_15_gram18_run0 := by decide +kernel

theorem box13172_15_gram18_run : box13172_15_gram17_left.bind (run row13172Orientation.signs 1 0x63a7) = box13172_15_gram18_run0 :=
  box13172_15_gram18_run0_eq

def box13172_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram18_run0 0 0 3 4 (69048030171079) false).map Grid.toRows)
def box13172_15_gram18_left : Option (Grid 12) := box13172_15_gram18_leftRows.map Grid.ofRows
theorem box13172_15_gram18_left_eq : splitChild? row13172Orientation.signs box13172_15_gram18_run0 0 0 3 4 (69048030171079) false = box13172_15_gram18_left := by decide +kernel

def box13172_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram18_run0 0 0 3 4 (69048030171079) true).map Grid.toRows)
def box13172_15_gram18_right : Option (Grid 12) := box13172_15_gram18_rightRows.map Grid.ofRows
theorem box13172_15_gram18_right_eq : splitChild? row13172Orientation.signs box13172_15_gram18_run0 0 0 3 4 (69048030171079) true = box13172_15_gram18_right := by decide +kernel

def box13172_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram18_right.bind (run row13172Orientation.signs 2 0xa0414031))).map Grid.toRows)
def box13172_15_gram32_run0 : Option (Grid 12) := box13172_15_gram32_run0Rows.map Grid.ofRows
theorem box13172_15_gram32_run0_eq : (box13172_15_gram18_right.bind (run row13172Orientation.signs 2 0xa0414031)) = box13172_15_gram32_run0 := by decide +kernel

theorem box13172_15_gram32_run : box13172_15_gram18_right.bind (run row13172Orientation.signs 2 0xa0414031) = box13172_15_gram32_run0 :=
  box13172_15_gram32_run0_eq

def box13172_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram32_run0 0 0 3 10 (-109499246756313) false).map Grid.toRows)
def box13172_15_gram32_left : Option (Grid 12) := box13172_15_gram32_leftRows.map Grid.ofRows
theorem box13172_15_gram32_left_eq : splitChild? row13172Orientation.signs box13172_15_gram32_run0 0 0 3 10 (-109499246756313) false = box13172_15_gram32_left := by decide +kernel

def box13172_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram32_run0 0 0 3 10 (-109499246756313) true).map Grid.toRows)
def box13172_15_gram32_right : Option (Grid 12) := box13172_15_gram32_rightRows.map Grid.ofRows
theorem box13172_15_gram32_right_eq : splitChild? row13172Orientation.signs box13172_15_gram32_run0 0 0 3 10 (-109499246756313) true = box13172_15_gram32_right := by decide +kernel

theorem box13172_15_gram33_run : box13172_15_gram32_left.bind (run row13172Orientation.signs 0 0x0) = box13172_15_gram32_left :=
  run_from_zero row13172Orientation.signs 0 box13172_15_gram32_left

def box13172_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram32_left 0 0 3 4 (88633859279817) false).map Grid.toRows)
def box13172_15_gram33_left : Option (Grid 12) := box13172_15_gram33_leftRows.map Grid.ofRows
theorem box13172_15_gram33_left_eq : splitChild? row13172Orientation.signs box13172_15_gram32_left 0 0 3 4 (88633859279817) false = box13172_15_gram33_left := by decide +kernel

def box13172_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram32_left 0 0 3 4 (88633859279817) true).map Grid.toRows)
def box13172_15_gram33_right : Option (Grid 12) := box13172_15_gram33_rightRows.map Grid.ofRows
theorem box13172_15_gram33_right_eq : splitChild? row13172Orientation.signs box13172_15_gram32_left 0 0 3 4 (88633859279817) true = box13172_15_gram33_right := by decide +kernel

def box13172_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram33_left.bind (run row13172Orientation.signs 15 0xb3a7b740b043b3a8a8b3b3a8b3a78740a873847384708740704390414031))).map Grid.toRows)
def box13172_15_gram34_run0 : Option (Grid 12) := box13172_15_gram34_run0Rows.map Grid.ofRows
theorem box13172_15_gram34_run0_eq : (box13172_15_gram33_left.bind (run row13172Orientation.signs 15 0xb3a7b740b043b3a8a8b3b3a8b3a78740a873847384708740704390414031)) = box13172_15_gram34_run0 := by decide +kernel

theorem box13172_15_gram34_run : box13172_15_gram33_left.bind (run row13172Orientation.signs 15 0xb3a7b740b043b3a8a8b3b3a8b3a78740a873847384708740704390414031) = box13172_15_gram34_run0 :=
  box13172_15_gram34_run0_eq

def box13172_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram34_run0 0 0 3 10 (-119519207845626) false).map Grid.toRows)
def box13172_15_gram34_left : Option (Grid 12) := box13172_15_gram34_leftRows.map Grid.ofRows
theorem box13172_15_gram34_left_eq : splitChild? row13172Orientation.signs box13172_15_gram34_run0 0 0 3 10 (-119519207845626) false = box13172_15_gram34_left := by decide +kernel

def box13172_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram34_run0 0 0 3 10 (-119519207845626) true).map Grid.toRows)
def box13172_15_gram34_right : Option (Grid 12) := box13172_15_gram34_rightRows.map Grid.ofRows
theorem box13172_15_gram34_right_eq : splitChild? row13172Orientation.signs box13172_15_gram34_run0 0 0 3 10 (-119519207845626) true = box13172_15_gram34_right := by decide +kernel

theorem box13172_15_gram72_run : box13172_15_gram32_right.bind (run row13172Orientation.signs 0 0x0) = box13172_15_gram32_right :=
  run_from_zero row13172Orientation.signs 0 box13172_15_gram32_right

def box13172_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram32_right 0 0 3 4 (88633859279817) false).map Grid.toRows)
def box13172_15_gram72_left : Option (Grid 12) := box13172_15_gram72_leftRows.map Grid.ofRows
theorem box13172_15_gram72_left_eq : splitChild? row13172Orientation.signs box13172_15_gram32_right 0 0 3 4 (88633859279817) false = box13172_15_gram72_left := by decide +kernel

def box13172_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram32_right 0 0 3 4 (88633859279817) true).map Grid.toRows)
def box13172_15_gram72_right : Option (Grid 12) := box13172_15_gram72_rightRows.map Grid.ofRows
theorem box13172_15_gram72_right_eq : splitChild? row13172Orientation.signs box13172_15_gram32_right 0 0 3 4 (88633859279817) true = box13172_15_gram72_right := by decide +kernel

def box13172_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram72_right.bind (run row13172Orientation.signs 2 0x70434031))).map Grid.toRows)
def box13172_15_gram86_run0 : Option (Grid 12) := box13172_15_gram86_run0Rows.map Grid.ofRows
theorem box13172_15_gram86_run0_eq : (box13172_15_gram72_right.bind (run row13172Orientation.signs 2 0x70434031)) = box13172_15_gram86_run0 := by decide +kernel

theorem box13172_15_gram86_run : box13172_15_gram72_right.bind (run row13172Orientation.signs 2 0x70434031) = box13172_15_gram86_run0 :=
  box13172_15_gram86_run0_eq

def box13172_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram86_run0 0 0 3 10 (-99479285667001) false).map Grid.toRows)
def box13172_15_gram86_left : Option (Grid 12) := box13172_15_gram86_leftRows.map Grid.ofRows
theorem box13172_15_gram86_left_eq : splitChild? row13172Orientation.signs box13172_15_gram86_run0 0 0 3 10 (-99479285667001) false = box13172_15_gram86_left := by decide +kernel

def box13172_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram86_run0 0 0 3 10 (-99479285667001) true).map Grid.toRows)
def box13172_15_gram86_right : Option (Grid 12) := box13172_15_gram86_rightRows.map Grid.ofRows
theorem box13172_15_gram86_right_eq : splitChild? row13172Orientation.signs box13172_15_gram86_run0 0 0 3 10 (-99479285667001) true = box13172_15_gram86_right := by decide +kernel

def box13172_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram86_left.bind (run row13172Orientation.signs 2 0xa8b3b3a4))).map Grid.toRows)
def box13172_15_gram87_run0 : Option (Grid 12) := box13172_15_gram87_run0Rows.map Grid.ofRows
theorem box13172_15_gram87_run0_eq : (box13172_15_gram86_left.bind (run row13172Orientation.signs 2 0xa8b3b3a4)) = box13172_15_gram87_run0 := by decide +kernel

theorem box13172_15_gram87_run : box13172_15_gram86_left.bind (run row13172Orientation.signs 2 0xa8b3b3a4) = box13172_15_gram87_run0 :=
  box13172_15_gram87_run0_eq

def box13172_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram87_run0 0 0 3 4 (98426773834186) false).map Grid.toRows)
def box13172_15_gram87_left : Option (Grid 12) := box13172_15_gram87_leftRows.map Grid.ofRows
theorem box13172_15_gram87_left_eq : splitChild? row13172Orientation.signs box13172_15_gram87_run0 0 0 3 4 (98426773834186) false = box13172_15_gram87_left := by decide +kernel

def box13172_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram87_run0 0 0 3 4 (98426773834186) true).map Grid.toRows)
def box13172_15_gram87_right : Option (Grid 12) := box13172_15_gram87_rightRows.map Grid.ofRows
theorem box13172_15_gram87_right_eq : splitChild? row13172Orientation.signs box13172_15_gram87_run0 0 0 3 4 (98426773834186) true = box13172_15_gram87_right := by decide +kernel

def box13172_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram87_left.bind (run row13172Orientation.signs 32 0xb74086b9b3a786b387a3b043b341b740b14063b993b890b8b3a7a8b3b043b341b740b140b3a7b043b740b3a8b0a8a8b3b043b3a8b3a7a873b7408740a0737043b04190414031))).map Grid.toRows)
def box13172_15_gram88_run0 : Option (Grid 12) := box13172_15_gram88_run0Rows.map Grid.ofRows
theorem box13172_15_gram88_run0_eq : (box13172_15_gram87_left.bind (run row13172Orientation.signs 32 0xb74086b9b3a786b387a3b043b341b740b14063b993b890b8b3a7a8b3b043b341b740b140b3a7b043b740b3a8b0a8a8b3b043b3a8b3a7a873b7408740a0737043b04190414031)) = box13172_15_gram88_run0 := by decide +kernel

def box13172_15_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram88_run0.bind (run row13172Orientation.signs 3 0xb74086b9b3a7))).map Grid.toRows)
def box13172_15_gram88_run32 : Option (Grid 12) := box13172_15_gram88_run32Rows.map Grid.ofRows
theorem box13172_15_gram88_run32_eq : (box13172_15_gram88_run0.bind (run row13172Orientation.signs 3 0xb74086b9b3a7)) = box13172_15_gram88_run32 := by decide +kernel

theorem box13172_15_gram88_run : box13172_15_gram87_left.bind (run row13172Orientation.signs 35 0xb74086b9b3a786b387a3b043b341b740b14063b993b890b8b3a7a8b3b043b341b740b140b3a7b043b740b3a8b0a8a8b3b043b3a8b3a7a873b7408740a0737043b04190414031) = box13172_15_gram88_run32 :=
  run_from_eq row13172Orientation.signs 32 3 0xb74086b9b3a786b387a3b043b341b740b14063b993b890b8b3a7a8b3b043b341b740b140b3a7b043b740b3a8b0a8a8b3b043b3a8b3a7a873b7408740a0737043b04190414031 box13172_15_gram88_run0_eq (box13172_15_gram88_run32_eq)

def box13172_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram88_run32 0 0 3 10 (-104489266211657) false).map Grid.toRows)
def box13172_15_gram88_left : Option (Grid 12) := box13172_15_gram88_leftRows.map Grid.ofRows
theorem box13172_15_gram88_left_eq : splitChild? row13172Orientation.signs box13172_15_gram88_run32 0 0 3 10 (-104489266211657) false = box13172_15_gram88_left := by decide +kernel

def box13172_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram88_run32 0 0 3 10 (-104489266211657) true).map Grid.toRows)
def box13172_15_gram88_right : Option (Grid 12) := box13172_15_gram88_rightRows.map Grid.ofRows
theorem box13172_15_gram88_right_eq : splitChild? row13172Orientation.signs box13172_15_gram88_run32 0 0 3 10 (-104489266211657) true = box13172_15_gram88_right := by decide +kernel

def box13172_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram86_right.bind (run row13172Orientation.signs 9 0xa8b3b3a8a8b3b3a7a873b7408740b0a4a031))).map Grid.toRows)
def box13172_15_gram108_run0 : Option (Grid 12) := box13172_15_gram108_run0Rows.map Grid.ofRows
theorem box13172_15_gram108_run0_eq : (box13172_15_gram86_right.bind (run row13172Orientation.signs 9 0xa8b3b3a8a8b3b3a7a873b7408740b0a4a031)) = box13172_15_gram108_run0 := by decide +kernel

theorem box13172_15_gram108_run : box13172_15_gram86_right.bind (run row13172Orientation.signs 9 0xa8b3b3a8a8b3b3a7a873b7408740b0a4a031) = box13172_15_gram108_run0 :=
  box13172_15_gram108_run0_eq

def box13172_15_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram108_run0 0 0 3 4 (98426773834186) false).map Grid.toRows)
def box13172_15_gram108_left : Option (Grid 12) := box13172_15_gram108_leftRows.map Grid.ofRows
theorem box13172_15_gram108_left_eq : splitChild? row13172Orientation.signs box13172_15_gram108_run0 0 0 3 4 (98426773834186) false = box13172_15_gram108_left := by decide +kernel

def box13172_15_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram108_run0 0 0 3 4 (98426773834186) true).map Grid.toRows)
def box13172_15_gram108_right : Option (Grid 12) := box13172_15_gram108_rightRows.map Grid.ofRows
theorem box13172_15_gram108_right_eq : splitChild? row13172Orientation.signs box13172_15_gram108_run0 0 0 3 4 (98426773834186) true = box13172_15_gram108_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
