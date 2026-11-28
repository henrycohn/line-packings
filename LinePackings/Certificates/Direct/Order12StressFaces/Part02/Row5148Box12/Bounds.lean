module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5148 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5148_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5148Pattern row5148Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box5148_12_start : Option (Grid 12) := box5148_12_startRows.map Grid.ofRows
theorem box5148_12_start_eq : (some (angleStart row5148Pattern row5148Cuts (208221114021707, 208590549928640))) = box5148_12_start := by decide +kernel

def box5148_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_start.bind (run row5148Orientation.signs 8 0x213032614031213032104381326121303210a483a18332612130))).map Grid.toRows)
def box5148_12_gram0_run0 : Option (Grid 12) := box5148_12_gram0_run0Rows.map Grid.ofRows
theorem box5148_12_gram0_run0_eq : (box5148_12_start.bind (run row5148Orientation.signs 8 0x213032614031213032104381326121303210a483a18332612130)) = box5148_12_gram0_run0 := by decide +kernel

def box5148_12_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram0_run0.bind (run row5148Orientation.signs 5 0x21303261403121303210))).map Grid.toRows)
def box5148_12_gram0_run8 : Option (Grid 12) := box5148_12_gram0_run8Rows.map Grid.ofRows
theorem box5148_12_gram0_run8_eq : (box5148_12_gram0_run0.bind (run row5148Orientation.signs 5 0x21303261403121303210)) = box5148_12_gram0_run8 := by decide +kernel

theorem box5148_12_gram0_run : box5148_12_start.bind (run row5148Orientation.signs 13 0x213032614031213032104381326121303210a483a18332612130) = box5148_12_gram0_run8 :=
  run_from_eq row5148Orientation.signs 8 5 0x213032614031213032104381326121303210a483a18332612130 box5148_12_gram0_run0_eq (box5148_12_gram0_run8_eq)

def box5148_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram0_run8 0 0 2 10 (117589355706549) false).map Grid.toRows)
def box5148_12_gram0_left : Option (Grid 12) := box5148_12_gram0_leftRows.map Grid.ofRows
theorem box5148_12_gram0_left_eq : splitChild? row5148Orientation.signs box5148_12_gram0_run8 0 0 2 10 (117589355706549) false = box5148_12_gram0_left := by decide +kernel

def box5148_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram0_run8 0 0 2 10 (117589355706549) true).map Grid.toRows)
def box5148_12_gram0_right : Option (Grid 12) := box5148_12_gram0_rightRows.map Grid.ofRows
theorem box5148_12_gram0_right_eq : splitChild? row5148Orientation.signs box5148_12_gram0_run8 0 0 2 10 (117589355706549) true = box5148_12_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
