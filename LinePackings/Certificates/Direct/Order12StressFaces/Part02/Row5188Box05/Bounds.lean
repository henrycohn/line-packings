module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5188 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5188_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5188Pattern row5188Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box5188_5_start : Option (Grid 12) := box5188_5_startRows.map Grid.ofRows
theorem box5188_5_start_eq : (some (angleStart row5188Pattern row5188Cuts (205635062673177, 206004498580110))) = box5188_5_start := by decide +kernel

def box5188_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_5_start.bind (run row5188Orientation.signs 8 0x2130321043713261213032107143326140312130321075a465b24371326121303210))).map Grid.toRows)
def box5188_5_gram0_run0 : Option (Grid 12) := box5188_5_gram0_run0Rows.map Grid.ofRows
theorem box5188_5_gram0_run0_eq : (box5188_5_start.bind (run row5188Orientation.signs 8 0x2130321043713261213032107143326140312130321075a465b24371326121303210)) = box5188_5_gram0_run0 := by decide +kernel

def box5188_5_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_5_gram0_run0.bind (run row5188Orientation.signs 8 0x213032104371326121303210714332614031))).map Grid.toRows)
def box5188_5_gram0_run8 : Option (Grid 12) := box5188_5_gram0_run8Rows.map Grid.ofRows
theorem box5188_5_gram0_run8_eq : (box5188_5_gram0_run0.bind (run row5188Orientation.signs 8 0x213032104371326121303210714332614031)) = box5188_5_gram0_run8 := by decide +kernel

def box5188_5_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_5_gram0_run8.bind (run row5188Orientation.signs 1 0x2130))).map Grid.toRows)
def box5188_5_gram0_run16 : Option (Grid 12) := box5188_5_gram0_run16Rows.map Grid.ofRows
theorem box5188_5_gram0_run16_eq : (box5188_5_gram0_run8.bind (run row5188Orientation.signs 1 0x2130)) = box5188_5_gram0_run16 := by decide +kernel

theorem box5188_5_gram0_run : box5188_5_start.bind (run row5188Orientation.signs 17 0x2130321043713261213032107143326140312130321075a465b24371326121303210) = box5188_5_gram0_run16 :=
  run_from_eq row5188Orientation.signs 8 9 0x2130321043713261213032107143326140312130321075a465b24371326121303210 box5188_5_gram0_run0_eq (run_from_eq row5188Orientation.signs 8 1 0x213032104371326121303210714332614031 box5188_5_gram0_run8_eq (box5188_5_gram0_run16_eq))

def box5188_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_5_gram0_run16 0 0 2 9 (112494026408898) false).map Grid.toRows)
def box5188_5_gram0_left : Option (Grid 12) := box5188_5_gram0_leftRows.map Grid.ofRows
theorem box5188_5_gram0_left_eq : splitChild? row5188Orientation.signs box5188_5_gram0_run16 0 0 2 9 (112494026408898) false = box5188_5_gram0_left := by decide +kernel

def box5188_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_5_gram0_run16 0 0 2 9 (112494026408898) true).map Grid.toRows)
def box5188_5_gram0_right : Option (Grid 12) := box5188_5_gram0_rightRows.map Grid.ofRows
theorem box5188_5_gram0_right_eq : splitChild? row5188Orientation.signs box5188_5_gram0_run16 0 0 2 9 (112494026408898) true = box5188_5_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
