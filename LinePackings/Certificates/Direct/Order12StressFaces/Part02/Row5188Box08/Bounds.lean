module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5188 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5188_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5188Pattern row5188Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box5188_8_start : Option (Grid 12) := box5188_8_startRows.map Grid.ofRows
theorem box5188_8_start_eq : (some (angleStart row5188Pattern row5188Cuts (206743370393976, 207112806300908))) = box5188_8_start := by decide +kernel

def box5188_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_start.bind (run row5188Orientation.signs 8 0x32614031213032103261213032107143437132612130321075a4714365b2326121303210))).map Grid.toRows)
def box5188_8_gram0_run0 : Option (Grid 12) := box5188_8_gram0_run0Rows.map Grid.ofRows
theorem box5188_8_gram0_run0_eq : (box5188_8_start.bind (run row5188Orientation.signs 8 0x32614031213032103261213032107143437132612130321075a4714365b2326121303210)) = box5188_8_gram0_run0 := by decide +kernel

def box5188_8_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram0_run0.bind (run row5188Orientation.signs 8 0x3261403121303210326121303210714343713261))).map Grid.toRows)
def box5188_8_gram0_run8 : Option (Grid 12) := box5188_8_gram0_run8Rows.map Grid.ofRows
theorem box5188_8_gram0_run8_eq : (box5188_8_gram0_run0.bind (run row5188Orientation.signs 8 0x3261403121303210326121303210714343713261)) = box5188_8_gram0_run8 := by decide +kernel

def box5188_8_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram0_run8.bind (run row5188Orientation.signs 2 0x32614031))).map Grid.toRows)
def box5188_8_gram0_run16 : Option (Grid 12) := box5188_8_gram0_run16Rows.map Grid.ofRows
theorem box5188_8_gram0_run16_eq : (box5188_8_gram0_run8.bind (run row5188Orientation.signs 2 0x32614031)) = box5188_8_gram0_run16 := by decide +kernel

theorem box5188_8_gram0_run : box5188_8_start.bind (run row5188Orientation.signs 18 0x32614031213032103261213032107143437132612130321075a4714365b2326121303210) = box5188_8_gram0_run16 :=
  run_from_eq row5188Orientation.signs 8 10 0x32614031213032103261213032107143437132612130321075a4714365b2326121303210 box5188_8_gram0_run0_eq (run_from_eq row5188Orientation.signs 8 2 0x3261403121303210326121303210714343713261 box5188_8_gram0_run8_eq (box5188_8_gram0_run16_eq))

def box5188_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram0_run16 0 0 2 9 (114671920349500) false).map Grid.toRows)
def box5188_8_gram0_left : Option (Grid 12) := box5188_8_gram0_leftRows.map Grid.ofRows
theorem box5188_8_gram0_left_eq : splitChild? row5188Orientation.signs box5188_8_gram0_run16 0 0 2 9 (114671920349500) false = box5188_8_gram0_left := by decide +kernel

def box5188_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram0_run16 0 0 2 9 (114671920349500) true).map Grid.toRows)
def box5188_8_gram0_right : Option (Grid 12) := box5188_8_gram0_rightRows.map Grid.ofRows
theorem box5188_8_gram0_right_eq : splitChild? row5188Orientation.signs box5188_8_gram0_run16 0 0 2 9 (114671920349500) true = box5188_8_gram0_right := by decide +kernel

def box5188_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram0_left.bind (run row5188Orientation.signs 8 0x21303210213060323261723021303210326121303210))).map Grid.toRows)
def box5188_8_gram1_run0 : Option (Grid 12) := box5188_8_gram1_run0Rows.map Grid.ofRows
theorem box5188_8_gram1_run0_eq : (box5188_8_gram0_left.bind (run row5188Orientation.signs 8 0x21303210213060323261723021303210326121303210)) = box5188_8_gram1_run0 := by decide +kernel

def box5188_8_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram1_run0.bind (run row5188Orientation.signs 3 0x213032102130))).map Grid.toRows)
def box5188_8_gram1_run8 : Option (Grid 12) := box5188_8_gram1_run8Rows.map Grid.ofRows
theorem box5188_8_gram1_run8_eq : (box5188_8_gram1_run0.bind (run row5188Orientation.signs 3 0x213032102130)) = box5188_8_gram1_run8 := by decide +kernel

theorem box5188_8_gram1_run : box5188_8_gram0_left.bind (run row5188Orientation.signs 11 0x21303210213060323261723021303210326121303210) = box5188_8_gram1_run8 :=
  run_from_eq row5188Orientation.signs 8 3 0x21303210213060323261723021303210326121303210 box5188_8_gram1_run0_eq (box5188_8_gram1_run8_eq)

def box5188_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram1_run8 0 0 3 9 (-110174302327871) false).map Grid.toRows)
def box5188_8_gram1_left : Option (Grid 12) := box5188_8_gram1_leftRows.map Grid.ofRows
theorem box5188_8_gram1_left_eq : splitChild? row5188Orientation.signs box5188_8_gram1_run8 0 0 3 9 (-110174302327871) false = box5188_8_gram1_left := by decide +kernel

def box5188_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram1_run8 0 0 3 9 (-110174302327871) true).map Grid.toRows)
def box5188_8_gram1_right : Option (Grid 12) := box5188_8_gram1_rightRows.map Grid.ofRows
theorem box5188_8_gram1_right_eq : splitChild? row5188Orientation.signs box5188_8_gram1_run8 0 0 3 9 (-110174302327871) true = box5188_8_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
