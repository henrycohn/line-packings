module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22839 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22839_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22839Pattern row22839Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box22839_10_start : Option (Grid 12) := box22839_10_startRows.map Grid.ofRows
theorem box22839_10_start_eq : (some (angleStart row22839Pattern row22839Cuts (207482242207841, 207851678114774))) = box22839_10_start := by decide +kernel

def box22839_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_start.bind (run row22839Orientation.signs 14 0x80515031502121303210b3a921538571537173518531649021303210))).map Grid.toRows)
def box22839_10_gram0_run0 : Option (Grid 12) := box22839_10_gram0_run0Rows.map Grid.ofRows
theorem box22839_10_gram0_run0_eq : (box22839_10_start.bind (run row22839Orientation.signs 14 0x80515031502121303210b3a921538571537173518531649021303210)) = box22839_10_gram0_run0 := by decide +kernel

theorem box22839_10_gram0_run : box22839_10_start.bind (run row22839Orientation.signs 14 0x80515031502121303210b3a921538571537173518531649021303210) = box22839_10_gram0_run0 :=
  box22839_10_gram0_run0_eq

def box22839_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram0_run0 0 0 4 5 (117061413710058) false).map Grid.toRows)
def box22839_10_gram0_left : Option (Grid 12) := box22839_10_gram0_leftRows.map Grid.ofRows
theorem box22839_10_gram0_left_eq : splitChild? row22839Orientation.signs box22839_10_gram0_run0 0 0 4 5 (117061413710058) false = box22839_10_gram0_left := by decide +kernel

def box22839_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram0_run0 0 0 4 5 (117061413710058) true).map Grid.toRows)
def box22839_10_gram0_right : Option (Grid 12) := box22839_10_gram0_rightRows.map Grid.ofRows
theorem box22839_10_gram0_right_eq : splitChild? row22839Orientation.signs box22839_10_gram0_run0 0 0 4 5 (117061413710058) true = box22839_10_gram0_right := by decide +kernel

def box22839_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram0_right.bind (run row22839Orientation.signs 26 0x54874390843040515487753284302130321021534051213032105487215375328430213032102153439021303210215321303210))).map Grid.toRows)
def box22839_10_gram42_run0 : Option (Grid 12) := box22839_10_gram42_run0Rows.map Grid.ofRows
theorem box22839_10_gram42_run0_eq : (box22839_10_gram0_right.bind (run row22839Orientation.signs 26 0x54874390843040515487753284302130321021534051213032105487215375328430213032102153439021303210215321303210)) = box22839_10_gram42_run0 := by decide +kernel

theorem box22839_10_gram42_run : box22839_10_gram0_right.bind (run row22839Orientation.signs 26 0x54874390843040515487753284302130321021534051213032105487215375328430213032102153439021303210215321303210) = box22839_10_gram42_run0 :=
  box22839_10_gram42_run0_eq

def box22839_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram42_run0 0 0 4 5 (160520629495033) false).map Grid.toRows)
def box22839_10_gram42_left : Option (Grid 12) := box22839_10_gram42_leftRows.map Grid.ofRows
theorem box22839_10_gram42_left_eq : splitChild? row22839Orientation.signs box22839_10_gram42_run0 0 0 4 5 (160520629495033) false = box22839_10_gram42_left := by decide +kernel

def box22839_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram42_run0 0 0 4 5 (160520629495033) true).map Grid.toRows)
def box22839_10_gram42_right : Option (Grid 12) := box22839_10_gram42_rightRows.map Grid.ofRows
theorem box22839_10_gram42_right_eq : splitChild? row22839Orientation.signs box22839_10_gram42_run0 0 0 4 5 (160520629495033) true = box22839_10_gram42_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
