module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18909 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box18909_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18909Pattern row18909Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box18909_8_start : Option (Grid 12) := box18909_8_startRows.map Grid.ofRows
theorem box18909_8_start_eq : (some (angleStart row18909Pattern row18909Cuts (206743370393976, 207112806300908))) = box18909_8_start := by decide +kernel

def box18909_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_start.bind (run row18909Orientation.signs 27 0x215321303210215321303210215321303210215321303210215321303210215321303210215321303210215395314380814021303210))).map Grid.toRows)
def box18909_8_gram0_run0 : Option (Grid 12) := box18909_8_gram0_run0Rows.map Grid.ofRows
theorem box18909_8_gram0_run0_eq : (box18909_8_start.bind (run row18909Orientation.signs 27 0x215321303210215321303210215321303210215321303210215321303210215321303210215321303210215395314380814021303210)) = box18909_8_gram0_run0 := by decide +kernel

theorem box18909_8_gram0_run : box18909_8_start.bind (run row18909Orientation.signs 27 0x215321303210215321303210215321303210215321303210215321303210215321303210215321303210215395314380814021303210) = box18909_8_gram0_run0 :=
  box18909_8_gram0_run0_eq

def box18909_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram0_run0 0 0 5 9 (61134146884544) false).map Grid.toRows)
def box18909_8_gram0_left : Option (Grid 12) := box18909_8_gram0_leftRows.map Grid.ofRows
theorem box18909_8_gram0_left_eq : splitChild? row18909Orientation.signs box18909_8_gram0_run0 0 0 5 9 (61134146884544) false = box18909_8_gram0_left := by decide +kernel

def box18909_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram0_run0 0 0 5 9 (61134146884544) true).map Grid.toRows)
def box18909_8_gram0_right : Option (Grid 12) := box18909_8_gram0_rightRows.map Grid.ofRows
theorem box18909_8_gram0_right_eq : splitChild? row18909Orientation.signs box18909_8_gram0_run0 0 0 5 9 (61134146884544) true = box18909_8_gram0_right := by decide +kernel

def box18909_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram0_left.bind (run row18909Orientation.signs 5 0x72536052935150218230))).map Grid.toRows)
def box18909_8_gram1_run0 : Option (Grid 12) := box18909_8_gram1_run0Rows.map Grid.ofRows
theorem box18909_8_gram1_run0_eq : (box18909_8_gram0_left.bind (run row18909Orientation.signs 5 0x72536052935150218230)) = box18909_8_gram1_run0 := by decide +kernel

theorem box18909_8_gram1_run : box18909_8_gram0_left.bind (run row18909Orientation.signs 5 0x72536052935150218230) = box18909_8_gram1_run0 :=
  box18909_8_gram1_run0_eq

def box18909_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram1_run0 0 0 3 9 (-99499557628384) false).map Grid.toRows)
def box18909_8_gram1_left : Option (Grid 12) := box18909_8_gram1_leftRows.map Grid.ofRows
theorem box18909_8_gram1_left_eq : splitChild? row18909Orientation.signs box18909_8_gram1_run0 0 0 3 9 (-99499557628384) false = box18909_8_gram1_left := by decide +kernel

def box18909_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram1_run0 0 0 3 9 (-99499557628384) true).map Grid.toRows)
def box18909_8_gram1_right : Option (Grid 12) := box18909_8_gram1_rightRows.map Grid.ofRows
theorem box18909_8_gram1_right_eq : splitChild? row18909Orientation.signs box18909_8_gram1_run0 0 0 3 9 (-99499557628384) true = box18909_8_gram1_right := by decide +kernel

theorem box18909_8_gram19_run : box18909_8_gram1_right.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram1_right :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram1_right

def box18909_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram1_right 0 0 5 9 (-4224970669732) false).map Grid.toRows)
def box18909_8_gram19_left : Option (Grid 12) := box18909_8_gram19_leftRows.map Grid.ofRows
theorem box18909_8_gram19_left_eq : splitChild? row18909Orientation.signs box18909_8_gram1_right 0 0 5 9 (-4224970669732) false = box18909_8_gram19_left := by decide +kernel

def box18909_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram1_right 0 0 5 9 (-4224970669732) true).map Grid.toRows)
def box18909_8_gram19_right : Option (Grid 12) := box18909_8_gram19_rightRows.map Grid.ofRows
theorem box18909_8_gram19_right_eq : splitChild? row18909Orientation.signs box18909_8_gram1_right 0 0 5 9 (-4224970669732) true = box18909_8_gram19_right := by decide +kernel

def box18909_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram19_left.bind (run row18909Orientation.signs 2 0x90629253))).map Grid.toRows)
def box18909_8_gram20_run0 : Option (Grid 12) := box18909_8_gram20_run0Rows.map Grid.ofRows
theorem box18909_8_gram20_run0_eq : (box18909_8_gram19_left.bind (run row18909Orientation.signs 2 0x90629253)) = box18909_8_gram20_run0 := by decide +kernel

theorem box18909_8_gram20_run : box18909_8_gram19_left.bind (run row18909Orientation.signs 2 0x90629253) = box18909_8_gram20_run0 :=
  box18909_8_gram20_run0_eq

def box18909_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram20_run0 0 0 1 9 (66114669779695) false).map Grid.toRows)
def box18909_8_gram20_left : Option (Grid 12) := box18909_8_gram20_leftRows.map Grid.ofRows
theorem box18909_8_gram20_left_eq : splitChild? row18909Orientation.signs box18909_8_gram20_run0 0 0 1 9 (66114669779695) false = box18909_8_gram20_left := by decide +kernel

def box18909_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram20_run0 0 0 1 9 (66114669779695) true).map Grid.toRows)
def box18909_8_gram20_right : Option (Grid 12) := box18909_8_gram20_rightRows.map Grid.ofRows
theorem box18909_8_gram20_right_eq : splitChild? row18909Orientation.signs box18909_8_gram20_run0 0 0 1 9 (66114669779695) true = box18909_8_gram20_right := by decide +kernel

def box18909_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram20_left.bind (run row18909Orientation.signs 5 0x72539375539193756194))).map Grid.toRows)
def box18909_8_gram21_run0 : Option (Grid 12) := box18909_8_gram21_run0Rows.map Grid.ofRows
theorem box18909_8_gram21_run0_eq : (box18909_8_gram20_left.bind (run row18909Orientation.signs 5 0x72539375539193756194)) = box18909_8_gram21_run0 := by decide +kernel

theorem box18909_8_gram21_run : box18909_8_gram20_left.bind (run row18909Orientation.signs 5 0x72539375539193756194) = box18909_8_gram21_run0 :=
  box18909_8_gram21_run0_eq

def box18909_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram21_run0 0 0 3 9 (-64150463823959) false).map Grid.toRows)
def box18909_8_gram21_left : Option (Grid 12) := box18909_8_gram21_leftRows.map Grid.ofRows
theorem box18909_8_gram21_left_eq : splitChild? row18909Orientation.signs box18909_8_gram21_run0 0 0 3 9 (-64150463823959) false = box18909_8_gram21_left := by decide +kernel

def box18909_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram21_run0 0 0 3 9 (-64150463823959) true).map Grid.toRows)
def box18909_8_gram21_right : Option (Grid 12) := box18909_8_gram21_rightRows.map Grid.ofRows
theorem box18909_8_gram21_right_eq : splitChild? row18909Orientation.signs box18909_8_gram21_run0 0 0 3 9 (-64150463823959) true = box18909_8_gram21_right := by decide +kernel

theorem box18909_8_gram45_run : box18909_8_gram19_right.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram19_right :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram19_right

def box18909_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram19_right 0 0 1 9 (82883089690781) false).map Grid.toRows)
def box18909_8_gram45_left : Option (Grid 12) := box18909_8_gram45_leftRows.map Grid.ofRows
theorem box18909_8_gram45_left_eq : splitChild? row18909Orientation.signs box18909_8_gram19_right 0 0 1 9 (82883089690781) false = box18909_8_gram45_left := by decide +kernel

def box18909_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram19_right 0 0 1 9 (82883089690781) true).map Grid.toRows)
def box18909_8_gram45_right : Option (Grid 12) := box18909_8_gram45_rightRows.map Grid.ofRows
theorem box18909_8_gram45_right_eq : splitChild? row18909Orientation.signs box18909_8_gram19_right 0 0 1 9 (82883089690781) true = box18909_8_gram45_right := by decide +kernel

def box18909_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram45_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
def box18909_8_gram46_run0 : Option (Grid 12) := box18909_8_gram46_run0Rows.map Grid.ofRows
theorem box18909_8_gram46_run0_eq : (box18909_8_gram45_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_8_gram46_run0 := by decide +kernel

theorem box18909_8_gram46_run : box18909_8_gram45_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_8_gram46_run0 :=
  box18909_8_gram46_run0_eq

def box18909_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram46_run0 0 0 3 9 (-60865296013238) false).map Grid.toRows)
def box18909_8_gram46_left : Option (Grid 12) := box18909_8_gram46_leftRows.map Grid.ofRows
theorem box18909_8_gram46_left_eq : splitChild? row18909Orientation.signs box18909_8_gram46_run0 0 0 3 9 (-60865296013238) false = box18909_8_gram46_left := by decide +kernel

def box18909_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram46_run0 0 0 3 9 (-60865296013238) true).map Grid.toRows)
def box18909_8_gram46_right : Option (Grid 12) := box18909_8_gram46_rightRows.map Grid.ofRows
theorem box18909_8_gram46_right_eq : splitChild? row18909Orientation.signs box18909_8_gram46_run0 0 0 3 9 (-60865296013238) true = box18909_8_gram46_right := by decide +kernel

def box18909_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram46_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
def box18909_8_gram47_run0 : Option (Grid 12) := box18909_8_gram47_run0Rows.map Grid.ofRows
theorem box18909_8_gram47_run0_eq : (box18909_8_gram46_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_8_gram47_run0 := by decide +kernel

theorem box18909_8_gram47_run : box18909_8_gram46_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_8_gram47_run0 :=
  box18909_8_gram47_run0_eq

def box18909_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram47_run0 0 0 5 9 (28454588107406) false).map Grid.toRows)
def box18909_8_gram47_left : Option (Grid 12) := box18909_8_gram47_leftRows.map Grid.ofRows
theorem box18909_8_gram47_left_eq : splitChild? row18909Orientation.signs box18909_8_gram47_run0 0 0 5 9 (28454588107406) false = box18909_8_gram47_left := by decide +kernel

def box18909_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram47_run0 0 0 5 9 (28454588107406) true).map Grid.toRows)
def box18909_8_gram47_right : Option (Grid 12) := box18909_8_gram47_rightRows.map Grid.ofRows
theorem box18909_8_gram47_right_eq : splitChild? row18909Orientation.signs box18909_8_gram47_run0 0 0 5 9 (28454588107406) true = box18909_8_gram47_right := by decide +kernel

def box18909_8_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram0_right.bind (run row18909Orientation.signs 21 0x321021534210321082302130321021532130321021536052502121303210215321303210215321303210))).map Grid.toRows)
def box18909_8_gram120_run0 : Option (Grid 12) := box18909_8_gram120_run0Rows.map Grid.ofRows
theorem box18909_8_gram120_run0_eq : (box18909_8_gram0_right.bind (run row18909Orientation.signs 21 0x321021534210321082302130321021532130321021536052502121303210215321303210215321303210)) = box18909_8_gram120_run0 := by decide +kernel

theorem box18909_8_gram120_run : box18909_8_gram0_right.bind (run row18909Orientation.signs 21 0x321021534210321082302130321021532130321021536052502121303210215321303210215321303210) = box18909_8_gram120_run0 :=
  box18909_8_gram120_run0_eq

def box18909_8_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram120_run0 0 0 3 9 (-114671920349500) false).map Grid.toRows)
def box18909_8_gram120_left : Option (Grid 12) := box18909_8_gram120_leftRows.map Grid.ofRows
theorem box18909_8_gram120_left_eq : splitChild? row18909Orientation.signs box18909_8_gram120_run0 0 0 3 9 (-114671920349500) false = box18909_8_gram120_left := by decide +kernel

def box18909_8_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram120_run0 0 0 3 9 (-114671920349500) true).map Grid.toRows)
def box18909_8_gram120_right : Option (Grid 12) := box18909_8_gram120_rightRows.map Grid.ofRows
theorem box18909_8_gram120_right_eq : splitChild? row18909Orientation.signs box18909_8_gram120_run0 0 0 3 9 (-114671920349500) true = box18909_8_gram120_right := by decide +kernel

theorem box18909_8_gram152_run : box18909_8_gram120_right.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram120_right :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram120_right

def box18909_8_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram120_right 0 0 5 9 (130363674084067) false).map Grid.toRows)
def box18909_8_gram152_left : Option (Grid 12) := box18909_8_gram152_leftRows.map Grid.ofRows
theorem box18909_8_gram152_left_eq : splitChild? row18909Orientation.signs box18909_8_gram120_right 0 0 5 9 (130363674084067) false = box18909_8_gram152_left := by decide +kernel

def box18909_8_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram120_right 0 0 5 9 (130363674084067) true).map Grid.toRows)
def box18909_8_gram152_right : Option (Grid 12) := box18909_8_gram152_rightRows.map Grid.ofRows
theorem box18909_8_gram152_right_eq : splitChild? row18909Orientation.signs box18909_8_gram120_right 0 0 5 9 (130363674084067) true = box18909_8_gram152_right := by decide +kernel

theorem box18909_8_gram153_run : box18909_8_gram152_left.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram152_left :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram152_left

def box18909_8_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram152_left 0 0 1 9 (82883089690781) false).map Grid.toRows)
def box18909_8_gram153_left : Option (Grid 12) := box18909_8_gram153_leftRows.map Grid.ofRows
theorem box18909_8_gram153_left_eq : splitChild? row18909Orientation.signs box18909_8_gram152_left 0 0 1 9 (82883089690781) false = box18909_8_gram153_left := by decide +kernel

def box18909_8_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram152_left 0 0 1 9 (82883089690781) true).map Grid.toRows)
def box18909_8_gram153_right : Option (Grid 12) := box18909_8_gram153_rightRows.map Grid.ofRows
theorem box18909_8_gram153_right_eq : splitChild? row18909Orientation.signs box18909_8_gram152_left 0 0 1 9 (82883089690781) true = box18909_8_gram153_right := by decide +kernel

def box18909_8_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram153_left.bind (run row18909Orientation.signs 1 0x6194))).map Grid.toRows)
def box18909_8_gram154_run0 : Option (Grid 12) := box18909_8_gram154_run0Rows.map Grid.ofRows
theorem box18909_8_gram154_run0_eq : (box18909_8_gram153_left.bind (run row18909Orientation.signs 1 0x6194)) = box18909_8_gram154_run0 := by decide +kernel

theorem box18909_8_gram154_run : box18909_8_gram153_left.bind (run row18909Orientation.signs 1 0x6194) = box18909_8_gram154_run0 :=
  box18909_8_gram154_run0_eq

def box18909_8_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram154_run0 0 0 3 9 (-68451477373796) false).map Grid.toRows)
def box18909_8_gram154_left : Option (Grid 12) := box18909_8_gram154_leftRows.map Grid.ofRows
theorem box18909_8_gram154_left_eq : splitChild? row18909Orientation.signs box18909_8_gram154_run0 0 0 3 9 (-68451477373796) false = box18909_8_gram154_left := by decide +kernel

def box18909_8_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram154_run0 0 0 3 9 (-68451477373796) true).map Grid.toRows)
def box18909_8_gram154_right : Option (Grid 12) := box18909_8_gram154_rightRows.map Grid.ofRows
theorem box18909_8_gram154_right_eq : splitChild? row18909Orientation.signs box18909_8_gram154_run0 0 0 3 9 (-68451477373796) true = box18909_8_gram154_right := by decide +kernel

def box18909_8_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram154_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
def box18909_8_gram155_run0 : Option (Grid 12) := box18909_8_gram155_run0Rows.map Grid.ofRows
theorem box18909_8_gram155_run0_eq : (box18909_8_gram154_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_8_gram155_run0 := by decide +kernel

theorem box18909_8_gram155_run : box18909_8_gram154_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_8_gram155_run0 :=
  box18909_8_gram155_run0_eq

def box18909_8_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram155_run0 0 0 5 9 (95748910484305) false).map Grid.toRows)
def box18909_8_gram155_left : Option (Grid 12) := box18909_8_gram155_leftRows.map Grid.ofRows
theorem box18909_8_gram155_left_eq : splitChild? row18909Orientation.signs box18909_8_gram155_run0 0 0 5 9 (95748910484305) false = box18909_8_gram155_left := by decide +kernel

def box18909_8_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram155_run0 0 0 5 9 (95748910484305) true).map Grid.toRows)
def box18909_8_gram155_right : Option (Grid 12) := box18909_8_gram155_rightRows.map Grid.ofRows
theorem box18909_8_gram155_right_eq : splitChild? row18909Orientation.signs box18909_8_gram155_run0 0 0 5 9 (95748910484305) true = box18909_8_gram155_right := by decide +kernel

def box18909_8_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram153_right.bind (run row18909Orientation.signs 6 0x91747491917474919174a971))).map Grid.toRows)
def box18909_8_gram195_run0 : Option (Grid 12) := box18909_8_gram195_run0Rows.map Grid.ofRows
theorem box18909_8_gram195_run0_eq : (box18909_8_gram153_right.bind (run row18909Orientation.signs 6 0x91747491917474919174a971)) = box18909_8_gram195_run0 := by decide +kernel

theorem box18909_8_gram195_run : box18909_8_gram153_right.bind (run row18909Orientation.signs 6 0x91747491917474919174a971) = box18909_8_gram195_run0 :=
  box18909_8_gram195_run0_eq

def box18909_8_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram195_run0 0 0 3 9 (-68451477373796) false).map Grid.toRows)
def box18909_8_gram195_left : Option (Grid 12) := box18909_8_gram195_leftRows.map Grid.ofRows
theorem box18909_8_gram195_left_eq : splitChild? row18909Orientation.signs box18909_8_gram195_run0 0 0 3 9 (-68451477373796) false = box18909_8_gram195_left := by decide +kernel

def box18909_8_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram195_run0 0 0 3 9 (-68451477373796) true).map Grid.toRows)
def box18909_8_gram195_right : Option (Grid 12) := box18909_8_gram195_rightRows.map Grid.ofRows
theorem box18909_8_gram195_right_eq : splitChild? row18909Orientation.signs box18909_8_gram195_run0 0 0 3 9 (-68451477373796) true = box18909_8_gram195_right := by decide +kernel

theorem box18909_8_gram250_run : box18909_8_gram152_right.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram152_right :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram152_right

def box18909_8_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram152_right 0 0 1 9 (82883089690781) false).map Grid.toRows)
def box18909_8_gram250_left : Option (Grid 12) := box18909_8_gram250_leftRows.map Grid.ofRows
theorem box18909_8_gram250_left_eq : splitChild? row18909Orientation.signs box18909_8_gram152_right 0 0 1 9 (82883089690781) false = box18909_8_gram250_left := by decide +kernel

def box18909_8_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram152_right 0 0 1 9 (82883089690781) true).map Grid.toRows)
def box18909_8_gram250_right : Option (Grid 12) := box18909_8_gram250_rightRows.map Grid.ofRows
theorem box18909_8_gram250_right_eq : splitChild? row18909Orientation.signs box18909_8_gram152_right 0 0 1 9 (82883089690781) true = box18909_8_gram250_right := by decide +kernel

def box18909_8_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram250_right.bind (run row18909Orientation.signs 9 0x917474919174749191747491917474919174))).map Grid.toRows)
def box18909_8_gram258_run0 : Option (Grid 12) := box18909_8_gram258_run0Rows.map Grid.ofRows
theorem box18909_8_gram258_run0_eq : (box18909_8_gram250_right.bind (run row18909Orientation.signs 9 0x917474919174749191747491917474919174)) = box18909_8_gram258_run0 := by decide +kernel

theorem box18909_8_gram258_run : box18909_8_gram250_right.bind (run row18909Orientation.signs 9 0x917474919174749191747491917474919174) = box18909_8_gram258_run0 :=
  box18909_8_gram258_run0_eq

def box18909_8_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram258_run0 0 0 3 9 (-68451477373796) false).map Grid.toRows)
def box18909_8_gram258_left : Option (Grid 12) := box18909_8_gram258_leftRows.map Grid.ofRows
theorem box18909_8_gram258_left_eq : splitChild? row18909Orientation.signs box18909_8_gram258_run0 0 0 3 9 (-68451477373796) false = box18909_8_gram258_left := by decide +kernel

def box18909_8_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram258_run0 0 0 3 9 (-68451477373796) true).map Grid.toRows)
def box18909_8_gram258_right : Option (Grid 12) := box18909_8_gram258_rightRows.map Grid.ofRows
theorem box18909_8_gram258_right_eq : splitChild? row18909Orientation.signs box18909_8_gram258_run0 0 0 3 9 (-68451477373796) true = box18909_8_gram258_right := by decide +kernel

def box18909_8_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram258_right.bind (run row18909Orientation.signs 1 0x9532))).map Grid.toRows)
def box18909_8_gram270_run0 : Option (Grid 12) := box18909_8_gram270_run0Rows.map Grid.ofRows
theorem box18909_8_gram270_run0_eq : (box18909_8_gram258_right.bind (run row18909Orientation.signs 1 0x9532)) = box18909_8_gram270_run0 := by decide +kernel

theorem box18909_8_gram270_run : box18909_8_gram258_right.bind (run row18909Orientation.signs 1 0x9532) = box18909_8_gram270_run0 :=
  box18909_8_gram270_run0_eq

def box18909_8_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram270_run0 0 0 5 9 (162239660636049) false).map Grid.toRows)
def box18909_8_gram270_left : Option (Grid 12) := box18909_8_gram270_leftRows.map Grid.ofRows
theorem box18909_8_gram270_left_eq : splitChild? row18909Orientation.signs box18909_8_gram270_run0 0 0 5 9 (162239660636049) false = box18909_8_gram270_left := by decide +kernel

def box18909_8_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram270_run0 0 0 5 9 (162239660636049) true).map Grid.toRows)
def box18909_8_gram270_right : Option (Grid 12) := box18909_8_gram270_rightRows.map Grid.ofRows
theorem box18909_8_gram270_right_eq : splitChild? row18909Orientation.signs box18909_8_gram270_run0 0 0 5 9 (162239660636049) true = box18909_8_gram270_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
