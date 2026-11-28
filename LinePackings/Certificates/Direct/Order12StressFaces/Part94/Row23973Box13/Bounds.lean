module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23973 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23973_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23973Pattern row23973Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box23973_13_start : Option (Grid 12) := box23973_13_startRows.map Grid.ofRows
theorem box23973_13_start_eq : (some (angleStart row23973Pattern row23973Cuts (208590549928640, 208959985835573))) = box23973_13_start := by decide +kernel

def box23973_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_13_start.bind (run row23973Orientation.signs 18 0x32404253405143215021324021304321324042534321213032104251b041214021303210))).map Grid.toRows)
def box23973_13_gram0_run0 : Option (Grid 12) := box23973_13_gram0_run0Rows.map Grid.ofRows
theorem box23973_13_gram0_run0_eq : (box23973_13_start.bind (run row23973Orientation.signs 18 0x32404253405143215021324021304321324042534321213032104251b041214021303210)) = box23973_13_gram0_run0 := by decide +kernel

theorem box23973_13_gram0_run : box23973_13_start.bind (run row23973Orientation.signs 18 0x32404253405143215021324021304321324042534321213032104251b041214021303210) = box23973_13_gram0_run0 :=
  box23973_13_gram0_run0_eq

def box23973_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_13_gram0_run0 0 0 0 7 (158892948745571) false).map Grid.toRows)
def box23973_13_gram0_left : Option (Grid 12) := box23973_13_gram0_leftRows.map Grid.ofRows
theorem box23973_13_gram0_left_eq : splitChild? row23973Orientation.signs box23973_13_gram0_run0 0 0 0 7 (158892948745571) false = box23973_13_gram0_left := by decide +kernel

def box23973_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_13_gram0_run0 0 0 0 7 (158892948745571) true).map Grid.toRows)
def box23973_13_gram0_right : Option (Grid 12) := box23973_13_gram0_rightRows.map Grid.ofRows
theorem box23973_13_gram0_right_eq : splitChild? row23973Orientation.signs box23973_13_gram0_run0 0 0 0 7 (158892948745571) true = box23973_13_gram0_right := by decide +kernel

theorem box23973_13_gram10_run : box23973_13_gram0_right.bind (run row23973Orientation.signs 0 0x0) = box23973_13_gram0_right :=
  run_from_zero row23973Orientation.signs 0 box23973_13_gram0_right

def box23973_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_13_gram0_right 0 0 0 7 (183926467290572) false).map Grid.toRows)
def box23973_13_gram10_left : Option (Grid 12) := box23973_13_gram10_leftRows.map Grid.ofRows
theorem box23973_13_gram10_left_eq : splitChild? row23973Orientation.signs box23973_13_gram0_right 0 0 0 7 (183926467290572) false = box23973_13_gram10_left := by decide +kernel

def box23973_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_13_gram0_right 0 0 0 7 (183926467290572) true).map Grid.toRows)
def box23973_13_gram10_right : Option (Grid 12) := box23973_13_gram10_rightRows.map Grid.ofRows
theorem box23973_13_gram10_right_eq : splitChild? row23973Orientation.signs box23973_13_gram0_right 0 0 0 7 (183926467290572) true = box23973_13_gram10_right := by decide +kernel

theorem box23973_13_gram11_run : box23973_13_gram10_left.bind (run row23973Orientation.signs 0 0x0) = box23973_13_gram10_left :=
  run_from_zero row23973Orientation.signs 0 box23973_13_gram10_left

def box23973_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_13_gram10_left 0 0 1 2 (82922926006969) false).map Grid.toRows)
def box23973_13_gram11_left : Option (Grid 12) := box23973_13_gram11_leftRows.map Grid.ofRows
theorem box23973_13_gram11_left_eq : splitChild? row23973Orientation.signs box23973_13_gram10_left 0 0 1 2 (82922926006969) false = box23973_13_gram11_left := by decide +kernel

def box23973_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_13_gram10_left 0 0 1 2 (82922926006969) true).map Grid.toRows)
def box23973_13_gram11_right : Option (Grid 12) := box23973_13_gram11_rightRows.map Grid.ofRows
theorem box23973_13_gram11_right_eq : splitChild? row23973Orientation.signs box23973_13_gram10_left 0 0 1 2 (82922926006969) true = box23973_13_gram11_right := by decide +kernel

def box23973_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_13_gram11_right.bind (run row23973Orientation.signs 10 0x4253743232404253405143215021213032404253))).map Grid.toRows)
def box23973_13_gram17_run0 : Option (Grid 12) := box23973_13_gram17_run0Rows.map Grid.ofRows
theorem box23973_13_gram17_run0_eq : (box23973_13_gram11_right.bind (run row23973Orientation.signs 10 0x4253743232404253405143215021213032404253)) = box23973_13_gram17_run0 := by decide +kernel

theorem box23973_13_gram17_run : box23973_13_gram11_right.bind (run row23973Orientation.signs 10 0x4253743232404253405143215021213032404253) = box23973_13_gram17_run0 :=
  box23973_13_gram17_run0_eq

def box23973_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_13_gram17_run0 0 0 0 7 (171409708018071) false).map Grid.toRows)
def box23973_13_gram17_left : Option (Grid 12) := box23973_13_gram17_leftRows.map Grid.ofRows
theorem box23973_13_gram17_left_eq : splitChild? row23973Orientation.signs box23973_13_gram17_run0 0 0 0 7 (171409708018071) false = box23973_13_gram17_left := by decide +kernel

def box23973_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_13_gram17_run0 0 0 0 7 (171409708018071) true).map Grid.toRows)
def box23973_13_gram17_right : Option (Grid 12) := box23973_13_gram17_rightRows.map Grid.ofRows
theorem box23973_13_gram17_right_eq : splitChild? row23973Orientation.signs box23973_13_gram17_run0 0 0 0 7 (171409708018071) true = box23973_13_gram17_right := by decide +kernel

theorem box23973_13_gram30_run : box23973_13_gram10_right.bind (run row23973Orientation.signs 0 0x0) = box23973_13_gram10_right :=
  run_from_zero row23973Orientation.signs 0 box23973_13_gram10_right

def box23973_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_13_gram10_right 0 0 1 2 (82922926006969) false).map Grid.toRows)
def box23973_13_gram30_left : Option (Grid 12) := box23973_13_gram30_leftRows.map Grid.ofRows
theorem box23973_13_gram30_left_eq : splitChild? row23973Orientation.signs box23973_13_gram10_right 0 0 1 2 (82922926006969) false = box23973_13_gram30_left := by decide +kernel

def box23973_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_13_gram10_right 0 0 1 2 (82922926006969) true).map Grid.toRows)
def box23973_13_gram30_right : Option (Grid 12) := box23973_13_gram30_rightRows.map Grid.ofRows
theorem box23973_13_gram30_right_eq : splitChild? row23973Orientation.signs box23973_13_gram10_right 0 0 1 2 (82922926006969) true = box23973_13_gram30_right := by decide +kernel

def box23973_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_13_gram30_right.bind (run row23973Orientation.signs 13 0xb781324071204051432150212130324042534051432150212130))).map Grid.toRows)
def box23973_13_gram38_run0 : Option (Grid 12) := box23973_13_gram38_run0Rows.map Grid.ofRows
theorem box23973_13_gram38_run0_eq : (box23973_13_gram30_right.bind (run row23973Orientation.signs 13 0xb781324071204051432150212130324042534051432150212130)) = box23973_13_gram38_run0 := by decide +kernel

theorem box23973_13_gram38_run : box23973_13_gram30_right.bind (run row23973Orientation.signs 13 0xb781324071204051432150212130324042534051432150212130) = box23973_13_gram38_run0 :=
  box23973_13_gram38_run0_eq

def box23973_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_13_gram38_run0 0 0 0 7 (196443226563072) false).map Grid.toRows)
def box23973_13_gram38_left : Option (Grid 12) := box23973_13_gram38_leftRows.map Grid.ofRows
theorem box23973_13_gram38_left_eq : splitChild? row23973Orientation.signs box23973_13_gram38_run0 0 0 0 7 (196443226563072) false = box23973_13_gram38_left := by decide +kernel

def box23973_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_13_gram38_run0 0 0 0 7 (196443226563072) true).map Grid.toRows)
def box23973_13_gram38_right : Option (Grid 12) := box23973_13_gram38_rightRows.map Grid.ofRows
theorem box23973_13_gram38_right_eq : splitChild? row23973Orientation.signs box23973_13_gram38_run0 0 0 0 7 (196443226563072) true = box23973_13_gram38_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
