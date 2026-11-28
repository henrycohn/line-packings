module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12077 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12077_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12077Pattern row12077Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box12077_11_start : Option (Grid 12) := box12077_11_startRows.map Grid.ofRows
theorem box12077_11_start_eq : (some (angleStart row12077Pattern row12077Cuts (207851678114774, 208221114021707))) = box12077_11_start := by decide +kernel

def box12077_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_start.bind (run row12077Orientation.signs 16 0x213060323260613060324031326093b853b8b5984296a8958295b08372636592))).map Grid.toRows)
def box12077_11_gram0_run0 : Option (Grid 12) := box12077_11_gram0_run0Rows.map Grid.ofRows
theorem box12077_11_gram0_run0_eq : (box12077_11_start.bind (run row12077Orientation.signs 16 0x213060323260613060324031326093b853b8b5984296a8958295b08372636592)) = box12077_11_gram0_run0 := by decide +kernel

theorem box12077_11_gram0_run : box12077_11_start.bind (run row12077Orientation.signs 16 0x213060323260613060324031326093b853b8b5984296a8958295b08372636592) = box12077_11_gram0_run0 :=
  box12077_11_gram0_run0_eq

def box12077_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram0_run0 0 0 10 11 (-116858542213403) false).map Grid.toRows)
def box12077_11_gram0_left : Option (Grid 12) := box12077_11_gram0_leftRows.map Grid.ofRows
theorem box12077_11_gram0_left_eq : splitChild? row12077Orientation.signs box12077_11_gram0_run0 0 0 10 11 (-116858542213403) false = box12077_11_gram0_left := by decide +kernel

def box12077_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram0_run0 0 0 10 11 (-116858542213403) true).map Grid.toRows)
def box12077_11_gram0_right : Option (Grid 12) := box12077_11_gram0_rightRows.map Grid.ofRows
theorem box12077_11_gram0_right_eq : splitChild? row12077Orientation.signs box12077_11_gram0_run0 0 0 10 11 (-116858542213403) true = box12077_11_gram0_right := by decide +kernel

def box12077_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram0_left.bind (run row12077Orientation.signs 1 0xa3b7))).map Grid.toRows)
def box12077_11_gram1_run0 : Option (Grid 12) := box12077_11_gram1_run0Rows.map Grid.ofRows
theorem box12077_11_gram1_run0_eq : (box12077_11_gram0_left.bind (run row12077Orientation.signs 1 0xa3b7)) = box12077_11_gram1_run0 := by decide +kernel

theorem box12077_11_gram1_run : box12077_11_gram0_left.bind (run row12077Orientation.signs 1 0xa3b7) = box12077_11_gram1_run0 :=
  box12077_11_gram1_run0_eq

def box12077_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram1_run0 0 0 8 10 (-115052523533645) false).map Grid.toRows)
def box12077_11_gram1_left : Option (Grid 12) := box12077_11_gram1_leftRows.map Grid.ofRows
theorem box12077_11_gram1_left_eq : splitChild? row12077Orientation.signs box12077_11_gram1_run0 0 0 8 10 (-115052523533645) false = box12077_11_gram1_left := by decide +kernel

def box12077_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram1_run0 0 0 8 10 (-115052523533645) true).map Grid.toRows)
def box12077_11_gram1_right : Option (Grid 12) := box12077_11_gram1_rightRows.map Grid.ofRows
theorem box12077_11_gram1_right_eq : splitChild? row12077Orientation.signs box12077_11_gram1_run0 0 0 8 10 (-115052523533645) true = box12077_11_gram1_right := by decide +kernel

theorem box12077_11_gram19_run : box12077_11_gram1_right.bind (run row12077Orientation.signs 0 0x0) = box12077_11_gram1_right :=
  run_from_zero row12077Orientation.signs 0 box12077_11_gram1_right

def box12077_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram1_right 0 0 10 11 (-162539828117555) false).map Grid.toRows)
def box12077_11_gram19_left : Option (Grid 12) := box12077_11_gram19_leftRows.map Grid.ofRows
theorem box12077_11_gram19_left_eq : splitChild? row12077Orientation.signs box12077_11_gram1_right 0 0 10 11 (-162539828117555) false = box12077_11_gram19_left := by decide +kernel

def box12077_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram1_right 0 0 10 11 (-162539828117555) true).map Grid.toRows)
def box12077_11_gram19_right : Option (Grid 12) := box12077_11_gram19_rightRows.map Grid.ofRows
theorem box12077_11_gram19_right_eq : splitChild? row12077Orientation.signs box12077_11_gram1_right 0 0 10 11 (-162539828117555) true = box12077_11_gram19_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
