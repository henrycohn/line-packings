module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18909 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box18909_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18909Pattern row18909Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box18909_7_start : Option (Grid 12) := box18909_7_startRows.map Grid.ofRows
theorem box18909_7_start_eq : (some (angleStart row18909Pattern row18909Cuts (206373934487043, 206743370393976))) = box18909_7_start := by decide +kernel

def box18909_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_start.bind (run row18909Orientation.signs 22 0x213032102153213032102153213032102153213032102153213032102153a971325195314380814021303210))).map Grid.toRows)
def box18909_7_gram0_run0 : Option (Grid 12) := box18909_7_gram0_run0Rows.map Grid.ofRows
theorem box18909_7_gram0_run0_eq : (box18909_7_start.bind (run row18909Orientation.signs 22 0x213032102153213032102153213032102153213032102153213032102153a971325195314380814021303210)) = box18909_7_gram0_run0 := by decide +kernel

theorem box18909_7_gram0_run : box18909_7_start.bind (run row18909Orientation.signs 22 0x213032102153213032102153213032102153213032102153213032102153a971325195314380814021303210) = box18909_7_gram0_run0 :=
  box18909_7_gram0_run0_eq

def box18909_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram0_run0 0 0 5 9 (59242420837233) false).map Grid.toRows)
def box18909_7_gram0_left : Option (Grid 12) := box18909_7_gram0_leftRows.map Grid.ofRows
theorem box18909_7_gram0_left_eq : splitChild? row18909Orientation.signs box18909_7_gram0_run0 0 0 5 9 (59242420837233) false = box18909_7_gram0_left := by decide +kernel

def box18909_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram0_run0 0 0 5 9 (59242420837233) true).map Grid.toRows)
def box18909_7_gram0_right : Option (Grid 12) := box18909_7_gram0_rightRows.map Grid.ofRows
theorem box18909_7_gram0_right_eq : splitChild? row18909Orientation.signs box18909_7_gram0_run0 0 0 5 9 (59242420837233) true = box18909_7_gram0_right := by decide +kernel

def box18909_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram0_left.bind (run row18909Orientation.signs 12 0x321021538230213032107253215360529351502121303210))).map Grid.toRows)
def box18909_7_gram1_run0 : Option (Grid 12) := box18909_7_gram1_run0Rows.map Grid.ofRows
theorem box18909_7_gram1_run0_eq : (box18909_7_gram0_left.bind (run row18909Orientation.signs 12 0x321021538230213032107253215360529351502121303210)) = box18909_7_gram1_run0 := by decide +kernel

theorem box18909_7_gram1_run : box18909_7_gram0_left.bind (run row18909Orientation.signs 12 0x321021538230213032107253215360529351502121303210) = box18909_7_gram1_run0 :=
  box18909_7_gram1_run0_eq

def box18909_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram1_run0 0 0 3 9 (-98943927842590) false).map Grid.toRows)
def box18909_7_gram1_left : Option (Grid 12) := box18909_7_gram1_leftRows.map Grid.ofRows
theorem box18909_7_gram1_left_eq : splitChild? row18909Orientation.signs box18909_7_gram1_run0 0 0 3 9 (-98943927842590) false = box18909_7_gram1_left := by decide +kernel

def box18909_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram1_run0 0 0 3 9 (-98943927842590) true).map Grid.toRows)
def box18909_7_gram1_right : Option (Grid 12) := box18909_7_gram1_rightRows.map Grid.ofRows
theorem box18909_7_gram1_right_eq : splitChild? row18909Orientation.signs box18909_7_gram1_run0 0 0 3 9 (-98943927842590) true = box18909_7_gram1_right := by decide +kernel

theorem box18909_7_gram19_run : box18909_7_gram1_right.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram1_right :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram1_right

def box18909_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram1_right 0 0 5 9 (-4351138556273) false).map Grid.toRows)
def box18909_7_gram19_left : Option (Grid 12) := box18909_7_gram19_leftRows.map Grid.ofRows
theorem box18909_7_gram19_left_eq : splitChild? row18909Orientation.signs box18909_7_gram1_right 0 0 5 9 (-4351138556273) false = box18909_7_gram19_left := by decide +kernel

def box18909_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram1_right 0 0 5 9 (-4351138556273) true).map Grid.toRows)
def box18909_7_gram19_right : Option (Grid 12) := box18909_7_gram19_rightRows.map Grid.ofRows
theorem box18909_7_gram19_right_eq : splitChild? row18909Orientation.signs box18909_7_gram1_right 0 0 5 9 (-4351138556273) true = box18909_7_gram19_right := by decide +kernel

theorem box18909_7_gram41_run : box18909_7_gram19_right.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram19_right :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram19_right

def box18909_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram19_right 0 0 1 9 (82325648647194) false).map Grid.toRows)
def box18909_7_gram41_left : Option (Grid 12) := box18909_7_gram41_leftRows.map Grid.ofRows
theorem box18909_7_gram41_left_eq : splitChild? row18909Orientation.signs box18909_7_gram19_right 0 0 1 9 (82325648647194) false = box18909_7_gram41_left := by decide +kernel

def box18909_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram19_right 0 0 1 9 (82325648647194) true).map Grid.toRows)
def box18909_7_gram41_right : Option (Grid 12) := box18909_7_gram41_rightRows.map Grid.ofRows
theorem box18909_7_gram41_right_eq : splitChild? row18909Orientation.signs box18909_7_gram19_right 0 0 1 9 (82325648647194) true = box18909_7_gram41_right := by decide +kernel

def box18909_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram41_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
def box18909_7_gram42_run0 : Option (Grid 12) := box18909_7_gram42_run0Rows.map Grid.ofRows
theorem box18909_7_gram42_run0_eq : (box18909_7_gram41_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_7_gram42_run0 := by decide +kernel

theorem box18909_7_gram42_run : box18909_7_gram41_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_7_gram42_run0 :=
  box18909_7_gram42_run0_eq

def box18909_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram42_run0 0 0 3 9 (-60045264657685) false).map Grid.toRows)
def box18909_7_gram42_left : Option (Grid 12) := box18909_7_gram42_leftRows.map Grid.ofRows
theorem box18909_7_gram42_left_eq : splitChild? row18909Orientation.signs box18909_7_gram42_run0 0 0 3 9 (-60045264657685) false = box18909_7_gram42_left := by decide +kernel

def box18909_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram42_run0 0 0 3 9 (-60045264657685) true).map Grid.toRows)
def box18909_7_gram42_right : Option (Grid 12) := box18909_7_gram42_rightRows.map Grid.ofRows
theorem box18909_7_gram42_right_eq : splitChild? row18909Orientation.signs box18909_7_gram42_run0 0 0 3 9 (-60045264657685) true = box18909_7_gram42_right := by decide +kernel

def box18909_7_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram0_right.bind (run row18909Orientation.signs 18 0x605250212130421032102153823021303210215321303210215321303210215321303210))).map Grid.toRows)
def box18909_7_gram114_run0 : Option (Grid 12) := box18909_7_gram114_run0Rows.map Grid.ofRows
theorem box18909_7_gram114_run0_eq : (box18909_7_gram0_right.bind (run row18909Orientation.signs 18 0x605250212130421032102153823021303210215321303210215321303210215321303210)) = box18909_7_gram114_run0 := by decide +kernel

theorem box18909_7_gram114_run : box18909_7_gram0_right.bind (run row18909Orientation.signs 18 0x605250212130421032102153823021303210215321303210215321303210215321303210) = box18909_7_gram114_run0 :=
  box18909_7_gram114_run0_eq

def box18909_7_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram114_run0 0 0 3 9 (-113944985933378) false).map Grid.toRows)
def box18909_7_gram114_left : Option (Grid 12) := box18909_7_gram114_leftRows.map Grid.ofRows
theorem box18909_7_gram114_left_eq : splitChild? row18909Orientation.signs box18909_7_gram114_run0 0 0 3 9 (-113944985933378) false = box18909_7_gram114_left := by decide +kernel

def box18909_7_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram114_run0 0 0 3 9 (-113944985933378) true).map Grid.toRows)
def box18909_7_gram114_right : Option (Grid 12) := box18909_7_gram114_rightRows.map Grid.ofRows
theorem box18909_7_gram114_right_eq : splitChild? row18909Orientation.signs box18909_7_gram114_run0 0 0 3 9 (-113944985933378) true = box18909_7_gram114_right := by decide +kernel

theorem box18909_7_gram146_run : box18909_7_gram114_right.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram114_right :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram114_right

def box18909_7_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram114_right 0 0 5 9 (129833951895826) false).map Grid.toRows)
def box18909_7_gram146_left : Option (Grid 12) := box18909_7_gram146_leftRows.map Grid.ofRows
theorem box18909_7_gram146_left_eq : splitChild? row18909Orientation.signs box18909_7_gram114_right 0 0 5 9 (129833951895826) false = box18909_7_gram146_left := by decide +kernel

def box18909_7_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram114_right 0 0 5 9 (129833951895826) true).map Grid.toRows)
def box18909_7_gram146_right : Option (Grid 12) := box18909_7_gram146_rightRows.map Grid.ofRows
theorem box18909_7_gram146_right_eq : splitChild? row18909Orientation.signs box18909_7_gram114_right 0 0 5 9 (129833951895826) true = box18909_7_gram146_right := by decide +kernel

theorem box18909_7_gram147_run : box18909_7_gram146_left.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram146_left :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram146_left

def box18909_7_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram146_left 0 0 1 9 (82325648647194) false).map Grid.toRows)
def box18909_7_gram147_left : Option (Grid 12) := box18909_7_gram147_leftRows.map Grid.ofRows
theorem box18909_7_gram147_left_eq : splitChild? row18909Orientation.signs box18909_7_gram146_left 0 0 1 9 (82325648647194) false = box18909_7_gram147_left := by decide +kernel

def box18909_7_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram146_left 0 0 1 9 (82325648647194) true).map Grid.toRows)
def box18909_7_gram147_right : Option (Grid 12) := box18909_7_gram147_rightRows.map Grid.ofRows
theorem box18909_7_gram147_right_eq : splitChild? row18909Orientation.signs box18909_7_gram146_left 0 0 1 9 (82325648647194) true = box18909_7_gram147_right := by decide +kernel

def box18909_7_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram147_left.bind (run row18909Orientation.signs 1 0x6194))).map Grid.toRows)
def box18909_7_gram148_run0 : Option (Grid 12) := box18909_7_gram148_run0Rows.map Grid.ofRows
theorem box18909_7_gram148_run0_eq : (box18909_7_gram147_left.bind (run row18909Orientation.signs 1 0x6194)) = box18909_7_gram148_run0 := by decide +kernel

theorem box18909_7_gram148_run : box18909_7_gram147_left.bind (run row18909Orientation.signs 1 0x6194) = box18909_7_gram148_run0 :=
  box18909_7_gram148_run0_eq

def box18909_7_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram148_run0 0 0 3 9 (-67545793703079) false).map Grid.toRows)
def box18909_7_gram148_left : Option (Grid 12) := box18909_7_gram148_leftRows.map Grid.ofRows
theorem box18909_7_gram148_left_eq : splitChild? row18909Orientation.signs box18909_7_gram148_run0 0 0 3 9 (-67545793703079) false = box18909_7_gram148_left := by decide +kernel

def box18909_7_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram148_run0 0 0 3 9 (-67545793703079) true).map Grid.toRows)
def box18909_7_gram148_right : Option (Grid 12) := box18909_7_gram148_rightRows.map Grid.ofRows
theorem box18909_7_gram148_right_eq : splitChild? row18909Orientation.signs box18909_7_gram148_run0 0 0 3 9 (-67545793703079) true = box18909_7_gram148_right := by decide +kernel

def box18909_7_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram148_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
def box18909_7_gram149_run0 : Option (Grid 12) := box18909_7_gram149_run0Rows.map Grid.ofRows
theorem box18909_7_gram149_run0_eq : (box18909_7_gram148_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_7_gram149_run0 := by decide +kernel

theorem box18909_7_gram149_run : box18909_7_gram148_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_7_gram149_run0 :=
  box18909_7_gram149_run0_eq

def box18909_7_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram149_run0 0 0 5 9 (94538186366529) false).map Grid.toRows)
def box18909_7_gram149_left : Option (Grid 12) := box18909_7_gram149_leftRows.map Grid.ofRows
theorem box18909_7_gram149_left_eq : splitChild? row18909Orientation.signs box18909_7_gram149_run0 0 0 5 9 (94538186366529) false = box18909_7_gram149_left := by decide +kernel

def box18909_7_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram149_run0 0 0 5 9 (94538186366529) true).map Grid.toRows)
def box18909_7_gram149_right : Option (Grid 12) := box18909_7_gram149_rightRows.map Grid.ofRows
theorem box18909_7_gram149_right_eq : splitChild? row18909Orientation.signs box18909_7_gram149_run0 0 0 5 9 (94538186366529) true = box18909_7_gram149_right := by decide +kernel

def box18909_7_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram147_right.bind (run row18909Orientation.signs 4 0x917474919174a971))).map Grid.toRows)
def box18909_7_gram189_run0 : Option (Grid 12) := box18909_7_gram189_run0Rows.map Grid.ofRows
theorem box18909_7_gram189_run0_eq : (box18909_7_gram147_right.bind (run row18909Orientation.signs 4 0x917474919174a971)) = box18909_7_gram189_run0 := by decide +kernel

theorem box18909_7_gram189_run : box18909_7_gram147_right.bind (run row18909Orientation.signs 4 0x917474919174a971) = box18909_7_gram189_run0 :=
  box18909_7_gram189_run0_eq

def box18909_7_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram189_run0 0 0 3 9 (-67545793703079) false).map Grid.toRows)
def box18909_7_gram189_left : Option (Grid 12) := box18909_7_gram189_leftRows.map Grid.ofRows
theorem box18909_7_gram189_left_eq : splitChild? row18909Orientation.signs box18909_7_gram189_run0 0 0 3 9 (-67545793703079) false = box18909_7_gram189_left := by decide +kernel

def box18909_7_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram189_run0 0 0 3 9 (-67545793703079) true).map Grid.toRows)
def box18909_7_gram189_right : Option (Grid 12) := box18909_7_gram189_rightRows.map Grid.ofRows
theorem box18909_7_gram189_right_eq : splitChild? row18909Orientation.signs box18909_7_gram189_run0 0 0 3 9 (-67545793703079) true = box18909_7_gram189_right := by decide +kernel

theorem box18909_7_gram242_run : box18909_7_gram146_right.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram146_right :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram146_right

def box18909_7_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram146_right 0 0 1 9 (82325648647194) false).map Grid.toRows)
def box18909_7_gram242_left : Option (Grid 12) := box18909_7_gram242_leftRows.map Grid.ofRows
theorem box18909_7_gram242_left_eq : splitChild? row18909Orientation.signs box18909_7_gram146_right 0 0 1 9 (82325648647194) false = box18909_7_gram242_left := by decide +kernel

def box18909_7_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram146_right 0 0 1 9 (82325648647194) true).map Grid.toRows)
def box18909_7_gram242_right : Option (Grid 12) := box18909_7_gram242_rightRows.map Grid.ofRows
theorem box18909_7_gram242_right_eq : splitChild? row18909Orientation.signs box18909_7_gram146_right 0 0 1 9 (82325648647194) true = box18909_7_gram242_right := by decide +kernel

def box18909_7_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram242_right.bind (run row18909Orientation.signs 5 0x91747491917474919174))).map Grid.toRows)
def box18909_7_gram250_run0 : Option (Grid 12) := box18909_7_gram250_run0Rows.map Grid.ofRows
theorem box18909_7_gram250_run0_eq : (box18909_7_gram242_right.bind (run row18909Orientation.signs 5 0x91747491917474919174)) = box18909_7_gram250_run0 := by decide +kernel

theorem box18909_7_gram250_run : box18909_7_gram242_right.bind (run row18909Orientation.signs 5 0x91747491917474919174) = box18909_7_gram250_run0 :=
  box18909_7_gram250_run0_eq

def box18909_7_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram250_run0 0 0 3 9 (-67545793703079) false).map Grid.toRows)
def box18909_7_gram250_left : Option (Grid 12) := box18909_7_gram250_leftRows.map Grid.ofRows
theorem box18909_7_gram250_left_eq : splitChild? row18909Orientation.signs box18909_7_gram250_run0 0 0 3 9 (-67545793703079) false = box18909_7_gram250_left := by decide +kernel

def box18909_7_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram250_run0 0 0 3 9 (-67545793703079) true).map Grid.toRows)
def box18909_7_gram250_right : Option (Grid 12) := box18909_7_gram250_rightRows.map Grid.ofRows
theorem box18909_7_gram250_right_eq : splitChild? row18909Orientation.signs box18909_7_gram250_run0 0 0 3 9 (-67545793703079) true = box18909_7_gram250_right := by decide +kernel

theorem box18909_7_gram262_run : box18909_7_gram250_right.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram250_right :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram250_right

def box18909_7_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram250_right 0 0 5 9 (162387493383870) false).map Grid.toRows)
def box18909_7_gram262_left : Option (Grid 12) := box18909_7_gram262_leftRows.map Grid.ofRows
theorem box18909_7_gram262_left_eq : splitChild? row18909Orientation.signs box18909_7_gram250_right 0 0 5 9 (162387493383870) false = box18909_7_gram262_left := by decide +kernel

def box18909_7_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram250_right 0 0 5 9 (162387493383870) true).map Grid.toRows)
def box18909_7_gram262_right : Option (Grid 12) := box18909_7_gram262_rightRows.map Grid.ofRows
theorem box18909_7_gram262_right_eq : splitChild? row18909Orientation.signs box18909_7_gram250_right 0 0 5 9 (162387493383870) true = box18909_7_gram262_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
