module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19941 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19941_20_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19941Pattern row19941Cuts (207482242207841, 207666960161307)))).map Grid.toRows)
def box19941_20_start : Option (Grid 12) := box19941_20_startRows.map Grid.ofRows
theorem box19941_20_start_eq : (some (angleStart row19941Pattern row19941Cuts (207482242207841, 207666960161307))) = box19941_20_start := by decide +kernel

def box19941_20_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_start.bind (run row19941Orientation.signs 8 0x21303210215332102153753121303210))).map Grid.toRows)
def box19941_20_gram0_run0 : Option (Grid 12) := box19941_20_gram0_run0Rows.map Grid.ofRows
theorem box19941_20_gram0_run0_eq : (box19941_20_start.bind (run row19941Orientation.signs 8 0x21303210215332102153753121303210)) = box19941_20_gram0_run0 := by decide +kernel

theorem box19941_20_gram0_run : box19941_20_start.bind (run row19941Orientation.signs 8 0x21303210215332102153753121303210) = box19941_20_gram0_run0 :=
  box19941_20_gram0_run0_eq

def box19941_20_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram0_run0 0 0 1 11 (116036339512778) false).map Grid.toRows)
def box19941_20_gram0_left : Option (Grid 12) := box19941_20_gram0_leftRows.map Grid.ofRows
theorem box19941_20_gram0_left_eq : splitChild? row19941Orientation.signs box19941_20_gram0_run0 0 0 1 11 (116036339512778) false = box19941_20_gram0_left := by decide +kernel

def box19941_20_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram0_run0 0 0 1 11 (116036339512778) true).map Grid.toRows)
def box19941_20_gram0_right : Option (Grid 12) := box19941_20_gram0_rightRows.map Grid.ofRows
theorem box19941_20_gram0_right_eq : splitChild? row19941Orientation.signs box19941_20_gram0_run0 0 0 1 11 (116036339512778) true = box19941_20_gram0_right := by decide +kernel

def box19941_20_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram0_left.bind (run row19941Orientation.signs 31 0x6571612042107253605275326032502182302130321061532153321021306320321021536052213032102153502121303210215321303210215321303210))).map Grid.toRows)
def box19941_20_gram1_run0 : Option (Grid 12) := box19941_20_gram1_run0Rows.map Grid.ofRows
theorem box19941_20_gram1_run0_eq : (box19941_20_gram0_left.bind (run row19941Orientation.signs 31 0x6571612042107253605275326032502182302130321061532153321021306320321021536052213032102153502121303210215321303210215321303210)) = box19941_20_gram1_run0 := by decide +kernel

theorem box19941_20_gram1_run : box19941_20_gram0_left.bind (run row19941Orientation.signs 31 0x6571612042107253605275326032502182302130321061532153321021306320321021536052213032102153502121303210215321303210215321303210) = box19941_20_gram1_run0 :=
  box19941_20_gram1_run0_eq

def box19941_20_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram1_run0 0 0 3 11 (-116036339512779) false).map Grid.toRows)
def box19941_20_gram1_left : Option (Grid 12) := box19941_20_gram1_leftRows.map Grid.ofRows
theorem box19941_20_gram1_left_eq : splitChild? row19941Orientation.signs box19941_20_gram1_run0 0 0 3 11 (-116036339512779) false = box19941_20_gram1_left := by decide +kernel

def box19941_20_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram1_run0 0 0 3 11 (-116036339512779) true).map Grid.toRows)
def box19941_20_gram1_right : Option (Grid 12) := box19941_20_gram1_rightRows.map Grid.ofRows
theorem box19941_20_gram1_right_eq : splitChild? row19941Orientation.signs box19941_20_gram1_run0 0 0 3 11 (-116036339512779) true = box19941_20_gram1_right := by decide +kernel

theorem box19941_20_gram2_run : box19941_20_gram1_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram1_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram1_left

def box19941_20_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram1_left 0 0 4 11 (116036339512778) false).map Grid.toRows)
def box19941_20_gram2_left : Option (Grid 12) := box19941_20_gram2_leftRows.map Grid.ofRows
theorem box19941_20_gram2_left_eq : splitChild? row19941Orientation.signs box19941_20_gram1_left 0 0 4 11 (116036339512778) false = box19941_20_gram2_left := by decide +kernel

def box19941_20_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram1_left 0 0 4 11 (116036339512778) true).map Grid.toRows)
def box19941_20_gram2_right : Option (Grid 12) := box19941_20_gram2_rightRows.map Grid.ofRows
theorem box19941_20_gram2_right_eq : splitChild? row19941Orientation.signs box19941_20_gram1_left 0 0 4 11 (116036339512778) true = box19941_20_gram2_right := by decide +kernel

theorem box19941_20_gram3_run : box19941_20_gram2_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram2_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram2_left

def box19941_20_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram2_left 0 0 1 11 (70221029188514) false).map Grid.toRows)
def box19941_20_gram3_left : Option (Grid 12) := box19941_20_gram3_leftRows.map Grid.ofRows
theorem box19941_20_gram3_left_eq : splitChild? row19941Orientation.signs box19941_20_gram2_left 0 0 1 11 (70221029188514) false = box19941_20_gram3_left := by decide +kernel

def box19941_20_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram2_left 0 0 1 11 (70221029188514) true).map Grid.toRows)
def box19941_20_gram3_right : Option (Grid 12) := box19941_20_gram3_rightRows.map Grid.ofRows
theorem box19941_20_gram3_right_eq : splitChild? row19941Orientation.signs box19941_20_gram2_left 0 0 1 11 (70221029188514) true = box19941_20_gram3_right := by decide +kernel

theorem box19941_20_gram4_run : box19941_20_gram3_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram3_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram3_left

def box19941_20_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram3_left 0 0 3 11 (-161851649837043) false).map Grid.toRows)
def box19941_20_gram4_left : Option (Grid 12) := box19941_20_gram4_leftRows.map Grid.ofRows
theorem box19941_20_gram4_left_eq : splitChild? row19941Orientation.signs box19941_20_gram3_left 0 0 3 11 (-161851649837043) false = box19941_20_gram4_left := by decide +kernel

def box19941_20_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram3_left 0 0 3 11 (-161851649837043) true).map Grid.toRows)
def box19941_20_gram4_right : Option (Grid 12) := box19941_20_gram4_rightRows.map Grid.ofRows
theorem box19941_20_gram4_right_eq : splitChild? row19941Orientation.signs box19941_20_gram3_left 0 0 3 11 (-161851649837043) true = box19941_20_gram4_right := by decide +kernel

theorem box19941_20_gram10_run : box19941_20_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram4_right

def box19941_20_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram4_right 0 0 4 11 (70221029188514) false).map Grid.toRows)
def box19941_20_gram10_left : Option (Grid 12) := box19941_20_gram10_leftRows.map Grid.ofRows
theorem box19941_20_gram10_left_eq : splitChild? row19941Orientation.signs box19941_20_gram4_right 0 0 4 11 (70221029188514) false = box19941_20_gram10_left := by decide +kernel

def box19941_20_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram4_right 0 0 4 11 (70221029188514) true).map Grid.toRows)
def box19941_20_gram10_right : Option (Grid 12) := box19941_20_gram10_rightRows.map Grid.ofRows
theorem box19941_20_gram10_right_eq : splitChild? row19941Orientation.signs box19941_20_gram4_right 0 0 4 11 (70221029188514) true = box19941_20_gram10_right := by decide +kernel

theorem box19941_20_gram11_run : box19941_20_gram10_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram10_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram10_left

def box19941_20_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram10_left 0 0 1 11 (47313374026382) false).map Grid.toRows)
def box19941_20_gram11_left : Option (Grid 12) := box19941_20_gram11_leftRows.map Grid.ofRows
theorem box19941_20_gram11_left_eq : splitChild? row19941Orientation.signs box19941_20_gram10_left 0 0 1 11 (47313374026382) false = box19941_20_gram11_left := by decide +kernel

def box19941_20_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram10_left 0 0 1 11 (47313374026382) true).map Grid.toRows)
def box19941_20_gram11_right : Option (Grid 12) := box19941_20_gram11_rightRows.map Grid.ofRows
theorem box19941_20_gram11_right_eq : splitChild? row19941Orientation.signs box19941_20_gram10_left 0 0 1 11 (47313374026382) true = box19941_20_gram11_right := by decide +kernel

def box19941_20_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram11_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
def box19941_20_gram12_run0 : Option (Grid 12) := box19941_20_gram12_run0Rows.map Grid.ofRows
theorem box19941_20_gram12_run0_eq : (box19941_20_gram11_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_20_gram12_run0 := by decide +kernel

theorem box19941_20_gram12_run : box19941_20_gram11_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_20_gram12_run0 :=
  box19941_20_gram12_run0_eq

def box19941_20_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram12_run0 0 0 3 11 (-138943994674911) false).map Grid.toRows)
def box19941_20_gram12_left : Option (Grid 12) := box19941_20_gram12_leftRows.map Grid.ofRows
theorem box19941_20_gram12_left_eq : splitChild? row19941Orientation.signs box19941_20_gram12_run0 0 0 3 11 (-138943994674911) false = box19941_20_gram12_left := by decide +kernel

def box19941_20_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram12_run0 0 0 3 11 (-138943994674911) true).map Grid.toRows)
def box19941_20_gram12_right : Option (Grid 12) := box19941_20_gram12_rightRows.map Grid.ofRows
theorem box19941_20_gram12_right_eq : splitChild? row19941Orientation.signs box19941_20_gram12_run0 0 0 3 11 (-138943994674911) true = box19941_20_gram12_right := by decide +kernel

def box19941_20_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram11_right.bind (run row19941Orientation.signs 2 0xb652b251))).map Grid.toRows)
def box19941_20_gram55_run0 : Option (Grid 12) := box19941_20_gram55_run0Rows.map Grid.ofRows
theorem box19941_20_gram55_run0_eq : (box19941_20_gram11_right.bind (run row19941Orientation.signs 2 0xb652b251)) = box19941_20_gram55_run0 := by decide +kernel

theorem box19941_20_gram55_run : box19941_20_gram11_right.bind (run row19941Orientation.signs 2 0xb652b251) = box19941_20_gram55_run0 :=
  box19941_20_gram55_run0_eq

def box19941_20_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram55_run0 0 0 3 11 (-138943994674911) false).map Grid.toRows)
def box19941_20_gram55_left : Option (Grid 12) := box19941_20_gram55_leftRows.map Grid.ofRows
theorem box19941_20_gram55_left_eq : splitChild? row19941Orientation.signs box19941_20_gram55_run0 0 0 3 11 (-138943994674911) false = box19941_20_gram55_left := by decide +kernel

def box19941_20_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram55_run0 0 0 3 11 (-138943994674911) true).map Grid.toRows)
def box19941_20_gram55_right : Option (Grid 12) := box19941_20_gram55_rightRows.map Grid.ofRows
theorem box19941_20_gram55_right_eq : splitChild? row19941Orientation.signs box19941_20_gram55_run0 0 0 3 11 (-138943994674911) true = box19941_20_gram55_right := by decide +kernel

def box19941_20_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram55_right.bind (run row19941Orientation.signs 2 0x817387b3))).map Grid.toRows)
def box19941_20_gram77_run0 : Option (Grid 12) := box19941_20_gram77_run0Rows.map Grid.ofRows
theorem box19941_20_gram77_run0_eq : (box19941_20_gram55_right.bind (run row19941Orientation.signs 2 0x817387b3)) = box19941_20_gram77_run0 := by decide +kernel

theorem box19941_20_gram77_run : box19941_20_gram55_right.bind (run row19941Orientation.signs 2 0x817387b3) = box19941_20_gram77_run0 :=
  box19941_20_gram77_run0_eq

def box19941_20_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram77_run0 0 0 4 11 (47313374026382) false).map Grid.toRows)
def box19941_20_gram77_left : Option (Grid 12) := box19941_20_gram77_leftRows.map Grid.ofRows
theorem box19941_20_gram77_left_eq : splitChild? row19941Orientation.signs box19941_20_gram77_run0 0 0 4 11 (47313374026382) false = box19941_20_gram77_left := by decide +kernel

def box19941_20_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram77_run0 0 0 4 11 (47313374026382) true).map Grid.toRows)
def box19941_20_gram77_right : Option (Grid 12) := box19941_20_gram77_rightRows.map Grid.ofRows
theorem box19941_20_gram77_right_eq : splitChild? row19941Orientation.signs box19941_20_gram77_run0 0 0 4 11 (47313374026382) true = box19941_20_gram77_right := by decide +kernel

def box19941_20_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram3_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
def box19941_20_gram127_run0 : Option (Grid 12) := box19941_20_gram127_run0Rows.map Grid.ofRows
theorem box19941_20_gram127_run0_eq : (box19941_20_gram3_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_20_gram127_run0 := by decide +kernel

theorem box19941_20_gram127_run : box19941_20_gram3_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_20_gram127_run0 :=
  box19941_20_gram127_run0_eq

def box19941_20_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram127_run0 0 0 4 11 (70221029188514) false).map Grid.toRows)
def box19941_20_gram127_left : Option (Grid 12) := box19941_20_gram127_leftRows.map Grid.ofRows
theorem box19941_20_gram127_left_eq : splitChild? row19941Orientation.signs box19941_20_gram127_run0 0 0 4 11 (70221029188514) false = box19941_20_gram127_left := by decide +kernel

def box19941_20_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram127_run0 0 0 4 11 (70221029188514) true).map Grid.toRows)
def box19941_20_gram127_right : Option (Grid 12) := box19941_20_gram127_rightRows.map Grid.ofRows
theorem box19941_20_gram127_right_eq : splitChild? row19941Orientation.signs box19941_20_gram127_run0 0 0 4 11 (70221029188514) true = box19941_20_gram127_right := by decide +kernel

theorem box19941_20_gram128_run : box19941_20_gram127_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram127_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram127_left

def box19941_20_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram127_left 0 0 1 11 (93128684350646) false).map Grid.toRows)
def box19941_20_gram128_left : Option (Grid 12) := box19941_20_gram128_leftRows.map Grid.ofRows
theorem box19941_20_gram128_left_eq : splitChild? row19941Orientation.signs box19941_20_gram127_left 0 0 1 11 (93128684350646) false = box19941_20_gram128_left := by decide +kernel

def box19941_20_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram127_left 0 0 1 11 (93128684350646) true).map Grid.toRows)
def box19941_20_gram128_right : Option (Grid 12) := box19941_20_gram128_rightRows.map Grid.ofRows
theorem box19941_20_gram128_right_eq : splitChild? row19941Orientation.signs box19941_20_gram127_left 0 0 1 11 (93128684350646) true = box19941_20_gram128_right := by decide +kernel

def box19941_20_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram128_left.bind (run row19941Orientation.signs 4 0xb652b251b051b731))).map Grid.toRows)
def box19941_20_gram129_run0 : Option (Grid 12) := box19941_20_gram129_run0Rows.map Grid.ofRows
theorem box19941_20_gram129_run0_eq : (box19941_20_gram128_left.bind (run row19941Orientation.signs 4 0xb652b251b051b731)) = box19941_20_gram129_run0 := by decide +kernel

theorem box19941_20_gram129_run : box19941_20_gram128_left.bind (run row19941Orientation.signs 4 0xb652b251b051b731) = box19941_20_gram129_run0 :=
  box19941_20_gram129_run0_eq

def box19941_20_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram129_run0 0 0 4 11 (47313374026382) false).map Grid.toRows)
def box19941_20_gram129_left : Option (Grid 12) := box19941_20_gram129_leftRows.map Grid.ofRows
theorem box19941_20_gram129_left_eq : splitChild? row19941Orientation.signs box19941_20_gram129_run0 0 0 4 11 (47313374026382) false = box19941_20_gram129_left := by decide +kernel

def box19941_20_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram129_run0 0 0 4 11 (47313374026382) true).map Grid.toRows)
def box19941_20_gram129_right : Option (Grid 12) := box19941_20_gram129_rightRows.map Grid.ofRows
theorem box19941_20_gram129_right_eq : splitChild? row19941Orientation.signs box19941_20_gram129_run0 0 0 4 11 (47313374026382) true = box19941_20_gram129_right := by decide +kernel

def box19941_20_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram1_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
def box19941_20_gram179_run0 : Option (Grid 12) := box19941_20_gram179_run0Rows.map Grid.ofRows
theorem box19941_20_gram179_run0_eq : (box19941_20_gram1_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_20_gram179_run0 := by decide +kernel

theorem box19941_20_gram179_run : box19941_20_gram1_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_20_gram179_run0 :=
  box19941_20_gram179_run0_eq

def box19941_20_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram179_run0 0 0 4 11 (116036339512778) false).map Grid.toRows)
def box19941_20_gram179_left : Option (Grid 12) := box19941_20_gram179_leftRows.map Grid.ofRows
theorem box19941_20_gram179_left_eq : splitChild? row19941Orientation.signs box19941_20_gram179_run0 0 0 4 11 (116036339512778) false = box19941_20_gram179_left := by decide +kernel

def box19941_20_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram179_run0 0 0 4 11 (116036339512778) true).map Grid.toRows)
def box19941_20_gram179_right : Option (Grid 12) := box19941_20_gram179_rightRows.map Grid.ofRows
theorem box19941_20_gram179_right_eq : splitChild? row19941Orientation.signs box19941_20_gram179_run0 0 0 4 11 (116036339512778) true = box19941_20_gram179_right := by decide +kernel

theorem box19941_20_gram180_run : box19941_20_gram179_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram179_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram179_left

def box19941_20_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram179_left 0 0 3 11 (-70221029188515) false).map Grid.toRows)
def box19941_20_gram180_left : Option (Grid 12) := box19941_20_gram180_leftRows.map Grid.ofRows
theorem box19941_20_gram180_left_eq : splitChild? row19941Orientation.signs box19941_20_gram179_left 0 0 3 11 (-70221029188515) false = box19941_20_gram180_left := by decide +kernel

def box19941_20_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram179_left 0 0 3 11 (-70221029188515) true).map Grid.toRows)
def box19941_20_gram180_right : Option (Grid 12) := box19941_20_gram180_rightRows.map Grid.ofRows
theorem box19941_20_gram180_right_eq : splitChild? row19941Orientation.signs box19941_20_gram179_left 0 0 3 11 (-70221029188515) true = box19941_20_gram180_right := by decide +kernel

theorem box19941_20_gram181_run : box19941_20_gram180_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram180_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram180_left

def box19941_20_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram180_left 0 0 1 11 (70221029188514) false).map Grid.toRows)
def box19941_20_gram181_left : Option (Grid 12) := box19941_20_gram181_leftRows.map Grid.ofRows
theorem box19941_20_gram181_left_eq : splitChild? row19941Orientation.signs box19941_20_gram180_left 0 0 1 11 (70221029188514) false = box19941_20_gram181_left := by decide +kernel

def box19941_20_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram180_left 0 0 1 11 (70221029188514) true).map Grid.toRows)
def box19941_20_gram181_right : Option (Grid 12) := box19941_20_gram181_rightRows.map Grid.ofRows
theorem box19941_20_gram181_right_eq : splitChild? row19941Orientation.signs box19941_20_gram180_left 0 0 1 11 (70221029188514) true = box19941_20_gram181_right := by decide +kernel

theorem box19941_20_gram215_run : box19941_20_gram181_right.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram181_right :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram181_right

def box19941_20_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram181_right 0 0 4 11 (70221029188514) false).map Grid.toRows)
def box19941_20_gram215_left : Option (Grid 12) := box19941_20_gram215_leftRows.map Grid.ofRows
theorem box19941_20_gram215_left_eq : splitChild? row19941Orientation.signs box19941_20_gram181_right 0 0 4 11 (70221029188514) false = box19941_20_gram215_left := by decide +kernel

def box19941_20_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram181_right 0 0 4 11 (70221029188514) true).map Grid.toRows)
def box19941_20_gram215_right : Option (Grid 12) := box19941_20_gram215_rightRows.map Grid.ofRows
theorem box19941_20_gram215_right_eq : splitChild? row19941Orientation.signs box19941_20_gram181_right 0 0 4 11 (70221029188514) true = box19941_20_gram215_right := by decide +kernel

theorem box19941_20_gram216_run : box19941_20_gram215_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram215_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram215_left

def box19941_20_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram215_left 0 0 1 11 (93128684350646) false).map Grid.toRows)
def box19941_20_gram216_left : Option (Grid 12) := box19941_20_gram216_leftRows.map Grid.ofRows
theorem box19941_20_gram216_left_eq : splitChild? row19941Orientation.signs box19941_20_gram215_left 0 0 1 11 (93128684350646) false = box19941_20_gram216_left := by decide +kernel

def box19941_20_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram215_left 0 0 1 11 (93128684350646) true).map Grid.toRows)
def box19941_20_gram216_right : Option (Grid 12) := box19941_20_gram216_rightRows.map Grid.ofRows
theorem box19941_20_gram216_right_eq : splitChild? row19941Orientation.signs box19941_20_gram215_left 0 0 1 11 (93128684350646) true = box19941_20_gram216_right := by decide +kernel

def box19941_20_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram0_right.bind (run row19941Orientation.signs 31 0x657161207253605275326032b251502121303210615321532130632032102153605250212130421032102153213032102153213032102153b35121303210))).map Grid.toRows)
def box19941_20_gram300_run0 : Option (Grid 12) := box19941_20_gram300_run0Rows.map Grid.ofRows
theorem box19941_20_gram300_run0_eq : (box19941_20_gram0_right.bind (run row19941Orientation.signs 31 0x657161207253605275326032b251502121303210615321532130632032102153605250212130421032102153213032102153213032102153b35121303210)) = box19941_20_gram300_run0 := by decide +kernel

theorem box19941_20_gram300_run : box19941_20_gram0_right.bind (run row19941Orientation.signs 31 0x657161207253605275326032b251502121303210615321532130632032102153605250212130421032102153213032102153213032102153b35121303210) = box19941_20_gram300_run0 :=
  box19941_20_gram300_run0_eq

def box19941_20_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram300_run0 0 0 4 11 (116036339512778) false).map Grid.toRows)
def box19941_20_gram300_left : Option (Grid 12) := box19941_20_gram300_leftRows.map Grid.ofRows
theorem box19941_20_gram300_left_eq : splitChild? row19941Orientation.signs box19941_20_gram300_run0 0 0 4 11 (116036339512778) false = box19941_20_gram300_left := by decide +kernel

def box19941_20_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram300_run0 0 0 4 11 (116036339512778) true).map Grid.toRows)
def box19941_20_gram300_right : Option (Grid 12) := box19941_20_gram300_rightRows.map Grid.ofRows
theorem box19941_20_gram300_right_eq : splitChild? row19941Orientation.signs box19941_20_gram300_run0 0 0 4 11 (116036339512778) true = box19941_20_gram300_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
