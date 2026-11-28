module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23072 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23072_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23072Pattern row23072Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box23072_14_start : Option (Grid 12) := box23072_14_startRows.map Grid.ofRows
theorem box23072_14_start_eq : (some (angleStart row23072Pattern row23072Cuts (208959985835573, 209329421742506))) = box23072_14_start := by decide +kernel

def box23072_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_start.bind (run row23072Orientation.signs 12 0xa964a0648051502164902130321064a971852185a0622130))).map Grid.toRows)
def box23072_14_gram0_run0 : Option (Grid 12) := box23072_14_gram0_run0Rows.map Grid.ofRows
theorem box23072_14_gram0_run0_eq : (box23072_14_start.bind (run row23072Orientation.signs 12 0xa964a0648051502164902130321064a971852185a0622130)) = box23072_14_gram0_run0 := by decide +kernel

theorem box23072_14_gram0_run : box23072_14_start.bind (run row23072Orientation.signs 12 0xa964a0648051502164902130321064a971852185a0622130) = box23072_14_gram0_run0 :=
  box23072_14_gram0_run0_eq

def box23072_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram0_run0 0 0 1 11 (115280204358797) false).map Grid.toRows)
def box23072_14_gram0_left : Option (Grid 12) := box23072_14_gram0_leftRows.map Grid.ofRows
theorem box23072_14_gram0_left_eq : splitChild? row23072Orientation.signs box23072_14_gram0_run0 0 0 1 11 (115280204358797) false = box23072_14_gram0_left := by decide +kernel

def box23072_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram0_run0 0 0 1 11 (115280204358797) true).map Grid.toRows)
def box23072_14_gram0_right : Option (Grid 12) := box23072_14_gram0_rightRows.map Grid.ofRows
theorem box23072_14_gram0_right_eq : splitChild? row23072Orientation.signs box23072_14_gram0_run0 0 0 1 11 (115280204358797) true = box23072_14_gram0_right := by decide +kernel

def box23072_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram0_left.bind (run row23072Orientation.signs 9 0x502121303210215321303210215321303210))).map Grid.toRows)
def box23072_14_gram1_run0 : Option (Grid 12) := box23072_14_gram1_run0Rows.map Grid.ofRows
theorem box23072_14_gram1_run0_eq : (box23072_14_gram0_left.bind (run row23072Orientation.signs 9 0x502121303210215321303210215321303210)) = box23072_14_gram1_run0 := by decide +kernel

theorem box23072_14_gram1_run : box23072_14_gram0_left.bind (run row23072Orientation.signs 9 0x502121303210215321303210215321303210) = box23072_14_gram1_run0 :=
  box23072_14_gram1_run0_eq

def box23072_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram1_run0 0 0 1 11 (72029283308753) false).map Grid.toRows)
def box23072_14_gram1_left : Option (Grid 12) := box23072_14_gram1_leftRows.map Grid.ofRows
theorem box23072_14_gram1_left_eq : splitChild? row23072Orientation.signs box23072_14_gram1_run0 0 0 1 11 (72029283308753) false = box23072_14_gram1_left := by decide +kernel

def box23072_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram1_run0 0 0 1 11 (72029283308753) true).map Grid.toRows)
def box23072_14_gram1_right : Option (Grid 12) := box23072_14_gram1_rightRows.map Grid.ofRows
theorem box23072_14_gram1_right_eq : splitChild? row23072Orientation.signs box23072_14_gram1_run0 0 0 1 11 (72029283308753) true = box23072_14_gram1_right := by decide +kernel

theorem box23072_14_gram15_run : box23072_14_gram1_right.bind (run row23072Orientation.signs 0 0x0) = box23072_14_gram1_right :=
  run_from_zero row23072Orientation.signs 0 box23072_14_gram1_right

def box23072_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram1_right 0 0 0 5 (166362283954900) false).map Grid.toRows)
def box23072_14_gram15_left : Option (Grid 12) := box23072_14_gram15_leftRows.map Grid.ofRows
theorem box23072_14_gram15_left_eq : splitChild? row23072Orientation.signs box23072_14_gram1_right 0 0 0 5 (166362283954900) false = box23072_14_gram15_left := by decide +kernel

def box23072_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram1_right 0 0 0 5 (166362283954900) true).map Grid.toRows)
def box23072_14_gram15_right : Option (Grid 12) := box23072_14_gram15_rightRows.map Grid.ofRows
theorem box23072_14_gram15_right_eq : splitChild? row23072Orientation.signs box23072_14_gram1_right 0 0 0 5 (166362283954900) true = box23072_14_gram15_right := by decide +kernel

theorem box23072_14_gram17_run : box23072_14_gram15_right.bind (run row23072Orientation.signs 0 0x0) = box23072_14_gram15_right :=
  run_from_zero row23072Orientation.signs 0 box23072_14_gram15_right

def box23072_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram15_right 0 0 1 11 (93654743833775) false).map Grid.toRows)
def box23072_14_gram17_left : Option (Grid 12) := box23072_14_gram17_leftRows.map Grid.ofRows
theorem box23072_14_gram17_left_eq : splitChild? row23072Orientation.signs box23072_14_gram15_right 0 0 1 11 (93654743833775) false = box23072_14_gram17_left := by decide +kernel

def box23072_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram15_right 0 0 1 11 (93654743833775) true).map Grid.toRows)
def box23072_14_gram17_right : Option (Grid 12) := box23072_14_gram17_rightRows.map Grid.ofRows
theorem box23072_14_gram17_right_eq : splitChild? row23072Orientation.signs box23072_14_gram15_right 0 0 1 11 (93654743833775) true = box23072_14_gram17_right := by decide +kernel

theorem box23072_14_gram41_run : box23072_14_gram17_right.bind (run row23072Orientation.signs 0 0x0) = box23072_14_gram17_right :=
  run_from_zero row23072Orientation.signs 0 box23072_14_gram17_right

def box23072_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram17_right 0 0 0 5 (187845852848703) false).map Grid.toRows)
def box23072_14_gram41_left : Option (Grid 12) := box23072_14_gram41_leftRows.map Grid.ofRows
theorem box23072_14_gram41_left_eq : splitChild? row23072Orientation.signs box23072_14_gram17_right 0 0 0 5 (187845852848703) false = box23072_14_gram41_left := by decide +kernel

def box23072_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram17_right 0 0 0 5 (187845852848703) true).map Grid.toRows)
def box23072_14_gram41_right : Option (Grid 12) := box23072_14_gram41_rightRows.map Grid.ofRows
theorem box23072_14_gram41_right_eq : splitChild? row23072Orientation.signs box23072_14_gram17_right 0 0 0 5 (187845852848703) true = box23072_14_gram41_right := by decide +kernel

def box23072_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram41_left.bind (run row23072Orientation.signs 17 0x86712130712032106052213065103210705161b021307120321061b57385b0512150))).map Grid.toRows)
def box23072_14_gram42_run0 : Option (Grid 12) := box23072_14_gram42_run0Rows.map Grid.ofRows
theorem box23072_14_gram42_run0_eq : (box23072_14_gram41_left.bind (run row23072Orientation.signs 17 0x86712130712032106052213065103210705161b021307120321061b57385b0512150)) = box23072_14_gram42_run0 := by decide +kernel

theorem box23072_14_gram42_run : box23072_14_gram41_left.bind (run row23072Orientation.signs 17 0x86712130712032106052213065103210705161b021307120321061b57385b0512150) = box23072_14_gram42_run0 :=
  box23072_14_gram42_run0_eq

def box23072_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram42_run0 0 0 1 11 (104467474096286) false).map Grid.toRows)
def box23072_14_gram42_left : Option (Grid 12) := box23072_14_gram42_leftRows.map Grid.ofRows
theorem box23072_14_gram42_left_eq : splitChild? row23072Orientation.signs box23072_14_gram42_run0 0 0 1 11 (104467474096286) false = box23072_14_gram42_left := by decide +kernel

def box23072_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram42_run0 0 0 1 11 (104467474096286) true).map Grid.toRows)
def box23072_14_gram42_right : Option (Grid 12) := box23072_14_gram42_rightRows.map Grid.ofRows
theorem box23072_14_gram42_right_eq : splitChild? row23072Orientation.signs box23072_14_gram42_run0 0 0 1 11 (104467474096286) true = box23072_14_gram42_right := by decide +kernel

theorem box23072_14_gram61_run : box23072_14_gram41_right.bind (run row23072Orientation.signs 0 0x0) = box23072_14_gram41_right :=
  run_from_zero row23072Orientation.signs 0 box23072_14_gram41_right

def box23072_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram41_right 0 0 1 11 (104467474096286) false).map Grid.toRows)
def box23072_14_gram61_left : Option (Grid 12) := box23072_14_gram61_leftRows.map Grid.ofRows
theorem box23072_14_gram61_left_eq : splitChild? row23072Orientation.signs box23072_14_gram41_right 0 0 1 11 (104467474096286) false = box23072_14_gram61_left := by decide +kernel

def box23072_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram41_right 0 0 1 11 (104467474096286) true).map Grid.toRows)
def box23072_14_gram61_right : Option (Grid 12) := box23072_14_gram61_rightRows.map Grid.ofRows
theorem box23072_14_gram61_right_eq : splitChild? row23072Orientation.signs box23072_14_gram41_right 0 0 1 11 (104467474096286) true = box23072_14_gram61_right := by decide +kernel

theorem box23072_14_gram62_run : box23072_14_gram61_left.bind (run row23072Orientation.signs 0 0x0) = box23072_14_gram61_left :=
  run_from_zero row23072Orientation.signs 0 box23072_14_gram61_left

def box23072_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram61_left 0 0 0 5 (198587637295604) false).map Grid.toRows)
def box23072_14_gram62_left : Option (Grid 12) := box23072_14_gram62_leftRows.map Grid.ofRows
theorem box23072_14_gram62_left_eq : splitChild? row23072Orientation.signs box23072_14_gram61_left 0 0 0 5 (198587637295604) false = box23072_14_gram62_left := by decide +kernel

def box23072_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram61_left 0 0 0 5 (198587637295604) true).map Grid.toRows)
def box23072_14_gram62_right : Option (Grid 12) := box23072_14_gram62_rightRows.map Grid.ofRows
theorem box23072_14_gram62_right_eq : splitChild? row23072Orientation.signs box23072_14_gram61_left 0 0 0 5 (198587637295604) true = box23072_14_gram62_right := by decide +kernel

def box23072_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram61_right.bind (run row23072Orientation.signs 4 0x651061b561b0b051))).map Grid.toRows)
def box23072_14_gram79_run0 : Option (Grid 12) := box23072_14_gram79_run0Rows.map Grid.ofRows
theorem box23072_14_gram79_run0_eq : (box23072_14_gram61_right.bind (run row23072Orientation.signs 4 0x651061b561b0b051)) = box23072_14_gram79_run0 := by decide +kernel

theorem box23072_14_gram79_run : box23072_14_gram61_right.bind (run row23072Orientation.signs 4 0x651061b561b0b051) = box23072_14_gram79_run0 :=
  box23072_14_gram79_run0_eq

def box23072_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram79_run0 0 0 0 5 (198587637295604) false).map Grid.toRows)
def box23072_14_gram79_left : Option (Grid 12) := box23072_14_gram79_leftRows.map Grid.ofRows
theorem box23072_14_gram79_left_eq : splitChild? row23072Orientation.signs box23072_14_gram79_run0 0 0 0 5 (198587637295604) false = box23072_14_gram79_left := by decide +kernel

def box23072_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram79_run0 0 0 0 5 (198587637295604) true).map Grid.toRows)
def box23072_14_gram79_right : Option (Grid 12) := box23072_14_gram79_rightRows.map Grid.ofRows
theorem box23072_14_gram79_right_eq : splitChild? row23072Orientation.signs box23072_14_gram79_run0 0 0 0 5 (198587637295604) true = box23072_14_gram79_right := by decide +kernel

def box23072_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram79_right.bind (run row23072Orientation.signs 11 0x8021712082537032b490b9607385b051325021505310))).map Grid.toRows)
def box23072_14_gram87_run0 : Option (Grid 12) := box23072_14_gram87_run0Rows.map Grid.ofRows
theorem box23072_14_gram87_run0_eq : (box23072_14_gram79_right.bind (run row23072Orientation.signs 11 0x8021712082537032b490b9607385b051325021505310)) = box23072_14_gram87_run0 := by decide +kernel

theorem box23072_14_gram87_run : box23072_14_gram79_right.bind (run row23072Orientation.signs 11 0x8021712082537032b490b9607385b051325021505310) = box23072_14_gram87_run0 :=
  box23072_14_gram87_run0_eq

def box23072_14_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram87_run0 0 0 1 11 (109873839227541) false).map Grid.toRows)
def box23072_14_gram87_left : Option (Grid 12) := box23072_14_gram87_leftRows.map Grid.ofRows
theorem box23072_14_gram87_left_eq : splitChild? row23072Orientation.signs box23072_14_gram87_run0 0 0 1 11 (109873839227541) false = box23072_14_gram87_left := by decide +kernel

def box23072_14_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram87_run0 0 0 1 11 (109873839227541) true).map Grid.toRows)
def box23072_14_gram87_right : Option (Grid 12) := box23072_14_gram87_rightRows.map Grid.ofRows
theorem box23072_14_gram87_right_eq : splitChild? row23072Orientation.signs box23072_14_gram87_run0 0 0 1 11 (109873839227541) true = box23072_14_gram87_right := by decide +kernel

def box23072_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram0_right.bind (run row23072Orientation.signs 10 0x5021213032102153213032102153213032102153))).map Grid.toRows)
def box23072_14_gram100_run0 : Option (Grid 12) := box23072_14_gram100_run0Rows.map Grid.ofRows
theorem box23072_14_gram100_run0_eq : (box23072_14_gram0_right.bind (run row23072Orientation.signs 10 0x5021213032102153213032102153213032102153)) = box23072_14_gram100_run0 := by decide +kernel

theorem box23072_14_gram100_run : box23072_14_gram0_right.bind (run row23072Orientation.signs 10 0x5021213032102153213032102153213032102153) = box23072_14_gram100_run0 :=
  box23072_14_gram100_run0_eq

def box23072_14_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram100_run0 0 0 1 11 (158531125408841) false).map Grid.toRows)
def box23072_14_gram100_left : Option (Grid 12) := box23072_14_gram100_leftRows.map Grid.ofRows
theorem box23072_14_gram100_left_eq : splitChild? row23072Orientation.signs box23072_14_gram100_run0 0 0 1 11 (158531125408841) false = box23072_14_gram100_left := by decide +kernel

def box23072_14_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram100_run0 0 0 1 11 (158531125408841) true).map Grid.toRows)
def box23072_14_gram100_right : Option (Grid 12) := box23072_14_gram100_rightRows.map Grid.ofRows
theorem box23072_14_gram100_right_eq : splitChild? row23072Orientation.signs box23072_14_gram100_run0 0 0 1 11 (158531125408841) true = box23072_14_gram100_right := by decide +kernel

theorem box23072_14_gram101_run : box23072_14_gram100_left.bind (run row23072Orientation.signs 0 0x0) = box23072_14_gram100_left :=
  run_from_zero row23072Orientation.signs 0 box23072_14_gram100_left

def box23072_14_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram100_left 0 0 0 5 (166362283954900) false).map Grid.toRows)
def box23072_14_gram101_left : Option (Grid 12) := box23072_14_gram101_leftRows.map Grid.ofRows
theorem box23072_14_gram101_left_eq : splitChild? row23072Orientation.signs box23072_14_gram100_left 0 0 0 5 (166362283954900) false = box23072_14_gram101_left := by decide +kernel

def box23072_14_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram100_left 0 0 0 5 (166362283954900) true).map Grid.toRows)
def box23072_14_gram101_right : Option (Grid 12) := box23072_14_gram101_rightRows.map Grid.ofRows
theorem box23072_14_gram101_right_eq : splitChild? row23072Orientation.signs box23072_14_gram100_left 0 0 0 5 (166362283954900) true = box23072_14_gram101_right := by decide +kernel

theorem box23072_14_gram103_run : box23072_14_gram101_right.bind (run row23072Orientation.signs 0 0x0) = box23072_14_gram101_right :=
  run_from_zero row23072Orientation.signs 0 box23072_14_gram101_right

def box23072_14_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram101_right 0 0 1 11 (136905664883819) false).map Grid.toRows)
def box23072_14_gram103_left : Option (Grid 12) := box23072_14_gram103_leftRows.map Grid.ofRows
theorem box23072_14_gram103_left_eq : splitChild? row23072Orientation.signs box23072_14_gram101_right 0 0 1 11 (136905664883819) false = box23072_14_gram103_left := by decide +kernel

def box23072_14_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram101_right 0 0 1 11 (136905664883819) true).map Grid.toRows)
def box23072_14_gram103_right : Option (Grid 12) := box23072_14_gram103_rightRows.map Grid.ofRows
theorem box23072_14_gram103_right_eq : splitChild? row23072Orientation.signs box23072_14_gram101_right 0 0 1 11 (136905664883819) true = box23072_14_gram103_right := by decide +kernel

def box23072_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram103_left.bind (run row23072Orientation.signs 3 0x61b061b5b051))).map Grid.toRows)
def box23072_14_gram104_run0 : Option (Grid 12) := box23072_14_gram104_run0Rows.map Grid.ofRows
theorem box23072_14_gram104_run0_eq : (box23072_14_gram103_left.bind (run row23072Orientation.signs 3 0x61b061b5b051)) = box23072_14_gram104_run0 := by decide +kernel

theorem box23072_14_gram104_run : box23072_14_gram103_left.bind (run row23072Orientation.signs 3 0x61b061b5b051) = box23072_14_gram104_run0 :=
  box23072_14_gram104_run0_eq

def box23072_14_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram104_run0 0 0 0 5 (187845852848703) false).map Grid.toRows)
def box23072_14_gram104_left : Option (Grid 12) := box23072_14_gram104_leftRows.map Grid.ofRows
theorem box23072_14_gram104_left_eq : splitChild? row23072Orientation.signs box23072_14_gram104_run0 0 0 0 5 (187845852848703) false = box23072_14_gram104_left := by decide +kernel

def box23072_14_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram104_run0 0 0 0 5 (187845852848703) true).map Grid.toRows)
def box23072_14_gram104_right : Option (Grid 12) := box23072_14_gram104_rightRows.map Grid.ofRows
theorem box23072_14_gram104_right_eq : splitChild? row23072Orientation.signs box23072_14_gram104_run0 0 0 0 5 (187845852848703) true = box23072_14_gram104_right := by decide +kernel

def box23072_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram104_right.bind (run row23072Orientation.signs 4 0x61b5738565105310))).map Grid.toRows)
def box23072_14_gram112_run0 : Option (Grid 12) := box23072_14_gram112_run0Rows.map Grid.ofRows
theorem box23072_14_gram112_run0_eq : (box23072_14_gram104_right.bind (run row23072Orientation.signs 4 0x61b5738565105310)) = box23072_14_gram112_run0 := by decide +kernel

theorem box23072_14_gram112_run : box23072_14_gram104_right.bind (run row23072Orientation.signs 4 0x61b5738565105310) = box23072_14_gram112_run0 :=
  box23072_14_gram112_run0_eq

def box23072_14_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram112_run0 0 0 1 11 (126092934621308) false).map Grid.toRows)
def box23072_14_gram112_left : Option (Grid 12) := box23072_14_gram112_leftRows.map Grid.ofRows
theorem box23072_14_gram112_left_eq : splitChild? row23072Orientation.signs box23072_14_gram112_run0 0 0 1 11 (126092934621308) false = box23072_14_gram112_left := by decide +kernel

def box23072_14_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram112_run0 0 0 1 11 (126092934621308) true).map Grid.toRows)
def box23072_14_gram112_right : Option (Grid 12) := box23072_14_gram112_rightRows.map Grid.ofRows
theorem box23072_14_gram112_right_eq : splitChild? row23072Orientation.signs box23072_14_gram112_run0 0 0 1 11 (126092934621308) true = box23072_14_gram112_right := by decide +kernel

def box23072_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram112_left.bind (run row23072Orientation.signs 1 0x61b5))).map Grid.toRows)
def box23072_14_gram113_run0 : Option (Grid 12) := box23072_14_gram113_run0Rows.map Grid.ofRows
theorem box23072_14_gram113_run0_eq : (box23072_14_gram112_left.bind (run row23072Orientation.signs 1 0x61b5)) = box23072_14_gram113_run0 := by decide +kernel

theorem box23072_14_gram113_run : box23072_14_gram112_left.bind (run row23072Orientation.signs 1 0x61b5) = box23072_14_gram113_run0 :=
  box23072_14_gram113_run0_eq

def box23072_14_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram113_run0 0 0 0 5 (198587637295604) false).map Grid.toRows)
def box23072_14_gram113_left : Option (Grid 12) := box23072_14_gram113_leftRows.map Grid.ofRows
theorem box23072_14_gram113_left_eq : splitChild? row23072Orientation.signs box23072_14_gram113_run0 0 0 0 5 (198587637295604) false = box23072_14_gram113_left := by decide +kernel

def box23072_14_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram113_run0 0 0 0 5 (198587637295604) true).map Grid.toRows)
def box23072_14_gram113_right : Option (Grid 12) := box23072_14_gram113_rightRows.map Grid.ofRows
theorem box23072_14_gram113_right_eq : splitChild? row23072Orientation.signs box23072_14_gram113_run0 0 0 0 5 (198587637295604) true = box23072_14_gram113_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
