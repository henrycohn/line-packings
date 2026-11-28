module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23068 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23068_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23068Pattern row23068Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box23068_14_start : Option (Grid 12) := box23068_14_startRows.map Grid.ofRows
theorem box23068_14_start_eq : (some (angleStart row23068Pattern row23068Cuts (208959985835573, 209329421742506))) = box23068_14_start := by decide +kernel

def box23068_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_start.bind (run row23068Orientation.signs 5 0xa2738273a581b4814390))).map Grid.toRows)
def box23068_14_gram0_run0 : Option (Grid 12) := box23068_14_gram0_run0Rows.map Grid.ofRows
theorem box23068_14_gram0_run0_eq : (box23068_14_start.bind (run row23068Orientation.signs 5 0xa2738273a581b4814390)) = box23068_14_gram0_run0 := by decide +kernel

theorem box23068_14_gram0_run : box23068_14_start.bind (run row23068Orientation.signs 5 0xa2738273a581b4814390) = box23068_14_gram0_run0 :=
  box23068_14_gram0_run0_eq

def box23068_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram0_run0 0 0 1 11 (84402778713512) false).map Grid.toRows)
def box23068_14_gram0_left : Option (Grid 12) := box23068_14_gram0_leftRows.map Grid.ofRows
theorem box23068_14_gram0_left_eq : splitChild? row23068Orientation.signs box23068_14_gram0_run0 0 0 1 11 (84402778713512) false = box23068_14_gram0_left := by decide +kernel

def box23068_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram0_run0 0 0 1 11 (84402778713512) true).map Grid.toRows)
def box23068_14_gram0_right : Option (Grid 12) := box23068_14_gram0_rightRows.map Grid.ofRows
theorem box23068_14_gram0_right_eq : splitChild? row23068Orientation.signs box23068_14_gram0_run0 0 0 1 11 (84402778713512) true = box23068_14_gram0_right := by decide +kernel

def box23068_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram0_left.bind (run row23068Orientation.signs 16 0x5021213071203210215370322130321021532130321021533210215321303210))).map Grid.toRows)
def box23068_14_gram1_run0 : Option (Grid 12) := box23068_14_gram1_run0Rows.map Grid.ofRows
theorem box23068_14_gram1_run0_eq : (box23068_14_gram0_left.bind (run row23068Orientation.signs 16 0x5021213071203210215370322130321021532130321021533210215321303210)) = box23068_14_gram1_run0 := by decide +kernel

theorem box23068_14_gram1_run : box23068_14_gram0_left.bind (run row23068Orientation.signs 16 0x5021213071203210215370322130321021532130321021533210215321303210) = box23068_14_gram1_run0 :=
  box23068_14_gram1_run0_eq

def box23068_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram1_run0 0 0 0 5 (166362284197799) false).map Grid.toRows)
def box23068_14_gram1_left : Option (Grid 12) := box23068_14_gram1_leftRows.map Grid.ofRows
theorem box23068_14_gram1_left_eq : splitChild? row23068Orientation.signs box23068_14_gram1_run0 0 0 0 5 (166362284197799) false = box23068_14_gram1_left := by decide +kernel

def box23068_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram1_run0 0 0 0 5 (166362284197799) true).map Grid.toRows)
def box23068_14_gram1_right : Option (Grid 12) := box23068_14_gram1_rightRows.map Grid.ofRows
theorem box23068_14_gram1_right_eq : splitChild? row23068Orientation.signs box23068_14_gram1_run0 0 0 0 5 (166362284197799) true = box23068_14_gram1_right := by decide +kernel

theorem box23068_14_gram3_run : box23068_14_gram1_right.bind (run row23068Orientation.signs 0 0x0) = box23068_14_gram1_right :=
  run_from_zero row23068Orientation.signs 0 box23068_14_gram1_right

def box23068_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram1_right 0 0 1 11 (56590570486111) false).map Grid.toRows)
def box23068_14_gram3_left : Option (Grid 12) := box23068_14_gram3_leftRows.map Grid.ofRows
theorem box23068_14_gram3_left_eq : splitChild? row23068Orientation.signs box23068_14_gram1_right 0 0 1 11 (56590570486111) false = box23068_14_gram3_left := by decide +kernel

def box23068_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram1_right 0 0 1 11 (56590570486111) true).map Grid.toRows)
def box23068_14_gram3_right : Option (Grid 12) := box23068_14_gram3_rightRows.map Grid.ofRows
theorem box23068_14_gram3_right_eq : splitChild? row23068Orientation.signs box23068_14_gram1_right 0 0 1 11 (56590570486111) true = box23068_14_gram3_right := by decide +kernel

def box23068_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram3_left.bind (run row23068Orientation.signs 3 0xb941b460b051))).map Grid.toRows)
def box23068_14_gram4_run0 : Option (Grid 12) := box23068_14_gram4_run0Rows.map Grid.ofRows
theorem box23068_14_gram4_run0_eq : (box23068_14_gram3_left.bind (run row23068Orientation.signs 3 0xb941b460b051)) = box23068_14_gram4_run0 := by decide +kernel

theorem box23068_14_gram4_run : box23068_14_gram3_left.bind (run row23068Orientation.signs 3 0xb941b460b051) = box23068_14_gram4_run0 :=
  box23068_14_gram4_run0_eq

def box23068_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram4_run0 0 0 0 5 (187845852970152) false).map Grid.toRows)
def box23068_14_gram4_left : Option (Grid 12) := box23068_14_gram4_leftRows.map Grid.ofRows
theorem box23068_14_gram4_left_eq : splitChild? row23068Orientation.signs box23068_14_gram4_run0 0 0 0 5 (187845852970152) false = box23068_14_gram4_left := by decide +kernel

def box23068_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram4_run0 0 0 0 5 (187845852970152) true).map Grid.toRows)
def box23068_14_gram4_right : Option (Grid 12) := box23068_14_gram4_rightRows.map Grid.ofRows
theorem box23068_14_gram4_right_eq : splitChild? row23068Orientation.signs box23068_14_gram4_run0 0 0 0 5 (187845852970152) true = box23068_14_gram4_right := by decide +kernel

def box23068_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram4_left.bind (run row23068Orientation.signs 24 0x43902130321071327032405154b1b460213032106152b0527632b251405121303210635254b165703250715021505310))).map Grid.toRows)
def box23068_14_gram5_run0 : Option (Grid 12) := box23068_14_gram5_run0Rows.map Grid.ofRows
theorem box23068_14_gram5_run0_eq : (box23068_14_gram4_left.bind (run row23068Orientation.signs 24 0x43902130321071327032405154b1b460213032106152b0527632b251405121303210635254b165703250715021505310)) = box23068_14_gram5_run0 := by decide +kernel

theorem box23068_14_gram5_run : box23068_14_gram4_left.bind (run row23068Orientation.signs 24 0x43902130321071327032405154b1b460213032106152b0527632b251405121303210635254b165703250715021505310) = box23068_14_gram5_run0 :=
  box23068_14_gram5_run0_eq

def box23068_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram5_run0 0 0 1 11 (42684466372410) false).map Grid.toRows)
def box23068_14_gram5_left : Option (Grid 12) := box23068_14_gram5_leftRows.map Grid.ofRows
theorem box23068_14_gram5_left_eq : splitChild? row23068Orientation.signs box23068_14_gram5_run0 0 0 1 11 (42684466372410) false = box23068_14_gram5_left := by decide +kernel

def box23068_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram5_run0 0 0 1 11 (42684466372410) true).map Grid.toRows)
def box23068_14_gram5_right : Option (Grid 12) := box23068_14_gram5_rightRows.map Grid.ofRows
theorem box23068_14_gram5_right_eq : splitChild? row23068Orientation.signs box23068_14_gram5_run0 0 0 1 11 (42684466372410) true = box23068_14_gram5_right := by decide +kernel

def box23068_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram3_right.bind (run row23068Orientation.signs 1 0xba81))).map Grid.toRows)
def box23068_14_gram29_run0 : Option (Grid 12) := box23068_14_gram29_run0Rows.map Grid.ofRows
theorem box23068_14_gram29_run0_eq : (box23068_14_gram3_right.bind (run row23068Orientation.signs 1 0xba81)) = box23068_14_gram29_run0 := by decide +kernel

theorem box23068_14_gram29_run : box23068_14_gram3_right.bind (run row23068Orientation.signs 1 0xba81) = box23068_14_gram29_run0 :=
  box23068_14_gram29_run0_eq

def box23068_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram29_run0 0 0 0 5 (187845852970152) false).map Grid.toRows)
def box23068_14_gram29_left : Option (Grid 12) := box23068_14_gram29_leftRows.map Grid.ofRows
theorem box23068_14_gram29_left_eq : splitChild? row23068Orientation.signs box23068_14_gram29_run0 0 0 0 5 (187845852970152) false = box23068_14_gram29_left := by decide +kernel

def box23068_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram29_run0 0 0 0 5 (187845852970152) true).map Grid.toRows)
def box23068_14_gram29_right : Option (Grid 12) := box23068_14_gram29_rightRows.map Grid.ofRows
theorem box23068_14_gram29_right_eq : splitChild? row23068Orientation.signs box23068_14_gram29_run0 0 0 0 5 (187845852970152) true = box23068_14_gram29_right := by decide +kernel

theorem box23068_14_gram30_run : box23068_14_gram29_left.bind (run row23068Orientation.signs 0 0x0) = box23068_14_gram29_left :=
  run_from_zero row23068Orientation.signs 0 box23068_14_gram29_left

def box23068_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram29_left 0 0 1 11 (70496674599811) false).map Grid.toRows)
def box23068_14_gram30_left : Option (Grid 12) := box23068_14_gram30_leftRows.map Grid.ofRows
theorem box23068_14_gram30_left_eq : splitChild? row23068Orientation.signs box23068_14_gram29_left 0 0 1 11 (70496674599811) false = box23068_14_gram30_left := by decide +kernel

def box23068_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram29_left 0 0 1 11 (70496674599811) true).map Grid.toRows)
def box23068_14_gram30_right : Option (Grid 12) := box23068_14_gram30_rightRows.map Grid.ofRows
theorem box23068_14_gram30_right_eq : splitChild? row23068Orientation.signs box23068_14_gram29_left 0 0 1 11 (70496674599811) true = box23068_14_gram30_right := by decide +kernel

def box23068_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram30_left.bind (run row23068Orientation.signs 1 0x61b5))).map Grid.toRows)
def box23068_14_gram31_run0 : Option (Grid 12) := box23068_14_gram31_run0Rows.map Grid.ofRows
theorem box23068_14_gram31_run0_eq : (box23068_14_gram30_left.bind (run row23068Orientation.signs 1 0x61b5)) = box23068_14_gram31_run0 := by decide +kernel

theorem box23068_14_gram31_run : box23068_14_gram30_left.bind (run row23068Orientation.signs 1 0x61b5) = box23068_14_gram31_run0 :=
  box23068_14_gram31_run0_eq

def box23068_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram31_run0 0 0 0 5 (177104068583975) false).map Grid.toRows)
def box23068_14_gram31_left : Option (Grid 12) := box23068_14_gram31_leftRows.map Grid.ofRows
theorem box23068_14_gram31_left_eq : splitChild? row23068Orientation.signs box23068_14_gram31_run0 0 0 0 5 (177104068583975) false = box23068_14_gram31_left := by decide +kernel

def box23068_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram31_run0 0 0 0 5 (177104068583975) true).map Grid.toRows)
def box23068_14_gram31_right : Option (Grid 12) := box23068_14_gram31_rightRows.map Grid.ofRows
theorem box23068_14_gram31_right_eq : splitChild? row23068Orientation.signs box23068_14_gram31_run0 0 0 0 5 (177104068583975) true = box23068_14_gram31_right := by decide +kernel

def box23068_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram30_right.bind (run row23068Orientation.signs 4 0x805185b1b781b051))).map Grid.toRows)
def box23068_14_gram48_run0 : Option (Grid 12) := box23068_14_gram48_run0Rows.map Grid.ofRows
theorem box23068_14_gram48_run0_eq : (box23068_14_gram30_right.bind (run row23068Orientation.signs 4 0x805185b1b781b051)) = box23068_14_gram48_run0 := by decide +kernel

theorem box23068_14_gram48_run : box23068_14_gram30_right.bind (run row23068Orientation.signs 4 0x805185b1b781b051) = box23068_14_gram48_run0 :=
  box23068_14_gram48_run0_eq

def box23068_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram48_run0 0 0 0 5 (177104068583975) false).map Grid.toRows)
def box23068_14_gram48_left : Option (Grid 12) := box23068_14_gram48_leftRows.map Grid.ofRows
theorem box23068_14_gram48_left_eq : splitChild? row23068Orientation.signs box23068_14_gram48_run0 0 0 0 5 (177104068583975) false = box23068_14_gram48_left := by decide +kernel

def box23068_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram48_run0 0 0 0 5 (177104068583975) true).map Grid.toRows)
def box23068_14_gram48_right : Option (Grid 12) := box23068_14_gram48_rightRows.map Grid.ofRows
theorem box23068_14_gram48_right_eq : splitChild? row23068Orientation.signs box23068_14_gram48_run0 0 0 0 5 (177104068583975) true = box23068_14_gram48_right := by decide +kernel

def box23068_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram29_right.bind (run row23068Orientation.signs 2 0x61b57150))).map Grid.toRows)
def box23068_14_gram71_run0 : Option (Grid 12) := box23068_14_gram71_run0Rows.map Grid.ofRows
theorem box23068_14_gram71_run0_eq : (box23068_14_gram29_right.bind (run row23068Orientation.signs 2 0x61b57150)) = box23068_14_gram71_run0 := by decide +kernel

theorem box23068_14_gram71_run : box23068_14_gram29_right.bind (run row23068Orientation.signs 2 0x61b57150) = box23068_14_gram71_run0 :=
  box23068_14_gram71_run0_eq

def box23068_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram71_run0 0 0 1 11 (70496674599811) false).map Grid.toRows)
def box23068_14_gram71_left : Option (Grid 12) := box23068_14_gram71_leftRows.map Grid.ofRows
theorem box23068_14_gram71_left_eq : splitChild? row23068Orientation.signs box23068_14_gram71_run0 0 0 1 11 (70496674599811) false = box23068_14_gram71_left := by decide +kernel

def box23068_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram71_run0 0 0 1 11 (70496674599811) true).map Grid.toRows)
def box23068_14_gram71_right : Option (Grid 12) := box23068_14_gram71_rightRows.map Grid.ofRows
theorem box23068_14_gram71_right_eq : splitChild? row23068Orientation.signs box23068_14_gram71_run0 0 0 1 11 (70496674599811) true = box23068_14_gram71_right := by decide +kernel

def box23068_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram71_left.bind (run row23068Orientation.signs 2 0xb310b051))).map Grid.toRows)
def box23068_14_gram72_run0 : Option (Grid 12) := box23068_14_gram72_run0Rows.map Grid.ofRows
theorem box23068_14_gram72_run0_eq : (box23068_14_gram71_left.bind (run row23068Orientation.signs 2 0xb310b051)) = box23068_14_gram72_run0 := by decide +kernel

theorem box23068_14_gram72_run : box23068_14_gram71_left.bind (run row23068Orientation.signs 2 0xb310b051) = box23068_14_gram72_run0 :=
  box23068_14_gram72_run0_eq

def box23068_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram72_run0 0 0 0 5 (198587637356329) false).map Grid.toRows)
def box23068_14_gram72_left : Option (Grid 12) := box23068_14_gram72_leftRows.map Grid.ofRows
theorem box23068_14_gram72_left_eq : splitChild? row23068Orientation.signs box23068_14_gram72_run0 0 0 0 5 (198587637356329) false = box23068_14_gram72_left := by decide +kernel

def box23068_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram72_run0 0 0 0 5 (198587637356329) true).map Grid.toRows)
def box23068_14_gram72_right : Option (Grid 12) := box23068_14_gram72_rightRows.map Grid.ofRows
theorem box23068_14_gram72_right_eq : splitChild? row23068Orientation.signs box23068_14_gram72_run0 0 0 0 5 (198587637356329) true = box23068_14_gram72_right := by decide +kernel

def box23068_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram71_right.bind (run row23068Orientation.signs 3 0x805185b1ba81))).map Grid.toRows)
def box23068_14_gram87_run0 : Option (Grid 12) := box23068_14_gram87_run0Rows.map Grid.ofRows
theorem box23068_14_gram87_run0_eq : (box23068_14_gram71_right.bind (run row23068Orientation.signs 3 0x805185b1ba81)) = box23068_14_gram87_run0 := by decide +kernel

theorem box23068_14_gram87_run : box23068_14_gram71_right.bind (run row23068Orientation.signs 3 0x805185b1ba81) = box23068_14_gram87_run0 :=
  box23068_14_gram87_run0_eq

def box23068_14_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram87_run0 0 0 0 5 (198587637356329) false).map Grid.toRows)
def box23068_14_gram87_left : Option (Grid 12) := box23068_14_gram87_leftRows.map Grid.ofRows
theorem box23068_14_gram87_left_eq : splitChild? row23068Orientation.signs box23068_14_gram87_run0 0 0 0 5 (198587637356329) false = box23068_14_gram87_left := by decide +kernel

def box23068_14_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram87_run0 0 0 0 5 (198587637356329) true).map Grid.toRows)
def box23068_14_gram87_right : Option (Grid 12) := box23068_14_gram87_rightRows.map Grid.ofRows
theorem box23068_14_gram87_right_eq : splitChild? row23068Orientation.signs box23068_14_gram87_run0 0 0 0 5 (198587637356329) true = box23068_14_gram87_right := by decide +kernel

def box23068_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram87_left.bind (run row23068Orientation.signs 3 0xb762b2512150))).map Grid.toRows)
def box23068_14_gram88_run0 : Option (Grid 12) := box23068_14_gram88_run0Rows.map Grid.ofRows
theorem box23068_14_gram88_run0_eq : (box23068_14_gram87_left.bind (run row23068Orientation.signs 3 0xb762b2512150)) = box23068_14_gram88_run0 := by decide +kernel

theorem box23068_14_gram88_run : box23068_14_gram87_left.bind (run row23068Orientation.signs 3 0xb762b2512150) = box23068_14_gram88_run0 :=
  box23068_14_gram88_run0_eq

def box23068_14_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram88_run0 0 0 1 11 (77449726656661) false).map Grid.toRows)
def box23068_14_gram88_left : Option (Grid 12) := box23068_14_gram88_leftRows.map Grid.ofRows
theorem box23068_14_gram88_left_eq : splitChild? row23068Orientation.signs box23068_14_gram88_run0 0 0 1 11 (77449726656661) false = box23068_14_gram88_left := by decide +kernel

def box23068_14_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram88_run0 0 0 1 11 (77449726656661) true).map Grid.toRows)
def box23068_14_gram88_right : Option (Grid 12) := box23068_14_gram88_rightRows.map Grid.ofRows
theorem box23068_14_gram88_right_eq : splitChild? row23068Orientation.signs box23068_14_gram88_run0 0 0 1 11 (77449726656661) true = box23068_14_gram88_right := by decide +kernel

def box23068_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram0_right.bind (run row23068Orientation.signs 16 0x5021213032102153213071203210215321303210215370322130321021532130))).map Grid.toRows)
def box23068_14_gram110_run0 : Option (Grid 12) := box23068_14_gram110_run0Rows.map Grid.ofRows
theorem box23068_14_gram110_run0_eq : (box23068_14_gram0_right.bind (run row23068Orientation.signs 16 0x5021213032102153213071203210215321303210215370322130321021532130)) = box23068_14_gram110_run0 := by decide +kernel

theorem box23068_14_gram110_run : box23068_14_gram0_right.bind (run row23068Orientation.signs 16 0x5021213032102153213071203210215321303210215370322130321021532130) = box23068_14_gram110_run0 :=
  box23068_14_gram110_run0_eq

def box23068_14_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram110_run0 0 0 0 5 (166362284197799) false).map Grid.toRows)
def box23068_14_gram110_left : Option (Grid 12) := box23068_14_gram110_leftRows.map Grid.ofRows
theorem box23068_14_gram110_left_eq : splitChild? row23068Orientation.signs box23068_14_gram110_run0 0 0 0 5 (166362284197799) false = box23068_14_gram110_left := by decide +kernel

def box23068_14_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram110_run0 0 0 0 5 (166362284197799) true).map Grid.toRows)
def box23068_14_gram110_right : Option (Grid 12) := box23068_14_gram110_rightRows.map Grid.ofRows
theorem box23068_14_gram110_right_eq : splitChild? row23068Orientation.signs box23068_14_gram110_run0 0 0 0 5 (166362284197799) true = box23068_14_gram110_right := by decide +kernel

theorem box23068_14_gram112_run : box23068_14_gram110_right.bind (run row23068Orientation.signs 0 0x0) = box23068_14_gram110_right :=
  run_from_zero row23068Orientation.signs 0 box23068_14_gram110_right

def box23068_14_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram110_right 0 0 1 11 (111102632447130) false).map Grid.toRows)
def box23068_14_gram112_left : Option (Grid 12) := box23068_14_gram112_leftRows.map Grid.ofRows
theorem box23068_14_gram112_left_eq : splitChild? row23068Orientation.signs box23068_14_gram110_right 0 0 1 11 (111102632447130) false = box23068_14_gram112_left := by decide +kernel

def box23068_14_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram110_right 0 0 1 11 (111102632447130) true).map Grid.toRows)
def box23068_14_gram112_right : Option (Grid 12) := box23068_14_gram112_rightRows.map Grid.ofRows
theorem box23068_14_gram112_right_eq : splitChild? row23068Orientation.signs box23068_14_gram110_right 0 0 1 11 (111102632447130) true = box23068_14_gram112_right := by decide +kernel

theorem box23068_14_gram113_run : box23068_14_gram112_left.bind (run row23068Orientation.signs 0 0x0) = box23068_14_gram112_left :=
  run_from_zero row23068Orientation.signs 0 box23068_14_gram112_left

def box23068_14_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram112_left 0 0 0 5 (187845852970152) false).map Grid.toRows)
def box23068_14_gram113_left : Option (Grid 12) := box23068_14_gram113_leftRows.map Grid.ofRows
theorem box23068_14_gram113_left_eq : splitChild? row23068Orientation.signs box23068_14_gram112_left 0 0 0 5 (187845852970152) false = box23068_14_gram113_left := by decide +kernel

def box23068_14_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram112_left 0 0 0 5 (187845852970152) true).map Grid.toRows)
def box23068_14_gram113_right : Option (Grid 12) := box23068_14_gram113_rightRows.map Grid.ofRows
theorem box23068_14_gram113_right_eq : splitChild? row23068Orientation.signs box23068_14_gram112_left 0 0 0 5 (187845852970152) true = box23068_14_gram113_right := by decide +kernel

def box23068_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram113_left.bind (run row23068Orientation.signs 10 0x605265106052651061b5605265b061b0b0517150))).map Grid.toRows)
def box23068_14_gram114_run0 : Option (Grid 12) := box23068_14_gram114_run0Rows.map Grid.ofRows
theorem box23068_14_gram114_run0_eq : (box23068_14_gram113_left.bind (run row23068Orientation.signs 10 0x605265106052651061b5605265b061b0b0517150)) = box23068_14_gram114_run0 := by decide +kernel

theorem box23068_14_gram114_run : box23068_14_gram113_left.bind (run row23068Orientation.signs 10 0x605265106052651061b5605265b061b0b0517150) = box23068_14_gram114_run0 :=
  box23068_14_gram114_run0_eq

def box23068_14_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram114_run0 0 0 1 11 (97752705580321) false).map Grid.toRows)
def box23068_14_gram114_left : Option (Grid 12) := box23068_14_gram114_leftRows.map Grid.ofRows
theorem box23068_14_gram114_left_eq : splitChild? row23068Orientation.signs box23068_14_gram114_run0 0 0 1 11 (97752705580321) false = box23068_14_gram114_left := by decide +kernel

def box23068_14_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram114_run0 0 0 1 11 (97752705580321) true).map Grid.toRows)
def box23068_14_gram114_right : Option (Grid 12) := box23068_14_gram114_rightRows.map Grid.ofRows
theorem box23068_14_gram114_right_eq : splitChild? row23068Orientation.signs box23068_14_gram114_run0 0 0 1 11 (97752705580321) true = box23068_14_gram114_right := by decide +kernel

def box23068_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram114_left.bind (run row23068Orientation.signs 5 0xb7968051b96061b585b1))).map Grid.toRows)
def box23068_14_gram115_run0 : Option (Grid 12) := box23068_14_gram115_run0Rows.map Grid.ofRows
theorem box23068_14_gram115_run0_eq : (box23068_14_gram114_left.bind (run row23068Orientation.signs 5 0xb7968051b96061b585b1)) = box23068_14_gram115_run0 := by decide +kernel

theorem box23068_14_gram115_run : box23068_14_gram114_left.bind (run row23068Orientation.signs 5 0xb7968051b96061b585b1) = box23068_14_gram115_run0 :=
  box23068_14_gram115_run0_eq

def box23068_14_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram115_run0 0 0 0 5 (177104068583975) false).map Grid.toRows)
def box23068_14_gram115_left : Option (Grid 12) := box23068_14_gram115_leftRows.map Grid.ofRows
theorem box23068_14_gram115_left_eq : splitChild? row23068Orientation.signs box23068_14_gram115_run0 0 0 0 5 (177104068583975) false = box23068_14_gram115_left := by decide +kernel

def box23068_14_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram115_run0 0 0 0 5 (177104068583975) true).map Grid.toRows)
def box23068_14_gram115_right : Option (Grid 12) := box23068_14_gram115_rightRows.map Grid.ofRows
theorem box23068_14_gram115_right_eq : splitChild? row23068Orientation.signs box23068_14_gram115_run0 0 0 0 5 (177104068583975) true = box23068_14_gram115_right := by decide +kernel

def box23068_14_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram113_right.bind (run row23068Orientation.signs 2 0xb7817150))).map Grid.toRows)
def box23068_14_gram145_run0 : Option (Grid 12) := box23068_14_gram145_run0Rows.map Grid.ofRows
theorem box23068_14_gram145_run0_eq : (box23068_14_gram113_right.bind (run row23068Orientation.signs 2 0xb7817150)) = box23068_14_gram145_run0 := by decide +kernel

theorem box23068_14_gram145_run : box23068_14_gram113_right.bind (run row23068Orientation.signs 2 0xb7817150) = box23068_14_gram145_run0 :=
  box23068_14_gram145_run0_eq

def box23068_14_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram145_run0 0 0 1 11 (97752705580321) false).map Grid.toRows)
def box23068_14_gram145_left : Option (Grid 12) := box23068_14_gram145_leftRows.map Grid.ofRows
theorem box23068_14_gram145_left_eq : splitChild? row23068Orientation.signs box23068_14_gram145_run0 0 0 1 11 (97752705580321) false = box23068_14_gram145_left := by decide +kernel

def box23068_14_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram145_run0 0 0 1 11 (97752705580321) true).map Grid.toRows)
def box23068_14_gram145_right : Option (Grid 12) := box23068_14_gram145_rightRows.map Grid.ofRows
theorem box23068_14_gram145_right_eq : splitChild? row23068Orientation.signs box23068_14_gram145_run0 0 0 1 11 (97752705580321) true = box23068_14_gram145_right := by decide +kernel

def box23068_14_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram145_left.bind (run row23068Orientation.signs 2 0x805185b1))).map Grid.toRows)
def box23068_14_gram146_run0 : Option (Grid 12) := box23068_14_gram146_run0Rows.map Grid.ofRows
theorem box23068_14_gram146_run0_eq : (box23068_14_gram145_left.bind (run row23068Orientation.signs 2 0x805185b1)) = box23068_14_gram146_run0 := by decide +kernel

theorem box23068_14_gram146_run : box23068_14_gram145_left.bind (run row23068Orientation.signs 2 0x805185b1) = box23068_14_gram146_run0 :=
  box23068_14_gram146_run0_eq

def box23068_14_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram146_run0 0 0 0 5 (198587637356329) false).map Grid.toRows)
def box23068_14_gram146_left : Option (Grid 12) := box23068_14_gram146_leftRows.map Grid.ofRows
theorem box23068_14_gram146_left_eq : splitChild? row23068Orientation.signs box23068_14_gram146_run0 0 0 0 5 (198587637356329) false = box23068_14_gram146_left := by decide +kernel

def box23068_14_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram146_run0 0 0 0 5 (198587637356329) true).map Grid.toRows)
def box23068_14_gram146_right : Option (Grid 12) := box23068_14_gram146_rightRows.map Grid.ofRows
theorem box23068_14_gram146_right_eq : splitChild? row23068Orientation.signs box23068_14_gram146_run0 0 0 0 5 (198587637356329) true = box23068_14_gram146_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
